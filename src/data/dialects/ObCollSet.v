(** * Search, set, aggregate and arithmetic functions of arrays (OceanBase CE 4.4.2.1, MySQL mode)

    One of the groups of the functions on the collections of OceanBase ([ObCollections.v],
    [docs/COLLECTIONS.md]). [OceanBase.v] puts this table before its own functions; [base] is the table of
    the dialect, for the functions which this one completes ([+], [-], [*] on the other values). Besides its
    table, the file gives the aggregate [array_agg] ([ob_coll_set_agg]) and the table function [unnest]
    ([ob_unnest]), which [OceanBase.v] adds to those of the dialect.

    The common type ([calc_join], after [ObExprResultTypeUtil::get_array_calc_type]): two element types
    which are not the same are converted to a string when one of them is a string, to [BIGINT] when both are
    integers (an unsigned integer above the range of [BIGINT] becomes its largest value), to [DOUBLE]
    otherwise (a [FLOAT] with an integer or a [DOUBLE] too); two arrays have the array of the common type of
    their elements, and an array never meets a scalar ("array type mismatch"). A decimal searched in an
    array is a [FLOAT] when it has at most 9 digits, a [DOUBLE] otherwise
    ([ObArrayExprUtils::deduce_array_type]): [array_contains([CAST(0.1 AS FLOAT)], 0.1)] is 1. *)
Require Import List String Ascii ZArith Bool QArith Qcanon.
Require Import IEEE Values ValueKit ObCollections.
Import ListNotations.
Import NullValues.
Open Scope string_scope.

(** ** Element types *)

Inductive ekind : Type := K_Int | K_UInt | K_Flt | K_Dbl | K_Str | K_Coll.

Definition ends_with (suf s : string) : bool :=
  let n := String.length suf in
  let m := String.length s in
  Nat.leb n m && String.eqb (substring (m - n) n s) suf.

Definition is_coll_type (t : string) : bool := is_array_type t || is_map_type t || is_vector_type t.

Definition ekind_of (t : string) : ekind :=
  if is_coll_type t then K_Coll
  else if String.prefix "VARCHAR" t then K_Str
  else if String.eqb t "DOUBLE" then K_Dbl
  else if String.eqb t "FLOAT" then K_Flt
  else if ends_with "UNSIGNED" t then K_UInt
  else K_Int.

Definition is_int_kind (k : ekind) : bool := match k with K_Int | K_UInt => true | _ => false end.

(** the common type of two scalar element types *)
Definition calc_scalar (a b : string) : string :=
  if String.eqb a b then a
  else match ekind_of a, ekind_of b with
       | K_Str, _ => a
       | _, K_Str => b
       | ka, kb => if is_int_kind ka && is_int_kind kb then "BIGINT" else "DOUBLE"
       end.

(** the common type of two element types, arrays included; [None] when their depths differ *)
Fixpoint calc_join (n : nat) (a b : string) : option string :=
  if String.eqb a b then Some a
  else match n with
       | O => None
       | S n' =>
         if is_array_type a && is_array_type b then
           match coll_elem_type a, coll_elem_type b with
           | Some x, Some y => option_map (fun e => "ARRAY(" ++ e ++ ")") (calc_join n' x y)
           | _, _ => None
           end
         else if is_coll_type a || is_coll_type b then None
         else Some (calc_scalar a b)
       end.

Definition join_types (a b : string) : option string := calc_join 8 a b.

Definition max_bigint : Z := 9223372036854775807.
Definition min_bigint : Z := -9223372036854775808.
Definition max_ubigint : Z := 18446744073709551615.

(** the conversion of an element (or a searched value) to an element type, arrays included *)
Fixpoint cv (n : nat) (t : string) (v : value) : option value :=
  if is_null v then Some (elem_null t)
  else if is_array_type t then
    match v, n, coll_elem_type t with
    | Value_A (Some (u, l)), S n', Some e =>
      if String.eqb t u then Some v
      else if is_array_type u then
        match fold_right (fun x acc => match cv n' e x, acc with
                                       | Some y, Some ys => Some (y :: ys)
                                       | _, _ => None
                                       end) (Some nil) l with
        | Some l' => Some (Value_A (Some (t, l')))
        | None => None
        end
      else None
    | _, _, _ => None
    end
  else match ekind_of t, v with
       | K_Int, Value_I (Some (z, 1%nat)) => Some (Value_Z (Some (Z.min z max_bigint)))
       | _, _ => conv_elem t v
       end.

Definition cv_all (t : string) (l : list value) : option (list value) :=
  fold_right (fun x acc => match cv 8 t x, acc with
                           | Some y, Some ys => Some (y :: ys)
                           | _, _ => None
                           end) (Some nil) l.

(** the number of digits of a positive integer *)
Fixpoint ndigits (fuel : nat) (z : Z) : nat :=
  match fuel with
  | O => 1
  | S f => if Z.ltb z 10 then 1 else S (ndigits f (z / 10))
  end.

(** the element type of a searched scalar; a decimal is a [FLOAT] up to a precision of 9 ([DECIMAL_INT_32]):
    [0.1] and [1.00000001] are, [0.100000001] (precision 10) is not *)
Definition scalar_type (v : value) : option string :=
  match v with
  | Value_D (Some (q, _, s)) =>
    (* the precision of the literal: the digits of its integer part (at least one) and its scale *)
    let z := Z.abs (Qc_floor q) in
    Some (if Nat.leb (ndigits 40 z + s) 9 then "FLOAT" else "DOUBLE")
  | Value_A _ => None
  | _ => elem_type_of v
  end.

(** ** Errors *)

Definition err_mismatch : value := Value_Err "array type mismatch found between definition and data".
Definition err_promotion : value := Value_Err "invalid obj type for type promotion".
Definition err_count (f : string) : value :=
  Value_Err ("Incorrect parameter count in the call to native function '" ++ f ++ "'").
Definition err_unsupported (what : string) : value := Value_Err (what ++ " not supported").
Definition err_range (t : string) : value := Value_Err ("Array value is out of range in '" ++ t ++ "'").
Definition err_argument : value := Value_Err "Invalid argument".

(** ** Equality of elements: two NULLs are equal *)

Definition same (x y : value) : bool := match value_compare x y with Eq => true | _ => false end.
Definition mem (x : value) (l : list value) : bool := existsb (same x) l.

Fixpoint dedup_from (seen : list value) (l : list value) : list value :=
  match l with
  | nil => nil
  | x :: r => if mem x seen then dedup_from seen r else x :: dedup_from (x :: seen) r
  end.

Definition dedup (l : list value) : list value := dedup_from nil l.

(** [ObIArrayType::distinct]: the NULL first, then the other elements in the order of their first occurrence *)
Definition distinct_l (l : list value) : list value :=
  match find is_null l with
  | Some z => z :: dedup (filter (fun x => negb (is_null x)) l)
  | None => dedup l
  end.

Definition arr_parts (v : value) : option (string * list value) :=
  match v with
  | Value_A (Some (t, l)) => if is_array_type t then Some (t, l) else None
  | _ => None
  end.

Definition Z01 (b : bool) : value := Value_Z (Some (if b then 1 else 0)%Z).

(** ** An array and a value: [array_contains], [array_position], [array_remove], [= ANY]

    [with_elem a x k]: the elements of [a] and the value [x], converted to their common type [t], given to
    [k] with the type of the array of [t]. *)
Definition with_elem (a x : value) (k : string -> list value -> value -> value) : value :=
  match arr_parts a with
  | None => if is_null a then Value_A None else if is_coll a then err_invalid_type else err_promotion
  | Some (ta, l) =>
    match coll_elem_type ta with
    | None => err_invalid_type
    | Some e =>
      if is_null x then k ta l (elem_null e)
      else
        let t := match x with
                 | Value_A (Some (tx, _)) => if is_array_type e then join_types e tx else None
                 | _ => if is_coll_type e then None
                        else option_map (fun st => if String.eqb st e then e else calc_scalar e st) (scalar_type x)
                 end in
        match t with
        | None => match x with Value_A _ => err_mismatch | _ => err_invalid_type end
        | Some t =>
          match cv_all t l, cv 8 t x with
          | Some l', Some x' => k (if String.eqb t e then ta else "ARRAY(" ++ t ++ ")") l' x'
          | _, _ => err_invalid_type
          end
        end
    end
  end.

Definition null_result (a : value) (r : value) : value := if is_null a then r else Value_Z None.

Definition ob_array_contains (l : list value) : value :=
  match l with
  | a :: x :: nil =>
    if is_null a then Value_Z None
    else with_elem a x (fun _ es x' => if is_null x' then Z01 (existsb is_null es) else Z01 (mem x' es))
  | _ => err_count "array_contains"
  end.

Fixpoint position_of (x : value) (l : list value) (i : Z) : Z :=
  match l with
  | nil => 0
  | y :: r => if same x y then i else position_of x r (i + 1)
  end.

Definition ob_array_position (l : list value) : value :=
  match l with
  | a :: x :: nil =>
    if is_null a then Value_Z None
    else with_elem a x (fun _ es x' => Value_Z (Some (position_of x' es 1)))
  | _ => err_count "array_position"
  end.

Definition ob_array_remove (l : list value) : value :=
  match l with
  | a :: x :: nil =>
    if is_null a then Value_A None
    else with_elem a x (fun t es x' => Value_A (Some (t, filter (fun y => negb (same x' y)) es)))
  | _ => err_count "array_remove"
  end.

(** ** Arrays of a common type: [array_contains_all], [array_overlaps] and the set operations

    [with_arrays f l k]: the arrays [l] converted to the common type [t] of their types, given to [k];
    [NULL] when one of them is NULL (after checking that every argument is an array or NULL). *)
Definition with_arrays (l : list value) (null : value) (k : string -> list (list value) -> value) : value :=
  if existsb (fun v => negb (is_null v) && negb (is_coll v)) l then err_invalid_type
  else if existsb is_null l then null
  else
    let ps := map arr_parts l in
    if existsb (fun o => match o with None => true | Some _ => false end) ps then err_invalid_type
    else
      let ts := map (fun o => match o with Some (t, _) => t | None => "" end) ps in
      match ts with
      | nil => null
      | t0 :: r =>
        match fold_left (fun acc t => match acc with Some a => join_types a t | None => None end) r (Some t0) with
        | None => err_mismatch
        | Some t =>
          match fold_right (fun o acc => match o, acc with
                                         | Some (_, es), Some ls =>
                                           match cv_all (match coll_elem_type t with Some e => e | None => t end) es with
                                           | Some es' => Some (es' :: ls)
                                           | None => None
                                           end
                                         | _, _ => None
                                         end) (Some nil) ps with
          | Some ls => k t ls
          | None => err_invalid_type
          end
        end
      end.

Definition ob_array_contains_all (l : list value) : value :=
  match l with
  | _ :: _ :: nil =>
    with_arrays l (Value_Z None) (fun _ ls => match ls with
                                              | a :: b :: nil => Z01 (forallb (fun y => mem y a) b)
                                              | _ => Value_Z None
                                              end)
  | _ => err_count "array_contains_all"
  end.

Definition ob_array_overlaps (l : list value) : value :=
  match l with
  | _ :: _ :: nil =>
    with_arrays l (Value_Z None) (fun _ ls => match ls with
                                              | a :: b :: nil => Z01 (existsb (fun y => mem y a) b)
                                              | _ => Value_Z None
                                              end)
  | _ => err_count "array_overlaps"
  end.

Definition nested_type (t : string) : bool :=
  match coll_elem_type t with Some e => is_coll_type e | None => false end.

(** [unionize]: the elements of the arrays in order, without duplicates (one NULL at most) *)
Definition ob_array_union (l : list value) : value :=
  match l with
  | _ :: _ :: _ => with_arrays l (Value_A None) (fun t ls => Value_A (Some (t, dedup (List.concat ls))))
  | _ => err_count "array_union"
  end.

(** [intersect]: for arrays of scalars, the elements of the last array which are in every array, in the order
    of the last one (empty when an array is empty); for arrays of arrays, those of the distinct elements of the
    first array ([distinct_l]: the NULL first) *)
Definition ob_array_intersect (l : list value) : value :=
  match l with
  | _ :: _ :: _ =>
    with_arrays l (Value_A None) (fun t ls =>
      let in_all x := forallb (fun es => mem x es) ls in
      if nested_type t then
        match ls with
        | first :: _ => Value_A (Some (t, filter in_all (distinct_l first)))
        | nil => Value_A None
        end
      else if existsb (fun es => match es with nil => true | _ => false end) ls then Value_A (Some (t, nil))
      else Value_A (Some (t, dedup (filter in_all (List.last ls nil)))))
  | _ => err_count "array_intersect"
  end.

(** [except]: the elements of the first array which are not in the second, without duplicates; the NULL at
    its first position for arrays of scalars, first for arrays of arrays *)
Definition ob_array_except (l : list value) : value :=
  match l with
  | _ :: _ :: nil =>
    with_arrays l (Value_A None) (fun t ls =>
      match ls with
      | a :: b :: nil =>
        let keep x := negb (mem x b) in
        Value_A (Some (t, if nested_type t then filter keep (distinct_l a) else dedup (filter keep a)))
      | _ => Value_A None
      end)
  | _ => err_count "array_except"
  end.

(** ** One array *)

Definition with_array (f : string) (l : list value) (k : string -> list value -> value) : value :=
  match l with
  | a :: nil =>
    match arr_parts a with
    | Some (t, es) => k t es
    | None => if is_null a then Value_A None else if is_coll a then err_invalid_type else err_promotion
    end
  | _ => err_count f
  end.

Definition ob_array_distinct (l : list value) : value :=
  with_array "array_distinct" l (fun t es => Value_A (Some (t, distinct_l es))).

Fixpoint compact (l : list value) : list value :=
  match l with
  | x :: (y :: _) as r => if same x y then compact r else x :: compact r
  | _ => l
  end.

Definition ob_array_compact (l : list value) : value :=
  with_array "array_compact" l (fun t es => Value_A (Some (t, compact es))).

(** the order of [array_sort]: ascending, the NULLs last *)
Definition sort_le (x y : value) : bool :=
  if is_null y then true
  else if is_null x then false
  else match value_compare x y with Gt => false | _ => true end.

Fixpoint insert_sorted (x : value) (l : list value) : list value :=
  match l with
  | nil => [x]
  | y :: r => if sort_le x y then x :: l else y :: insert_sorted x r
  end.

Definition sort_values (l : list value) : list value := fold_right insert_sorted nil l.

(** the element type of an array of scalars, the error of [f] otherwise *)
Definition flat_elem (f : string) (t : string) : option string :=
  match coll_elem_type t with
  | Some e => if is_coll_type e then None else Some e
  | None => None
  end.

Definition ob_array_sort (l : list value) : value :=
  with_array "array_sort" l (fun t es =>
    match flat_elem "array_sort" t with
    | Some _ => Value_A (Some (t, sort_values es))
    | None => err_unsupported "array_sort with multi-dimension array"
    end).

(** the number of an element *)
Definition qc_of (v : value) : Qc := match rat_of_value v with Some q => Q2Qc q | None => Q2Qc 0 end.

(** a binary64 (or binary32) number, [None] when it is out of range *)
Definition fl (w32 : bool) (q : Qc) : option value :=
  let v := to_float w32 q in
  match float_parts v with
  | Some (F_Finite, _, _) | Some (F_NegZero, _, _) => Some v
  | _ => None
  end.

Definition int_in (k : ekind) (z : Z) : bool :=
  match k with
  | K_UInt => Z.leb 0 z && Z.leb z max_ubigint
  | _ => Z.leb min_bigint z && Z.leb z max_bigint
  end.

Definition int_value (k : ekind) (z : Z) : value :=
  match k with K_UInt => Value_I (Some (z, 1%nat)) | _ => Value_Z (Some z) end.

Definition range_name (k : ekind) : string :=
  match k with K_UInt => "BIGINT UNSIGNED" | K_Flt => "FLOAT" | K_Dbl => "DOUBLE" | _ => "BIGINT" end.

Definition int_of (v : value) : Z :=
  match v with Value_Z (Some z) | Value_I (Some (z, _)) => z | Value_bool (Some b) => if b then 1 else 0 | _ => 0 end.

(** the sum of the elements which are not NULL, checked at each step ([calc_array_sum]): an integer for the
    integers, a double for the others *)
Definition array_sum_of (k : ekind) (es : list value) : option value :=
  let xs := filter (fun x => negb (is_null x)) es in
  if is_int_kind k then
    match fold_left (fun acc x => match acc with
                                  | Some s => let s' := (s + int_of x)%Z in if int_in k s' then Some s' else None
                                  | None => None
                                  end) xs (Some 0%Z) with
    | Some s => Some (int_value k s)
    | None => None
    end
  else
    fold_left (fun acc x => match acc with
                            | Some s => fl false (Qcplus (qc_of s) (qc_of x))
                            | None => None
                            end) xs (Some (to_float false (Q2Qc 0)))%Z.

Definition numeric_elem (f : string) (t : string) (k : ekind -> value) : value :=
  match coll_elem_type t with
  | Some e =>
    match ekind_of e with
    | K_Coll => err_unsupported (f ++ " with multi-dimension array")
    | K_Str => err_unsupported (f ++ " with non-numeric type")
    | ke => k ke
    end
  | None => err_invalid_type
  end.

Definition ob_array_sum (l : list value) : value :=
  match l with
  | a :: nil => if is_null a then Value_Z None
                else with_array "array_sum" l (fun t es =>
                       numeric_elem "array_sum" t (fun k =>
                         match array_sum_of k es with Some v => v | None => err_range (range_name (if is_int_kind k then k else K_Dbl)) end))
  | _ => err_count "array_sum"
  end.

(** the sum divided by the number of elements, the NULLs included ([ObExprArrayAvg]); 0 for no element *)
Definition ob_array_avg (l : list value) : value :=
  match l with
  | a :: nil => if is_null a then Value_F None
                else with_array "array_avg" l (fun t es =>
                       numeric_elem "array_avg" t (fun k =>
                         match es with
                         | nil => to_float false (Q2Qc 0)
                         | _ =>
                           match array_sum_of k es with
                           | Some s =>
                             let d := qc_of (to_float false (qc_of s)) in
                             to_float false (Qcdiv d (Q2Qc (inject_Z (Z.of_nat (List.length es)))))
                           | None => err_range (range_name (if is_int_kind k then k else K_Dbl))
                           end
                         end))
  | _ => err_count "array_avg"
  end.

Definition extreme (gt : bool) (es : list value) : option value :=
  fold_left (fun acc x => if is_null x then acc
                          else match acc with
                               | None => Some x
                               | Some m => match value_compare x m with
                                           | Gt => if gt then Some x else acc
                                           | Lt => if gt then acc else Some x
                                           | Eq => acc
                                           end
                               end) es None.

Definition ob_array_extreme (f : string) (gt : bool) (l : list value) : value :=
  match l with
  | a :: nil => if is_null a then Value_Z None
                else with_array f l (fun t es =>
                       match coll_elem_type t with
                       | Some e => if is_coll_type e then err_unsupported "nested array"
                                   else match extreme gt es with Some v => v | None => elem_null e end
                       | None => err_invalid_type
                       end)
  | _ => err_count f
  end.

(** [array_difference]: 0, then the difference of each element and the one before it, in [BIGINT] for the
    integers (an unsigned integer read as a signed one), [FLOAT] and [DOUBLE] for the others; a NULL element
    is an error *)
Definition signed_of (k : ekind) (z : Z) : Z :=
  match k with K_UInt => if Z.ltb max_bigint z then (z - 18446744073709551616)%Z else z | _ => z end.

Fixpoint diffs (k : ekind) (prev : value) (l : list value) : option (list value) :=
  match l with
  | nil => Some nil
  | x :: r =>
    let d := if is_int_kind k then
               let z := (signed_of k (int_of x) - signed_of k (int_of prev))%Z in
               if int_in K_Int z then Some (Value_Z (Some z)) else None
             else fl (match k with K_Flt => true | _ => false end) (Qcminus (qc_of x) (qc_of prev)) in
    match d, diffs k x r with
    | Some v, Some vs => Some (v :: vs)
    | _, _ => None
    end
  end.

Definition ob_array_difference (l : list value) : value :=
  with_array "array_difference" l (fun t es =>
    numeric_elem "array_difference" t (fun k =>
      if existsb is_null es then err_unsupported "array_difference with array contains null element"
      else
        let rt := match k with K_Flt => "FLOAT" | K_Dbl => "DOUBLE" | _ => "BIGINT" end in
        match es with
        | nil => VArray rt nil
        | x :: _ => match diffs k x es with
                    | Some vs => VArray rt vs
                    | None => err_range (range_name (if is_int_kind k then K_Int else k))
                    end
        end)).

(** ** The arithmetic of arrays: [+] and [-] element by element in the common type (the arrays must have the
    same shape and no NULL element), [*] in [FLOAT] (as the vectors). A vector, or a value which is not an
    array, is left to [base] (the vectors, then the dialect). *)
Fixpoint arith (n : nat) (minus : bool) (t : string) (a b : list value) {struct n} : option (list value) :=
  let one (x y : value) : option value :=
    if is_null x || is_null y then None
    else match ekind_of t with
         | K_Coll =>
           match n, coll_elem_type t, x, y with
           | S n', Some e, Value_A (Some (_, xs)), Value_A (Some (_, ys)) =>
             option_map (fun l => Value_A (Some (t, l))) (arith n' minus e xs ys)
           | _, _, _, _ => None
           end
         | K_Str => None
         | (K_Int | K_UInt) as k =>
           let z := if minus then (int_of x - int_of y)%Z else (int_of x + int_of y)%Z in
           if int_in k z then Some (int_value k z) else None
         | K_Flt => fl true ((if minus then Qcminus else Qcplus) (qc_of x) (qc_of y))
         | K_Dbl => fl false ((if minus then Qcminus else Qcplus) (qc_of x) (qc_of y))
         end in
  let fix go (a b : list value) : option (list value) :=
    match a, b with
    | nil, nil => Some nil
    | x :: a', y :: b' =>
      match one x y, go a' b' with
      | Some v, Some vs => Some (v :: vs)
      | _, _ => None
      end
    | _, _ => None
    end in
  go a b.

(** the error of an arithmetic which fails, after [ObArrayExprUtils] *)
Fixpoint arith_error (n : nat) (minus : bool) (t : string) (a b : list value) {struct n} : value :=
  match ekind_of t with
  | K_Str => err_argument
  | K_Int | K_UInt | K_Flt | K_Dbl =>
    if Nat.eqb (List.length a) (List.length b) && negb (existsb is_null (a ++ b)) then err_range (range_name (ekind_of t))
    else err_mismatch
  | K_Coll => match n, coll_elem_type t with
              | S n', Some e =>
                if Nat.eqb (List.length a) (List.length b) && negb (existsb is_null (a ++ b)) then
                  match find (fun p => match fst p, snd p with
                                       | Value_A (Some (_, xs)), Value_A (Some (_, ys)) =>
                                         match arith n' minus e xs ys with None => true | Some _ => false end
                                       | _, _ => false
                                       end) (combine a b) with
                  | Some (Value_A (Some (_, xs)), Value_A (Some (_, ys))) => arith_error n' minus e xs ys
                  | _ => err_mismatch
                  end
                else err_mismatch
              | _, _ => err_mismatch
              end
  end.

Definition is_vector (v : value) : bool :=
  match v with Value_A (Some (t, _)) => is_vector_type t | _ => false end.

Definition ob_arith (minus : bool) (old : list value -> value) (l : list value) : value :=
  match l with
  | a :: b :: nil =>
    if is_vector a || is_vector b || negb (is_coll a || is_coll b) then old l
    else if is_null a || is_null b then Value_A None
    else match arr_parts a, arr_parts b with
         | Some (ta, xs), Some (tb, ys) =>
           match join_types ta tb with
           | Some t =>
             match coll_elem_type t, cv_all (match coll_elem_type t with Some e => e | None => t end) xs,
                   cv_all (match coll_elem_type t with Some e => e | None => t end) ys with
             | Some e, Some xs', Some ys' =>
               match arith 8 minus e xs' ys' with
               | Some r => Value_A (Some (t, r))
               | None => arith_error 8 minus e xs' ys'
               end
             | _, _, _ => err_invalid_type
             end
           | None => err_mismatch
           end
         | _, _ => err_invalid_type
         end
  | _ => old l
  end.

Definition ob_mult (old : list value -> value) (l : list value) : value :=
  match l with
  | a :: b :: nil =>
    if is_vector a || is_vector b || negb (is_coll a || is_coll b) then old l
    else if is_null a || is_null b then Value_A None
    else match arr_parts a, arr_parts b with
         | Some (ta, xs), Some (tb, ys) =>
           if nested_type ta || nested_type tb then err_mismatch
           else if negb (Nat.eqb (List.length xs) (List.length ys)) then Value_Err "Invalid dimension for vector."
           else if existsb is_null (xs ++ ys) then Value_Err "Null value"
           else
             let f x := qc_of (to_float true (qc_of x)) in
             match fold_right (fun p acc => match fl true (Qcmult (f (fst p)) (f (snd p))), acc with
                                            | Some v, Some vs => Some (v :: vs)
                                            | _, _ => None
                                            end) (Some nil) (combine xs ys) with
             | Some r => VArray "FLOAT" r
             | None => Value_Err "value is out of range"
             end
         | _, _ => err_invalid_type
         end
  | _ => old l
  end.

(** the other arithmetic operators fail on an array *)
Definition ob_no_arith (old : list value -> value) (l : list value) : value :=
  if existsb (fun v => is_coll v && negb (is_vector v)) l then err_invalid_type else old l.

(** ** The table *)

Definition ob_coll_set_funs (base : string -> option (list value -> value)) : list (string * (list value -> value)) :=
  let b s := match base s with Some f => f | None => fun _ => Value_Err ("unknown function " ++ s) end in
     ("array_contains", ob_array_contains)
  :: ("array_contains_all", ob_array_contains_all)
  :: ("array_overlaps", ob_array_overlaps)
  :: ("array_position", ob_array_position)
  :: ("array_distinct", ob_array_distinct)
  :: ("array_remove", ob_array_remove)
  :: ("array_compact", ob_array_compact)
  :: ("array_sort", ob_array_sort)
  :: ("array_union", ob_array_union)
  :: ("array_intersect", ob_array_intersect)
  :: ("array_except", ob_array_except)
  :: ("array_sum", ob_array_sum)
  :: ("array_avg", ob_array_avg)
  :: ("array_min", ob_array_extreme "array_min" false)
  :: ("array_max", ob_array_extreme "array_max" true)
  :: ("array_difference", ob_array_difference)
  :: ("+", ob_arith false (b "+")) :: ("plus", ob_arith false (b "plus"))
  :: ("-", ob_arith true (b "-")) :: ("minus", ob_arith true (b "minus"))
  :: ("*", ob_mult (b "*")) :: ("mult", ob_mult (b "mult"))
  :: ("/", ob_no_arith (b "/")) :: ("div", ob_no_arith (b "div"))
  :: nil.

(** ** The aggregate [array_agg]: the array of the values of the group (in the order of the rows, or of its
    [ORDER BY]); NULL for no row *)
Definition ob_array_agg (l : list value) : value :=
  match l with
  | nil => Value_A None
  | _ =>
    (* the values of a column have one type, which the model does not keep for a NULL: the elements are
       converted to the common type of those which are not NULL ([join_types]: an array of NULLs is an
       array of [TINYINT UNSIGNED] in the model) *)
    match map elem_type_of (filter (fun v => negb (is_null v)) l) with
    | Some t0 :: r =>
      match fold_left (fun acc o => match acc, o with Some a, Some b => join_types a b | _, _ => None end) r (Some t0) with
      | Some t => if is_coll_type t then match cv_all t l with Some es => VArray t es | None => ob_array l end
                  else ob_array l
      | None => ob_array l
      end
    | _ => ob_array l
    end
  end.

Definition ob_coll_set_agg (s : string) : option (list value -> value) :=
  if String.eqb s "array_agg" then Some ob_array_agg else None.

(** ** The table function [unnest]: a row for each position, the elements of the arrays side by side, the
    shorter arrays padded with NULL *)
Definition ob_unnest (l : list value) : list (list value) :=
  let ps := map arr_parts l in
  if (match l with nil => true | _ => false end)
     || existsb (fun o => match o with None => true | Some _ => false end) ps
  then (Value_Err "invalid type given for an argument" :: nil) :: nil
  else
    let cols := map (fun o => match o with
                              | Some (t, es) => (match coll_elem_type t with Some e => elem_null e | None => Value_Z None end, es)
                              | None => (Value_Z None, nil)
                              end) ps in
    let n := fold_left (fun m c => Nat.max m (List.length (snd c))) cols 0%nat in
    map (fun i => map (fun c => nth i (snd c) (fst c)) cols) (seq 0 n).

Definition ob_coll_set_table_fun (s : string) : option (list value -> list (list value)) :=
  if String.eqb s "unnest" then Some ob_unnest else None.
