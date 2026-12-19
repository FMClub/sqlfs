(** * Constructors, conversions and access of arrays (OceanBase CE 4.4.2.1, MySQL mode)

    One of the groups of the functions on the collections of OceanBase ([ObCollections.v],
    [docs/COLLECTIONS.md]). [OceanBase.v] puts this table before its own functions; [base] is the table of
    the dialect, for the functions which this one completes ([reverse] of a string).

    Every function was checked on OceanBase CE 4.4.2.1 ([tools/spec/oceanbase/collections-build.test], recorded
    in [4.4.2.1/collections-build.result], checked by [src/testing/Test_OB442_collections_build.v]) and read in
    the source of the tag [v4.4.2_CE_BP1] ([src/sql/engine/expr/ob_expr_array_*.cpp], [ob_expr_element_at.cpp],
    [ob_expr_cardinality.cpp], [ob_expr_string_to_array.cpp], [ob_array_expr_utils.cpp],
    [ob_expr_result_type_util.cpp], [deps/oblib/src/lib/udt/]):
    - [element_at(a, i)]: the element [i] (from 1) of [a]; NULL out of the array;
    - [cardinality(a)]: the number of scalar elements of [a] (into the nested arrays: [cardinality([[1,2],[3]])]
      is 3; a NULL array inside counts for nothing); [array_length(a)]: the number of its elements;
    - [array_to_string(a, sep [, null])]: the scalar elements of [a] (into the nested arrays, skipping a NULL
      array) joined by [sep]; a NULL element is [null], or is left out;
    - [string_to_array(s, sep [, null])]: the pieces of [s] between the [sep]s (its characters when [sep] is
      NULL, [s] itself when [sep] is empty, nothing when [s] is empty); a piece equal to [null] is NULL;
    - [array_range(end)], [array_range(start, end [, step])]: the integers from [start] (0) to [end] excluded,
      by [step] (1); [end] < 0 alone or [step] = 0 is "Invalid argument", more than 2000000 elements is
      "Size overflow" ([MAX_ARRAY_ELEMENT_SIZE]);
    - [array_append(a, v)], [array_prepend(a, v)]: [v] after (before) the elements of [a];
      [array_concat(a1, ..., an)]: the elements of every [ai];
    - [array_slice(a, offset [, length])]: the elements of [a] from [offset] (from the end when negative) on
      [length] elements (up to the [-length]th element from the end when negative) ([get_subarray]);
    - [reverse(a)]: the elements of [a] in the reverse order.
    The integer arguments are converted as a [BIGINT]: a decimal is rounded ([element_at([1,2], 1.6)] is 2), a
    string is read up to its first character which is not a digit ([array_range('2.6')] is [[0,1]]). A
    collection argument which is not an array, or a string argument which is not a string, is an error. *)
Require Import List String Ascii ZArith QArith Qcanon.
Require Import IEEE Values ValueKit ObCollections.
Import ListNotations.
Import NullValues.
Open Scope string_scope.

Definition err_promotion : value := Value_Err "invalid obj type for type promotion".
Definition err_mismatch : value := Value_Err "array type mismatch found between definition and data".
Definition err_param_count : value := Value_Err "Incorrect parameter count".
Definition err_invalid_arg : value := Value_Err "Invalid argument".

Definition is_array_value (v : value) : bool :=
  match v with Value_A (Some (t, _)) => is_array_type t | _ => false end.

(** a string argument ([VARCHAR]): a NULL of any type is accepted *)
Definition is_str_arg (v : value) : bool :=
  match v with Value_string _ | Value_C _ => true | _ => is_null v end.

Definition str_of (v : value) : option string :=
  match v with Value_string (Some s) | Value_C (Some (s, _)) => Some s | _ => None end.

(** an integer argument, as a [BIGINT] ([get_int] of an argument whose calculation type is [ObIntType]) *)
Definition clamp64 (z : Z) : Z := Z.max (-9223372036854775808) (Z.min 9223372036854775807 z).

Definition ob_int (v : value) : option Z :=
  match v with
  | Value_string (Some s) | Value_C (Some (s, _)) => Some (clamp64 (my_int_prefix s))
  | _ => match int_arg false lenient v with Some z => Some (clamp64 z) | None => None end
  end.

(** ** The element type of an array to which an element or an array is added

    [ObArrayExprUtils::deduce_array_type] and [ObExprResultTypeUtil::get_array_calc_type]: two element types
    give the same one; two integers [BIGINT], a string [VARCHAR], two [FLOAT]s [FLOAT], the other numbers
    [DOUBLE]; a decimal is taken as a [FLOAT] when it has at most 9 digits, as a [DOUBLE] otherwise. The
    arrays of arrays join their elements, and must have the same depth. *)
Definition calc2 (a b : string) : string :=
  if String.eqb a b then a
  else if is_int_type a && is_int_type b then "BIGINT"
  else if String.prefix "VARCHAR" a || String.prefix "VARCHAR" b then varchar_elem
  else if String.eqb a "FLOAT" && String.eqb b "FLOAT" then "FLOAT"
  else "DOUBLE".

Fixpoint join_arr (fuel : nat) (a b : string) : option string :=
  match fuel with
  | O => None
  | S f =>
    if String.eqb a b then Some a
    else if is_array_type a && is_array_type b then
      match coll_elem_type a, coll_elem_type b with
      | Some ea, Some eb => match join_arr f ea eb with Some e => Some ("ARRAY(" ++ e ++ ")") | None => None end
      | _, _ => None
      end
    else if (is_array_type a || is_array_type b || is_map_type a || is_map_type b || is_vector_type a
             || is_vector_type b)%bool then None
    else Some (calc2 a b)
  end.

Fixpoint ndigits (fuel : nat) (z : Z) : Z :=
  match fuel with O => 0 | S f => if Z.eqb z 0 then 0 else 1 + ndigits f (z / 10) end%Z.

(** the calculation type of a scalar added to an array *)
Definition push_type (v : value) : option string :=
  match v with
  | Value_D (Some (q, _, s)) =>
    if Z.leb (ndigits 40 (Z.abs (Qc_trunc q)) + Z.of_nat s) 9 then Some "FLOAT" else Some "DOUBLE"
  | Value_Q (Some _) => Some "DOUBLE"
  | _ => elem_type_of v
  end.

(** the element type of the array [a] with [v] added; [None] for a mismatch *)
Definition push_elem_type (e : string) (v : value) : option string :=
  if is_null v then Some e
  else match v with
       | Value_A (Some (u, _)) => if is_array_type e then join_arr 8 e u else None
       | _ => if is_array_type e || is_map_type e || is_vector_type e then None
              else match push_type v with
                   | Some c => Some (if String.eqb c e then e else calc2 e c)
                   | None => None
                   end
       end.

(** [array_append] ([front] false) and [array_prepend] ([front] true) *)
Definition ob_array_push (front : bool) (l : list value) : value :=
  match l with
  | a :: v :: nil =>
    match a with
    | Value_A (Some (ta, xs)) =>
      match coll_elem_type ta with
      | Some e =>
        if negb (is_array_type ta) then err_invalid_type else
        match push_elem_type e v with
        | Some e' =>
          match conv_all e' xs, conv_elem e' v with
          | Some ys, Some y => VArray e' (if front then y :: ys else ys ++ [y])
          | _, _ => err_invalid_type
          end
        | None => if is_coll v then err_mismatch else err_invalid_type
        end
      | None => err_invalid_type
      end
    | _ => if is_null a then Value_A None else err_promotion
    end
  | _ => err_param_count
  end.

(** [array_concat(a1, ..., an)] *)
Definition ob_array_concat (l : list value) : value :=
  match l with
  | nil => err_param_count
  | _ =>
    if existsb (fun v => negb (is_null v || is_array_value v)) l then err_invalid_type
    else
      let ts := flat_map (fun v => match v with Value_A (Some (t, _)) => [t] | _ => nil end) l in
      match ts with
      | nil => Value_A None
      | t :: r =>
        match fold_left (fun acc u => match acc with Some a => join_arr 9 a u | None => None end) r (Some t) with
        | Some tj =>
          (* a NULL of the type NULL (the literal, [Value_Z None]) makes the result NULL ([calc_result_typeN]); a
             NULL array (of a column) is skipped ([eval_array_concat]), and the result is NULL when every array is *)
          if existsb (fun v => match v with Value_Z None => true | _ => false end) l || negb (existsb is_array_value l) then Value_A None
          else match coll_elem_type tj with
               | Some e =>
                 match conv_all e (flat_map (fun v => match v with Value_A (Some (_, xs)) => xs | _ => nil end) l) with
                 | Some es => Value_A (Some (tj, es))
                 | None => err_invalid_type
                 end
               | None => err_invalid_type
               end
        | None => err_mismatch
        end
      end
  end.

(** ** Access *)

(** a string element has the binary collation of the element type of the array ([element_at(['x'], 1) = 'X']
    is 0 under the [utf8mb4_general_ci] of the session) *)
Definition bin_elem (v : value) : value :=
  match v with Value_string (Some s) => Value_C (Some (s, "utf8mb4_bin")) | _ => v end.

(** [element_at(a, i)] ([ObExprElementAt]): the type of the result is that of the elements *)
Definition ob_element_at (l : list value) : value :=
  match l with
  | a :: i :: nil =>
    match a with
    | Value_A (Some (t, xs)) =>
      if negb (is_array_type t || is_vector_type t) then err_promotion
      else match coll_elem_type t with
           | Some e =>
             if is_null i then elem_null e
             else match ob_int i with
                  | Some k => if Z.leb 1 k && Z.leb k (Z.of_nat (List.length xs)) then bin_elem (nth (Z.to_nat (k - 1)) xs (elem_null e))
                              else elem_null e
                  | None => elem_null e
                  end
           | None => err_promotion
           end
    | _ => if is_null a then Value_Z None else err_promotion
    end
  | _ => err_param_count
  end.

(** the number of scalar elements of a collection ([ObIArrayType::cardinality]: that of the data of a nested
    array; a map: the number of its values) *)
Fixpoint coll_card (v : value) : nat :=
  match v with
  | Value_A (Some (t, l)) =>
    if is_map_type t then match l with [_; Value_A (Some (_, vs))] => List.length vs | _ => 0 end
    else fold_right (fun x n => (match x with
                                 | Value_A (Some _) => coll_card x
                                 | Value_A None => if is_array_type t then 0 else 1
                                 | _ => 1
                                 end + n)%nat) 0%nat l
  | _ => 0
  end.

Definition ob_cardinality (l : list value) : value :=
  match l with
  | v :: nil => match v with
                | Value_A (Some _) => Value_Z (Some (Z.of_nat (coll_card v)))
                | _ => if is_null v then Value_Z None else err_promotion
                end
  | _ => err_param_count
  end.

Definition ob_array_length (l : list value) : value :=
  match l with
  | v :: nil => match v with
                | Value_A (Some (t, xs)) =>
                  if is_array_type t || is_vector_type t then Value_Z (Some (Z.of_nat (List.length xs))) else err_promotion
                | _ => if is_null v then Value_Z None else err_promotion
                end
  | _ => err_param_count
  end.

(** ** Conversions to and from strings *)

(** the texts of the scalar elements of an array, into the nested arrays (a NULL array is left out); [None]
    for a NULL element *)
Fixpoint leaf_texts (v : value) : list (option string) :=
  match v with
  | Value_A (Some (_, l)) =>
    flat_map (fun x => match x with
                       | Value_A (Some _) => leaf_texts x
                       | Value_A None => nil
                       | _ => if is_null x then [None]
                              else [match x with
                                    | Value_string (Some s) => Some s
                                    | _ => match ob_flt_text x with Some s => Some s | None => text_of x end
                                    end]
                       end) l
  | _ => nil
  end.

(** [array_to_string(a, sep [, null])] ([ObExprArrayToString]) *)
Definition ob_array_to_string (l : list value) : value :=
  match l with
  | a :: sep :: rest =>
    match rest with
    | nil | _ :: nil =>
      if negb (is_null a || is_array_value a) || negb (forallb is_str_arg (sep :: rest)) then err_promotion
      else match a, str_of sep with
           | Value_A (Some _), Some d =>
             let nul := match rest with n :: _ => str_of n | nil => None end in
             Value_string (Some (String.concat d (flat_map (fun o => match o with
                                                                    | Some s => [s]
                                                                    | None => match nul with Some n => [n] | None => nil end
                                                                    end) (leaf_texts a))))
           | _, _ => Value_string None
           end
    | _ => err_param_count
    end
  | _ => err_param_count
  end.

(** the pieces of [s] between the occurrences of [d] (not empty) *)
Fixpoint split_on (fuel : nat) (d s : string) (acc : string) : list string :=
  match fuel with
  | O => [acc ++ s]
  | S f =>
    match s with
    | EmptyString => [acc]
    | String c r =>
      if String.prefix d s then acc :: split_on f d (substring (String.length d) (String.length s - String.length d) s) ""
      else split_on f d r (acc ++ String c EmptyString)
    end
  end.

(** [string_to_array(s, sep [, null])] ([ObExprStringToArray]) *)
Definition ob_string_to_array (l : list value) : value :=
  match l with
  | s :: sep :: rest =>
    match rest with
    | nil | _ :: nil =>
      if negb (forallb is_str_arg (s :: sep :: rest)) then err_promotion
      else match str_of s with
           | None => Value_A None
           | Some s =>
             let nul := match rest with n :: _ => str_of n | nil => None end in
             let pieces := if String.eqb s "" then nil
                           else match str_of sep with
                                | None => utf8_chars s
                                | Some "" => [s]
                                | Some d => split_on (String.length s) d s ""
                                end in
             VArray varchar_elem (map (fun p => match nul with
                                                | Some n => if String.eqb p n then Value_string None else Value_string (Some p)
                                                | None => Value_string (Some p)
                                                end) pieces)
           end
    | _ => err_param_count
    end
  | _ => err_param_count
  end.

(** ** Ranges and slices *)

Definition max_array_size : Z := 2000000.

(** [array_range] ([ObExprArrayRange::eval_array_range]) *)
Definition ob_array_range (l : list value) : value :=
  match l with
  | nil => err_param_count
  | _ =>
    if Nat.ltb 3 (List.length l) then err_invalid_arg
    else if existsb is_null l then Value_A None
    else match map ob_int l with
         | [Some e] =>
           if Z.ltb e 0 then err_invalid_arg
           else if Z.ltb max_array_size e then Value_Err "Size overflow"
           else VArray "BIGINT" (map (fun i => Value_Z (Some (Z.of_nat i))) (seq 0 (Z.to_nat e)))
         | Some s :: Some e :: r =>
           let st := match r with [Some k] => Some k | nil => Some 1%Z | _ => None end in
           match st with
           | Some k =>
             if Z.eqb k 0 then err_invalid_arg
             else if (Z.ltb 0 k && Z.leb e s) || (Z.ltb k 0 && Z.leb s e) then VArray "BIGINT" nil
             else let n := ((Z.abs (e - s) - 1) / Z.abs k + 1)%Z in
                  if Z.ltb max_array_size n then Value_Err "Size overflow"
                  else VArray "BIGINT" (map (fun i => Value_Z (Some (s + Z.of_nat i * k)%Z)) (seq 0 (Z.to_nat n)))
           | None => err_invalid_arg
           end
         | _ => err_invalid_arg
         end
  end.

(** [array_slice(a, offset [, length])] ([ObExprArraySlice::get_subarray]) *)
Definition subarray (n off len : Z) (has_len : bool) : Z * Z :=
  let left := if Z.ltb 0 off then off else Z.max 1 (n + off + 1) in
  let right :=
    if Z.eqb off 0 || Z.ltb n off || (has_len && Z.ltb len 0 && Z.leb (n + len) 0) then 0
    else if has_len then
      if Z.ltb len 0 then n + len + 1
      else Z.min (n + 1) (if Z.leb 0 off then off + len
                          else left + Z.max 0 (if Z.leb 0 (off + n) then len else n + off + len))
    else n + 1 in
  if Z.ltb right left then (1, 1)%Z else (left, right).

Definition ob_array_slice (l : list value) : value :=
  match l with
  | a :: off :: rest =>
    match rest with
    | nil | _ :: nil =>
      match a with
      | Value_A (Some (t, xs)) =>
        if negb (is_array_type t) then err_promotion
        else if existsb is_null (off :: rest) then Value_A None
        else match ob_int off, match rest with [x] => ob_int x | _ => Some 0%Z end with
             | Some o, Some n =>
               let (lft, rgt) := subarray (Z.of_nat (List.length xs)) o n (match rest with [_] => true | _ => false end) in
               Value_A (Some (t, firstn (Z.to_nat (rgt - lft)) (skipn (Z.to_nat (lft - 1)) xs)))
             | _, _ => Value_A None
             end
      | _ => if is_null a then Value_A None else err_promotion
      end
    | _ => err_param_count
    end
  | _ => err_param_count
  end.

(** [reverse] of an array; [base] for the other values *)
Definition ob_reverse (base : string -> option (list value -> value)) (l : list value) : value :=
  match l with
  | Value_A (Some (t, xs)) :: nil => if is_array_type t then Value_A (Some (t, rev xs)) else err_invalid_type
  | _ => match base "reverse" with Some f => f l | None => err_invalid_type end
  end.

(** [CAST(x AS FLOAT)]: a [FLOAT] (binary32), the double of [x] rounded to the nearest float; it is written
    with 6 significant digits ([ob_flt_text]) *)
Definition ob_cast_float (base : string -> option (list value -> value)) (l : list value) : value :=
  match base "cast_double" with
  | Some f => match f l with
              | Value_F (Some (x, k)) as r =>
                match special_of_tag (Nat.div (Nat.modulo k 10) 2) with
                | F_Finite => to_float true x
                | _ => r
                end
              | Value_F None => Value_F None
              | r => r
              end
  | None => err_invalid_type
  end.

Definition ob_coll_build_funs (base : string -> option (list value -> value)) : list (string * (list value -> value)) :=
  ("array", ob_array)
  :: ("element_at", ob_element_at)
  :: ("cardinality", ob_cardinality)
  :: ("array_length", ob_array_length)
  :: ("array_to_string", ob_array_to_string)
  :: ("string_to_array", ob_string_to_array)
  :: ("array_range", ob_array_range)
  :: ("array_append", ob_array_push false)
  :: ("array_prepend", ob_array_push true)
  :: ("array_concat", ob_array_concat)
  :: ("array_slice", ob_array_slice)
  :: ("reverse", ob_reverse base)
  :: ("cast_float", ob_cast_float base)
  :: nil.
