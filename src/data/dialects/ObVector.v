(** * Vectors (OceanBase CE 4.4.2.1, MySQL mode)

    One of the groups of the functions on the collections of OceanBase ([ObCollections.v],
    [docs/COLLECTIONS.md]). [OceanBase.v] puts this table before its own functions; [base] is the table of
    the later groups and of the dialect, for the functions which this one completes ([+], [-], [*], [/] and
    the unary [-] on vectors).

    A vector is [Value_A (Some ("VECTOR(n)", l))], [l] its [n] elements, binary32 [Value_F] (a [VECTOR(n)]
    column; a string like ['[1,2.5,3]'] stored into it is read as below). The functions
    ([ob_expr_vector.cpp], [ob_expr_vector_similarity.cpp], [ob_array_expr_utils.cpp]) read their arguments
    as vectors of floats:
    - a vector, or an array of [FLOAT], is taken as it is;
    - an array of numbers or strings is converted element by element, each element read as a double, then
      converted to a float. A function of one argument ([vector_dims], [vector_norm]) converts strictly:
      a string which is not a number (blanks only count as 0), or a double beyond the largest float, is an
      error. A function of two arguments converts leniently (an implicit cast): the numeric prefix of a
      string ([' 12abc'] is 12, ['abc'] is 0), a double beyond the range of the floats is the largest float
      of its sign;
    - a string is read as a relaxed JSON array ([vtext]): its numbers ([+1], [.5], [1.], [01] are
      numbers), its strings which are numbers, [true] and [false]; any other element (null, an array, an
      object) and a double beyond the range of the floats are errors;
    - with a vector of [n] elements, the other argument of a function of two arguments, or of an
      arithmetic operation, is converted to a [VECTOR(n)]: it must have [n] elements, and a number of its
      text beyond the range of the floats is an infinity;
    - a NULL argument gives NULL, but the conversion of the other one still happens (and may fail); a
      NULL element is an error, so is a nested array, a map, a scalar which is not a string.

    The distances are doubles computed as the source computes them on an x86-64 server with AVX2 (the
    dispatch of [ObVectorL2Distance::l2_square_func], [ObVectorIpDistance::ip_distance_func],
    [ObVectorCosineDistance::cosine_similarity_func] chooses the AVX2 code): up to 4 elements, a loop which
    adds the float products (or the squares of the float differences, as doubles) to a double; above, 8 or
    4 float lanes which add the float products of the elements of their rank, whose sums are added in
    float, then added to the double, the remaining elements by the smaller loops. The normalization of
    [cosine_similarity] and [inner_product_similarity] ([ObVectorNormalize::L2_normalize_vector]) uses the
    AVX-512 sum of the squares ([l2_norm_square], fused multiply-adds on 16 lanes, then a halving tree), as
    the server chooses it on a CPU with AVX-512. Each step is modelled with the IEEE operations of
    [IEEE.v] ([vec_fadd], [vec_fmul], ...), on binary32 or binary64 as in the source. *)
Require Import List String Ascii ZArith Bool QArith Qcanon Qabs.
Require Import Bool3 IEEE Values ValueKit ObCollections.
Import ListNotations.
Import NullValues.
Open Scope string_scope.

(** ** IEEE arithmetic with the special values

    A float is a pair [(s, x)] of [IEEE.v]: [x] is its value when [s] is [F_Finite], [s] is [-0], an
    infinity or NaN otherwise. *)
Definition fl : Type := (fspecial * Qc)%type.

Definition q0 : Qc := Q2Qc (inject_Z 0).
Definition fl0 : fl := (F_Finite, q0).
Definition fnan : fl := (F_NaN, q0).
Definition finf (neg : bool) : fl := (if neg then F_NegInf else F_PosInf, q0).
Definition fzero (neg : bool) : fl := (if neg then F_NegZero else F_Finite, q0).

Definition qv (x : fl) : Q := this (snd x).

Definition f_is_nan (x : fl) : bool := match fst x with F_NaN => true | _ => false end.
Definition f_is_inf (x : fl) : bool := match fst x with F_PosInf | F_NegInf => true | _ => false end.
Definition f_is_zero (x : fl) : bool :=
  match fst x with F_NegZero => true | F_Finite => Qeq_bool (qv x) 0 | _ => false end.
(** the sign bit *)
Definition f_neg (x : fl) : bool :=
  match fst x with
  | F_NegZero | F_NegInf => true
  | F_Finite => negb (Qle_bool 0 (qv x))
  | _ => false
  end.

Definition vec_fopp (x : fl) : fl :=
  match fst x with
  | F_Finite => if Qeq_bool (qv x) 0 then fzero true else (F_Finite, Q2Qc (Qopp (qv x)))
  | F_NegZero => fl0
  | F_PosInf => finf true
  | F_NegInf => finf false
  | F_NaN => fnan
  end.

Definition vec_fabs (x : fl) : fl := if f_neg x then vec_fopp x else x.

Definition vec_fadd (f : format) (x y : fl) : fl :=
  match fst x, fst y with
  | F_NaN, _ | _, F_NaN => fnan
  | F_PosInf, F_NegInf | F_NegInf, F_PosInf => fnan
  | F_PosInf, _ | _, F_PosInf => finf false
  | F_NegInf, _ | _, F_NegInf => finf true
  | F_NegZero, F_NegZero => fzero true
  | _, _ => round_q f (Qplus (qv x) (qv y))
  end.

Definition vec_fsub (f : format) (x y : fl) : fl := vec_fadd f x (vec_fopp y).

Definition vec_fmul (f : format) (x y : fl) : fl :=
  let s := xorb (f_neg x) (f_neg y) in
  match fst x, fst y with
  | F_NaN, _ | _, F_NaN => fnan
  | (F_PosInf | F_NegInf), _ => if f_is_zero y then fnan else finf s
  | _, (F_PosInf | F_NegInf) => if f_is_zero x then fnan else finf s
  | _, _ => if f_is_zero x || f_is_zero y then fzero s else round_q f (Qmult (qv x) (qv y))
  end.

Definition vec_fdiv (f : format) (x y : fl) : fl :=
  let s := xorb (f_neg x) (f_neg y) in
  match fst x, fst y with
  | F_NaN, _ | _, F_NaN => fnan
  | (F_PosInf | F_NegInf), (F_PosInf | F_NegInf) => fnan
  | (F_PosInf | F_NegInf), _ => finf s
  | _, (F_PosInf | F_NegInf) => fzero s
  | _, _ => if f_is_zero y then (if f_is_zero x then fnan else finf s)
            else if f_is_zero x then fzero s else round_q f (Qdiv (qv x) (qv y))
  end.

Definition vec_fsqrt (f : format) (x : fl) : fl :=
  match fst x with
  | F_NaN | F_NegInf => fnan
  | F_PosInf | F_NegZero => x
  | F_Finite => if Qle_bool 0 (qv x) then sqrt_q f (qv x) else fnan
  end.

(** [x * y + z] rounded once ([_mm512_fmadd_ps]) *)
Definition vec_ffma (f : format) (x y z : fl) : fl :=
  match fst x, fst y, fst z with
  | F_Finite, F_Finite, F_Finite => round_q f (Qplus (Qmult (qv x) (qv y)) (qv z))
  | _, _, _ => vec_fadd f (vec_fmul f x y) z
  end.

(** [x < y] of two numbers which are not NaN, for the bounds of the similarities *)
Definition flt (x y : fl) : bool :=
  match fst x, fst y with
  | F_NaN, _ | _, F_NaN => false
  | F_NegInf, F_NegInf | F_PosInf, _ => false
  | F_NegInf, _ | _, F_PosInf => true
  | _, F_NegInf => false
  | _, _ => negb (Qle_bool (qv y) (qv x))
  end.

Definition add32 := vec_fadd binary32.
Definition sub32 := vec_fsub binary32.
Definition mul32 := vec_fmul binary32.
Definition div32 := vec_fdiv binary32.
Definition add64 := vec_fadd binary64.
Definition sub64 := vec_fsub binary64.
Definition mul64 := vec_fmul binary64.
Definition div64 := vec_fdiv binary64.

Definition fl_of_Z (z : Z) : fl := round_q binary64 (inject_Z z).

(** the double nearest to [q], [-0] when [q] is 0 and its text has a minus sign *)
Definition dbl_of (neg_zero : bool) (q : Q) : fl :=
  if Qeq_bool q 0 then fzero neg_zero else round_q binary64 q.

(** ** Values *)

(** the float of an element of a vector or of an array of [FLOAT] ([None] for a NULL element) *)
Definition fl_of_value (v : value) : option fl :=
  match v with
  | Value_F (Some (q, k)) => Some (special_of_tag (Nat.div (Nat.modulo k 10) 2), q)
  | _ => None
  end.

Definition value_of_f32 (x : fl) : value := VF true x.
Definition value_of_f64 (x : fl) : value := VF false x.

(** the dimension of [VECTOR(n)] *)
Definition vec_dim (t : string) : nat :=
  match paren_arg "VECTOR(" t with
  | Some s => match fst (parse_number s) with Num_Z z => Z.to_nat z | _ => 0%nat end
  | None => 0%nat
  end.

Definition VVec (n : nat) (l : list fl) : value :=
  Value_A (Some ("VECTOR(" ++ string_of_Z (Z.of_nat n) ++ ")", map value_of_f32 l)).

(** the largest float, [3.4028234663852886e38] *)
Definition flt_max : Q := Qmult (inject_Z (2 ^ 24 - 1)) (inject_Z (2 ^ 104)).

(** a double to a float: beyond the largest float, an error ([strict], "Out of range value for column") or
    the largest float of its sign *)
Definition f32_of_dbl (strict : bool) (d : fl) : option fl :=
  match fst d with
  | F_Finite =>
    if Qle_bool (Qabs (qv d)) flt_max then Some (round_q binary32 (qv d))
    else if strict then None
    else Some (if f_neg d then (F_Finite, Q2Qc (Qopp flt_max)) else (F_Finite, Q2Qc flt_max))
  | F_NegZero => Some d
  | _ => if strict then None else Some d
  end.

(** the string blanks *)
Definition blank_string (s : string) : bool := String.eqb (string_ltrim s) "".

Definition minus_first (s : string) : bool :=
  match string_ltrim s with String "-" _ => true | _ => false end.

(** the double of a string which is a number, in a JSON text or (strict) in an array *)
Definition dbl_of_text (s : string) : option fl :=
  let (n, ok) := parse_number s in
  if ok then Some (dbl_of (minus_first s) (this (Qc_of_num n))) else None.

(** the double of an element of an array of another type than [FLOAT]: [Some None] for a NULL element,
    [None] for an error *)
Definition dbl_of_elem (strict : bool) (v : value) : option (option fl) :=
  if is_null v then Some None else
  match v with
  | Value_Z (Some z) | Value_I (Some (z, _)) => Some (Some (fl_of_Z z))
  | Value_bool (Some b) => Some (Some (fl_of_Z (if b then 1 else 0)%Z))
  | Value_F (Some (q, k)) => Some (Some (special_of_tag (Nat.div (Nat.modulo k 10) 2), q))
  | Value_D (Some (q, _, _)) | Value_Q (Some q) => Some (Some (round_q binary64 (this q)))
  | Value_string (Some s) =>
    if strict then
      if blank_string s then Some (Some fl0)
      else match dbl_of_text s with Some d => Some (Some d) | None => None end
    else Some (Some (dbl_of (minus_first s) (this (Qc_of_num (parse_prefix s)))))
  | _ => None
  end.

(** ** The text of a vector: a relaxed JSON array

    ['[' e1, ..., en ']'], with blanks around, a comma after the last element; an element is a number
    ([parse_number]: [+1], [.5], [1.], [01], [1e2]), a string which is a number (blanks around it), [true]
    or [false], [null] (any case); [None] for an invalid text or another element (an array, an object).
    A [VECTOR(n)] takes the numbers only (a string or a boolean is an error). *)
Definition is_blank_char (c : ascii) : bool :=
  Ascii.eqb c " " || Ascii.eqb c (ascii_of_nat 9) || Ascii.eqb c (ascii_of_nat 10) || Ascii.eqb c (ascii_of_nat 13).

Fixpoint skip_blanks (l : list ascii) : list ascii :=
  match l with c :: r => if is_blank_char c then skip_blanks r else l | nil => nil end.

Definition is_num_char (c : ascii) : bool :=
  let n := nat_of_ascii c in
  (Nat.leb 48 n && Nat.leb n 57) || Ascii.eqb c "+" || Ascii.eqb c "-" || Ascii.eqb c "." || Ascii.eqb c "e"
  || Ascii.eqb c "E".

Definition is_letter (c : ascii) : bool :=
  let n := nat_of_ascii c in (Nat.leb 65 n && Nat.leb n 90) || (Nat.leb 97 n && Nat.leb n 122).

Fixpoint take_while (p : ascii -> bool) (l : list ascii) : list ascii * list ascii :=
  match l with
  | c :: r => if p c then let (a, b) := take_while p r in (c :: a, b) else (nil, l)
  | nil => (nil, nil)
  end.

(** the inside of a JSON string, up to its closing quote; a backslash keeps the next character *)
Fixpoint jstring (l : list ascii) (acc : list ascii) : option (string * list ascii) :=
  match l with
  | c :: r =>
    if Ascii.eqb c """" then Some (string_of_list_ascii (rev acc), r)
    else if Ascii.eqb c "\" then match r with d :: r' => jstring r' (d :: acc) | nil => None end
    else jstring r (c :: acc)
  | nil => None
  end.

Definition vec_lower_ascii (c : ascii) : ascii :=
  let n := nat_of_ascii c in if Nat.leb 65 n && Nat.leb n 90 then ascii_of_nat (n + 32) else c.

(** an element of the text: a number, another value (a string, a boolean: [false]), or NULL *)
Definition jval : Type := (option fl * bool)%type.

(** one element: its double *)
Definition jelem (l : list ascii) : option (jval * list ascii) :=
  match l with
  | c :: r =>
    if Ascii.eqb c """" then
      match jstring r nil with
      | Some (s, r') => if blank_string s then None
                        else match dbl_of_text s with Some d => Some ((Some d, false), r') | None => None end
      | None => None
      end
    else if is_letter c then
      let (w, r') := take_while is_letter l in
      let w := string_of_list_ascii (map vec_lower_ascii w) in
      if String.eqb w "true" then Some ((Some (fl_of_Z 1), false), r')
      else if String.eqb w "false" then Some ((Some fl0, false), r')
      else if String.eqb w "null" then Some ((None, true), r')
      else None
    else if is_num_char c then
      let (w, r') := take_while is_num_char l in
      match dbl_of_text (string_of_list_ascii w) with Some d => Some ((Some d, true), r') | None => None end
    else None
  | nil => None
  end.

Fixpoint jelems (fuel : nat) (l : list ascii) (acc : list jval) : option (list jval) :=
  match fuel with
  | O => None
  | S fuel' =>
    match jelem (skip_blanks l) with
    | Some (d, r) =>
      match skip_blanks r with
      | c :: r' =>
        if Ascii.eqb c "]" then (match skip_blanks r' with nil => Some (rev (d :: acc)) | _ => None end)
        else if Ascii.eqb c "," then
          match skip_blanks r' with
          | c' :: r'' => if Ascii.eqb c' "]" then (match skip_blanks r'' with
                                                   | nil => Some (rev (d :: acc)) | _ => None end)
                         else jelems fuel' r' (d :: acc)
          | nil => None
          end
        else None
      | nil => None
      end
    | None => None
    end
  end.

(** the elements of the text of a vector *)
Definition vtext (s : string) : option (list jval) :=
  let l := list_ascii_of_string s in
  match skip_blanks l with
  | c :: r =>
    if Ascii.eqb c "[" then
      match skip_blanks r with
      | c' :: r' => if Ascii.eqb c' "]" then (match skip_blanks r' with nil => Some nil | _ => None end)
                    else jelems (List.length l) r nil
      | nil => None
      end
    else None
  | nil => None
  end.

(** ** The arguments of the functions *)

(** the result of the conversion of an argument: NULL, an error, or the floats (a NULL element is [None]) *)
Inductive varg : Type :=
| VA_null : varg
| VA_err : string -> varg
| VA_vec : list (option fl) -> varg.

Definition err_arg : string := "Invalid argument".
Definition err_range : string := "Out of range value for column".
Definition err_json : string := "Invalid JSON text.".
Definition err_nested : string := "array type mismatch found between definition and data".
Definition err_dim : string := "Invalid dimension for vector.".
Definition err_null : string := "Null value".

(** the kind of an argument *)
Inductive vkind : Type :=
| K_null : vkind
| K_str : string -> vkind
| K_vec : nat -> list value -> vkind
| K_arr : string -> list value -> vkind  (* an array of scalars: its element type *)
| K_bad : string -> vkind.

Definition vkind_of (v : value) : vkind :=
  if is_null v then K_null else
  match v with
  | Value_string (Some s) => K_str s
  | Value_A (Some (t, l)) =>
    if is_vector_type t then K_vec (vec_dim t) l
    else match coll_elem_type t with
         | Some e => if is_array_type e || is_map_type e || is_vector_type e then K_bad err_nested else K_arr e l
         | None => K_bad "Invalid data type for the operation"
         end
  | _ => K_bad err_arg
  end.

Fixpoint all_some {A : Type} (l : list (option A)) : option (list A) :=
  match l with
  | nil => Some nil
  | Some x :: r => match all_some r with Some y => Some (x :: y) | None => None end
  | None :: _ => None
  end.

(** the floats of the elements of a vector or of an array of [FLOAT] *)
Definition floats_of (l : list value) : list (option fl) := map fl_of_value l.

(** an array of another element type, converted to floats *)
Definition cast_elems (strict : bool) (l : list value) : varg :=
  match all_some (map (dbl_of_elem strict) l) with
  | Some ds =>
    match all_some (map (fun o => match o with
                                  | Some d => match f32_of_dbl strict d with Some x => Some (Some x) | None => None end
                                  | None => Some None
                                  end) ds) with
    | Some xs => VA_vec xs
    | None => VA_err err_range
    end
  | None => VA_err "Truncated incorrect DOUBLE value"
  end.

(** the text of a vector to [ARRAY(FLOAT)] ([to_vec = false]: a double beyond the floats is an error) or
    to [VECTOR(n)] (it is an infinity) *)
Definition cast_text (to_vec : bool) (s : string) : varg :=
  match vtext s with
  | Some ds =>
    if to_vec then
      if existsb (fun e => negb (snd e)) ds then VA_err err_arg
      else VA_vec (map (fun e => match fst e with Some d => Some (round_q binary32 (qv d)) | None => None end) ds)
    else match all_some (map (fun e => match fst e with
                                      | Some d => match f32_of_dbl true d with Some x => Some (Some x) | None => None end
                                      | None => Some None
                                      end) ds) with
         | Some xs => VA_vec xs
         | None => VA_err err_range
         end
  | None => VA_err err_json
  end.

(** an argument as an [ARRAY(FLOAT)] *)
Definition to_floats (strict : bool) (v : value) : varg :=
  match vkind_of v with
  | K_null => VA_null
  | K_str s => cast_text false s
  | K_vec _ l => VA_vec (floats_of l)
  | K_arr e l => if String.eqb e "FLOAT" then VA_vec (floats_of l) else cast_elems strict l
  | K_bad m => VA_err m
  end.

(** an argument as a [VECTOR(n)], with an argument which is a vector of [n] elements *)
Definition to_vector (n : nat) (v : value) : varg :=
  let dim r := match r with
               | VA_vec xs => if Nat.eqb (List.length xs) n then r else VA_err "inconsistent dimension"
               | _ => r
               end in
  match vkind_of v with
  | K_null => VA_null
  | K_str s => dim (cast_text true s)
  | K_vec m l => if Nat.eqb m n then VA_vec (floats_of l) else VA_err err_nested
  | K_arr e l => dim (if String.eqb e "FLOAT" then VA_vec (floats_of l) else cast_elems false l)
  | K_bad m => VA_err m
  end.

(** the two arguments of a distance, a similarity or an operation ([ObArrayExprUtils::calc_cast_type2]):
    a vector imposes its type to the other argument; otherwise both are [ARRAY(FLOAT)] (an array leniently)
    *)
Definition vec_args (a b : value) : varg * varg :=
  match vkind_of a, vkind_of b with
  | K_vec n _, K_vec m _ => if Nat.eqb n m then (to_floats false a, to_floats false b)
                            else (VA_err err_dim, VA_err err_dim)
  | K_vec n _, _ => (to_floats false a, to_vector n b)
  | _, K_vec n _ => (to_vector n a, to_floats false b)
  | _, _ => (to_floats false a, to_floats false b)
  end.

(** the result of a function of two vectors: the errors of the conversions first, then NULL, then the
    dimensions and the NULL elements are errors *)
Definition with_pair (a b : value) (f : list fl -> list fl -> value) : value :=
  match vec_args a b with
  | (VA_err m, _) | (_, VA_err m) => Value_Err m
  | (VA_null, _) | (_, VA_null) => Value_F None
  | (VA_vec xa, VA_vec xb) =>
    if negb (Nat.eqb (List.length xa) (List.length xb)) then Value_Err err_dim
    else match all_some xa, all_some xb with
         | Some fa, Some fb => f fa fb
         | _, _ => Value_Err err_null
         end
  end.

Definition with_one (v : value) (f : list fl -> value) : value :=
  match to_floats true v with
  | VA_err m => Value_Err m
  | VA_null => Value_F None
  | VA_vec xs => match all_some xs with Some fs => f fs | None => Value_Err err_null end
  end.

(** ** The loops of the source *)

Definition pairs_map (f : fl -> fl -> fl) (a b : list fl) : list fl :=
  map (fun p => f (fst p) (snd p)) (combine a b).

(** the lanes of a SIMD loop: lane [j] of [k] adds the floats [j], [j + k], ... from +0 *)
Fixpoint lanes_go (k fuel : nat) (acc ts : list fl) : list fl :=
  match fuel with
  | O => acc
  | S fuel' => match ts with
               | nil => acc
               | _ => lanes_go k fuel' (pairs_map add32 acc (firstn k ts)) (skipn k ts)
               end
  end.

Definition lanes (k : nat) (ts : list fl) : list fl := lanes_go k (List.length ts) (repeat fl0 k) ts.

(** [sum[0] + sum[1] + ...] in float *)
Definition seq_sum (l : list fl) : fl :=
  match l with x :: r => fold_left add32 r x | nil => fl0 end.

(** the sums of the lanes by [_mm256_hadd_ps] twice, then the two halves *)
Definition hadd8 (l : list fl) : fl :=
  match l with
  | [s0; s1; s2; s3; s4; s5; s6; s7] => add32 (add32 (add32 s0 s1) (add32 s2 s3)) (add32 (add32 s4 s5) (add32 s6 s7))
  | _ => seq_sum l
  end.

Definition mult_of (k n : nat) : nat := (k * Nat.div n k)%nat.

(** *** The inner product ([ip_distance] of AVX2), on the float products [ts] *)
Definition ip_normal (d : fl) (ts : list fl) : fl := fold_left add64 ts d.

Definition ip_simd4_extra (d : fl) (ts : list fl) : fl :=
  let m := mult_of 4 (List.length ts) in
  ip_normal (add64 d (seq_sum (lanes 4 (firstn m ts)))) (skipn m ts).

Definition ip_simd8_extra (d : fl) (ts : list fl) : fl :=
  let m := mult_of 8 (List.length ts) in
  ip_simd4_extra (add64 d (seq_sum (lanes 8 (firstn m ts)))) (skipn m ts).

Definition ip_sum (ts : list fl) : fl :=
  let n := List.length ts in
  if Nat.ltb 8 n then ip_simd8_extra fl0 ts
  else if Nat.ltb 4 n then ip_simd4_extra fl0 ts
  else ip_normal fl0 ts.

Definition vec_inner (a b : list fl) : fl := ip_sum (pairs_map mul32 a b).

(** *** The square of the L2 distance ([l2_square] of AVX2) *)
Definition l2_normal (a b : list fl) : fl :=
  fold_left (fun s d => add64 s (mul64 d d)) (pairs_map sub32 a b) fl0.

Definition sq_diffs (a b : list fl) : list fl := map (fun d => mul32 d d) (pairs_map sub32 a b).

Definition l2_simd4_extra (a b : list fl) : fl :=
  let n := List.length a in
  let m := mult_of 4 n in
  let s := seq_sum (lanes 4 (sq_diffs (firstn m a) (firstn m b))) in
  if Nat.ltb m n then add64 s (l2_normal (skipn m a) (skipn m b)) else s.

Definition l2_simd8_extra (a b : list fl) : fl :=
  let n := List.length a in
  let m := mult_of 8 n in
  let s := hadd8 (lanes 8 (sq_diffs (firstn m a) (firstn m b))) in
  if Nat.ltb m n then add64 s (l2_simd4_extra (skipn m a) (skipn m b)) else s.

Definition l2_square (a b : list fl) : fl :=
  let n := List.length a in
  if Nat.ltb 8 n then l2_simd8_extra a b else if Nat.ltb 4 n then l2_simd4_extra a b else l2_normal a b.

(** *** The sum of the squares of AVX-512 ([l2_norm_square]): 16 lanes of fused multiply-adds (two
    accumulators while 32 elements remain), a masked tail, then [_mm512_reduce_add_ps] *)
Definition fma_lanes (acc xs : list fl) : list fl :=
  map (fun p => match p with
                | (r, Some x) => vec_ffma binary32 x x r
                | (r, None) => r
                end) (combine acc (map Some xs ++ repeat None (List.length acc - List.length xs))).

Fixpoint norm_sq32 (fuel : nat) (r r0 xs : list fl) : list fl * list fl :=
  match fuel with
  | O => (r, xs)
  | S fuel' =>
    if Nat.leb 32 (List.length xs)
    then norm_sq32 fuel' (fma_lanes r (firstn 16 xs)) (fma_lanes r0 (firstn 16 (skipn 16 xs))) (skipn 32 xs)
    else (pairs_map add32 r r0, xs)
  end.

Fixpoint halve (fuel : nat) (l : list fl) : fl :=
  match fuel with
  | O => seq_sum l
  | S fuel' =>
    match l with
    | [x] => x
    | _ => let h := Nat.div (List.length l) 2 in halve fuel' (pairs_map add32 (firstn h l) (skipn h l))
    end
  end.

Definition norm_square512 (a : list fl) : fl :=
  let z := repeat fl0 16 in
  let (r, rest) := norm_sq32 (List.length a) z z a in
  let (r, rest) := if Nat.leb 16 (List.length rest) then (fma_lanes r (firstn 16 rest), skipn 16 rest)
                   else (r, rest) in
  let r := fma_lanes r rest in
  halve 5 r.

(** [ObVectorNormalize::L2_normalize_vector]: divided by its norm (a float) unless the sum of its
    squares is 0 or within [0.00001] of 1; an empty vector is an error *)
Definition vec_normalize (a : list fl) : list fl :=
  let s := norm_square512 a in
  let eps := round_q binary32 (Qmake 1 100000) in
  if flt fl0 s && flt eps (vec_fabs (sub32 (fl_of_Z 1) s)) then
    let nl := vec_fsqrt binary32 s in map (fun x => div32 x nl) a
  else a.

(** *** Cosine, norm, L1 *)
(** [ip / sqrt (|a|^2 * |b|^2)]; [None] (NULL) when a norm is 0 ([cosine_similarity] of AVX2) *)
Definition cos_sim (a b : list fl) : option fl :=
  let na := vec_inner a a in
  let nb := vec_inner b b in
  if f_is_zero na || f_is_zero nb then None
  else Some (div64 (vec_inner a b) (vec_fsqrt binary64 (mul64 na nb))).

Definition norm_square (a : list fl) : fl := fold_left (fun s x => add64 s (mul32 x x)) a fl0.

Definition l1_sum (a b : list fl) : fl := fold_left (fun s d => add64 s (vec_fabs d)) (pairs_map sub32 a b) fl0.

(** ** The functions *)

Definition fl_one : fl := fl_of_Z 1.
Definition fl_two : fl := fl_of_Z 2.

(** a distance: an infinite distance is an error ([calc_distance]) *)
Definition dist_result (d : fl) : value :=
  if f_is_inf d then Value_Err "distance value is overflow" else value_of_f64 d.

Definition clamp1 (x : fl) : fl :=
  if flt fl_one x then fl_one else if flt x (vec_fopp fl_one) then vec_fopp fl_one else x.

(** the metrics of [VECTOR_DISTANCE] and [VECTOR_SIMILARITY]: [COSINE], [DOT], [EUCLIDEAN], [MANHATTAN] *)
Definition vd_cosine (a b : list fl) : value :=
  match cos_sim a b with
  | None => Value_F None
  | Some s => if f_is_nan s then Value_Err "cosine value is nan" else dist_result (sub64 fl_one (clamp1 s))
  end.

Definition vd_dot (a b : list fl) : value := dist_result (vec_inner a b).

Definition vd_l2 (a b : list fl) : value :=
  match a with nil => Value_F None | _ => dist_result (vec_fsqrt binary64 (l2_square a b)) end.

Definition vd_l1 (a b : list fl) : value :=
  let s := l1_sum a b in
  if f_is_inf s then Value_Err "Result value was out of range" else dist_result s.

Definition vd_l2sq (a b : list fl) : value := dist_result (l2_square a b).

(** [negative_inner_product]: the inner product negated unless it is 0 *)
Definition vd_neg_dot (a b : list fl) : value :=
  let d := vec_inner a b in
  if f_is_inf d then Value_Err "distance value is overflow"
  else if f_is_zero d then value_of_f64 d else value_of_f64 (vec_fopp d).

(** the similarities: [(1 + d) / 2] of the inner product of the normalized vectors (bounded to [-1, 1]
    for [COSINE]), [1 / (1 + d)] of the square of the L2 distance *)
Definition vs_cosine (a b : list fl) : value :=
  match a with
  | nil => Value_Err "No memory or reach tenant memory limit"
  | _ => value_of_f64 (div64 (add64 fl_one (clamp1 (vec_inner (vec_normalize a) (vec_normalize b)))) fl_two)
  end.

Definition vs_dot (a b : list fl) : value :=
  match a with
  | nil => Value_Err "No memory or reach tenant memory limit"
  | _ => value_of_f64 (div64 (add64 fl_one (vec_inner (vec_normalize a) (vec_normalize b))) fl_two)
  end.

Definition vs_l2 (a b : list fl) : value := value_of_f64 (div64 fl_one (add64 fl_one (l2_square a b))).

Definition vec_dims (a : list fl) : value := Value_Z (Some (Z.of_nat (List.length a))).

Definition vec_norm (a : list fl) : value :=
  let s := norm_square a in
  if f_is_inf s then Value_Err "Result value was out of range" else value_of_f64 (vec_fsqrt binary64 s).

Definition err_count : value := Value_Err "Incorrect parameter count".

Definition fun2 (f : list fl -> list fl -> value) (l : list value) : value :=
  match l with [a; b] => with_pair a b f | _ => err_count end.

Definition fun1 (f : list fl -> value) (l : list value) : value :=
  match l with [a] => with_one a f | _ => err_count end.

(** the metric of [VECTOR_DISTANCE (a, b, m)] (a keyword, given as its name in lower case by the
    translation) *)
Definition metric (default : string) (l : list value) : option (value * value * string) :=
  match l with
  | [a; b] => Some (a, b, default)
  | [a; b; Value_string (Some m)] => Some (a, b, m)
  | _ => None
  end.

Definition vector_distance (l : list value) : value :=
  match metric "euclidean" l with
  | Some (a, b, m) =>
    if String.eqb m "cosine" then with_pair a b vd_cosine
    else if String.eqb m "dot" then with_pair a b vd_dot
    else if String.eqb m "euclidean" then with_pair a b vd_l2
    else if String.eqb m "manhattan" then with_pair a b vd_l1
    else Value_Err "syntax error"
  | None => Value_Err "syntax error"
  end.

Definition vector_similarity (l : list value) : value :=
  match metric "cosine" l with
  | Some (a, b, m) =>
    if String.eqb m "cosine" then with_pair a b vs_cosine
    else if String.eqb m "dot" then with_pair a b vs_dot
    else if String.eqb m "euclidean" then with_pair a b vs_l2
    else if String.eqb m "manhattan" then Value_Err "Internal error"
    else Value_Err "syntax error"
  | None => Value_Err "syntax error"
  end.

(** ** The arithmetic of vectors ([ObExprAdd], [ObExprMinus], [ObExprMul] on collections,
    [ObArrayExprUtils::vector_datum_add]): with a vector of [n] elements, the other operand is converted to
    a [VECTOR(n)]; the operation is done element by element on floats, an infinite element is an error;
    [/] and the unary [-] of a vector are errors *)
Definition is_vec_value (v : value) : bool :=
  match v with Value_A (Some (t, _)) => is_vector_type t | _ => false end.

Definition vec_arith (op : fl -> fl -> fl) (a b : value) : value :=
  let n := match vkind_of a, vkind_of b with K_vec n _, _ | _, K_vec n _ => n | _, _ => 0%nat end in
  let r := with_pair a b (fun x y =>
             let z := pairs_map op x y in
             if existsb f_is_inf z then Value_Err "Array value is out of range in 'FLOAT'" else VVec n z) in
  match r with Value_F None => Value_A None | _ => r end.

Definition with_base (base : string -> option (list value -> value)) (name : string) (l : list value) : value :=
  match base name with Some f => f l | None => Value_Err "unknown function" end.

Definition vec_op (base : string -> option (list value -> value)) (name : string) (op : fl -> fl -> fl)
           (l : list value) : value :=
  match l with
  | [a; b] => if is_vec_value a || is_vec_value b then vec_arith op a b else with_base base name l
  | _ => with_base base name l
  end.

Definition vec_error_op (base : string -> option (list value -> value)) (name : string) (l : list value) : value :=
  if existsb is_vec_value l then err_invalid_type else with_base base name l.

Definition ob_vector_funs (base : string -> option (list value -> value)) : list (string * (list value -> value)) :=
  ("cosine_distance", fun2 vd_cosine)
  :: ("inner_product", fun2 vd_dot)
  :: ("negative_inner_product", fun2 vd_neg_dot)
  :: ("l1_distance", fun2 vd_l1)
  :: ("l2_distance", fun2 vd_l2)
  :: ("l2_squared", fun2 vd_l2sq)
  :: ("cosine_similarity", fun2 vs_cosine)
  :: ("inner_product_similarity", fun2 vs_dot)
  :: ("l2_similarity", fun2 vs_l2)
  :: ("vector_dims", fun1 vec_dims)
  :: ("vector_norm", fun1 vec_norm)
  :: ("vector_distance", vector_distance)
  :: ("vector_similarity", vector_similarity)
  :: ("+", vec_op base "+" add32)
  :: ("-", vec_op base "-" sub32)
  :: ("*", vec_op base "*" mul32)
  :: ("/", vec_error_op base "/")
  :: ("neg", vec_error_op base "neg")
  :: nil.

(** ** The equality of a vector ([=], [<>], [!=], [IN] with one element)

    With a vector, the other operand is converted to its [VECTOR(n)] as for the distances (a string, an
    array leniently); the floats are compared one by one ([-0] equals [0]). Arrays of different lengths, two
    vectors of different dimensions, a NULL element or a failed conversion are errors; [<], [<=], [>], [>=]
    and [<=>] are errors, as for the other collections. *)
Definition fl_eqb (x y : fl) : bool :=
  match fst x, fst y with
  | (F_Finite | F_NegZero), (F_Finite | F_NegZero) => Qeq_bool (qv x) (qv y)
  | F_PosInf, F_PosInf => true
  | F_NegInf, F_NegInf => true
  | _, _ => false
  end.

Definition vec_eq (a b : value) : option bool :=
  match vec_args a b with
  | (VA_vec xa, VA_vec xb) =>
    if Nat.eqb (List.length xa) (List.length xb) then
      match all_some xa, all_some xb with
      | Some fa, Some fb => Some (forallb (fun p => fl_eqb (fst p) (snd p)) (combine fa fb))
      | _, _ => None
      end
    else None
  | _ => None
  end.

Definition vec_eq3 (neg : bool) (a b : value) : bool3 :=
  if (is_null a || is_null b)%bool then unknown3
  else match vec_eq a b with
       | Some r => bool3_of_bool (if neg then negb r else r)
       | None => unknown3
       end.

Definition vec_cmp_error (p : string) (l : list value) : bool :=
  existsb (String.eqb p) ["<"; "<="; ">"; ">="; "<=>"]
  || (existsb (String.eqb p) ["in"; "not in"] && Nat.ltb 2 (List.length l))
  || (existsb (String.eqb p) ["="; "<>"; "!="; "in"; "not in"]
      && match l with
         | a :: b :: nil => if (is_null a || is_null b)%bool then false
                            else match vec_eq a b with Some _ => false | None => true end
         | _ => true
         end).
