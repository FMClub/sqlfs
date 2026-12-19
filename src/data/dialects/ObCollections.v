(** * The collections of OceanBase (MySQL mode): arrays, maps and vectors (OceanBase CE 4.4.2.1)

    A collection is a [Value_A (Some (t, l))] of [Values.v]: [t] is its type as [DESC] prints it, [l] its
    elements (a map is the pair of arrays of its keys and of its values, the keys in ascending order, as
    [ObMapType] keeps them). This file is the core shared by the functions on collections:
    - the types: [coll_elem_type] ([ARRAY(t)] gives [t]), [map_types];
    - the kind of a scalar element ([elem_type_of]), the type of the elements of an array of several values
      ([join_elem_type], after [ObArrayExprUtils::deduce_array_element_type]) and the conversion of a value to
      an element type ([conv_elem]);
    - the constructor [ARRAY (e1, ..., en)] and [[e1, ..., en]] ([ob_array], [ob_expr_array.cpp]; a map is not an
      element: "Invalid data type for the operation");
    - the equality of two collections ([coll_eq3]: [=], [!=] and [<>]; the other comparisons are errors,
      [coll_cmp_error]).
    The functions of the collections are in the tables of the files of their groups, which [OceanBase.v]
    puts before its own ([ObCollBuild.v], [ObCollSet.v], [ObCollMap.v], [ObCollLambda.v], [ObVector.v]).
    See [docs/COLLECTIONS.md] for the design, the probes and what each group models. *)
Require Import List String Ascii ZArith Bool QArith Qcanon.
Require IEEE Temporal.
Require Import Bool3 Values ValueKit Json.
Import ListNotations.
Import NullValues.
Open Scope string_scope.

(** ** Types *)

(** the inside of [NAME(...)]: [paren_arg "ARRAY(" "ARRAY(INT)"] is [Some "INT"] *)
Definition paren_arg (prefix t : string) : option string :=
  if String.prefix prefix t then
    let n := String.length prefix in
    let m := String.length t in
    if Nat.ltb n m then Some (substring n (m - n - 1) t) else None
  else None.

Definition is_array_type (t : string) : bool := String.prefix "ARRAY(" t.
Definition is_map_type (t : string) : bool := String.prefix "MAP(" t.
Definition is_vector_type (t : string) : bool := String.prefix "VECTOR(" t.

(** the type of the elements of an array ([FLOAT] for a vector) *)
Definition coll_elem_type (t : string) : option string :=
  if is_vector_type t then Some "FLOAT" else paren_arg "ARRAY(" t.

(** the comma of [MAP(k,v)] which is not inside parentheses *)
Fixpoint top_comma (depth : nat) (l : list ascii) (acc : list ascii) : option (string * string) :=
  match l with
  | nil => None
  | c :: r =>
    if Ascii.eqb c "("%char then top_comma (S depth) r (c :: acc)
    else if Ascii.eqb c ")"%char then top_comma (pred depth) r (c :: acc)
    else if Ascii.eqb c ","%char && Nat.eqb depth 0 then
      Some (string_of_list_ascii (rev acc), string_of_list_ascii r)
    else top_comma depth r (c :: acc)
  end.

(** the types of the keys and of the values of a map *)
Definition map_types (t : string) : option (string * string) :=
  match paren_arg "MAP(" t with
  | Some kv => top_comma 0 (list_ascii_of_string kv) nil
  | None => None
  end.

(** the elements of a collection, the keys and the values of a map *)
Definition coll_elems (v : value) : option (string * list value) :=
  match v with Value_A (Some p) => Some p | _ => None end.

Definition map_parts (v : value) : option (list value * list value) :=
  match v with
  | Value_A (Some (t, Value_A (Some (_, ks)) :: Value_A (Some (_, vs)) :: nil)) =>
    if is_map_type t then Some (ks, vs) else None
  | _ => None
  end.

Definition VArray (elem : string) (l : list value) : value := Value_A (Some ("ARRAY(" ++ elem ++ ")", l)).

Definition VMap (kt vt : string) (ks vs : list value) : value :=
  Value_A (Some ("MAP(" ++ kt ++ "," ++ vt ++ ")", [VArray kt ks; VArray vt vs])).

(** ** Elements *)

(** the element types of the scalars ([ob_is_array_supported_type], [get_deduce_element_type]): the
    integers are [BIGINT] (unsigned: [BIGINT UNSIGNED]), the decimals and the doubles [DOUBLE], the floats
    [FLOAT], the strings [VARCHAR(262144)]; [None] for a type which is not an element type (dates, JSON:
    "array element type not supported") *)
Definition varchar_elem : string := "VARCHAR(262144)".

Definition elem_type_of (v : value) : option string :=
  match v with
  | Value_Z _ => Some "BIGINT"
  (* a boolean is a [TINYINT(1)], whose element type is [INT]: [array(true)] is [ARRAY(INT)] *)
  | Value_bool _ => Some "INT"
  | Value_I (Some (_, 1%nat)) => Some "BIGINT UNSIGNED"
  | Value_I _ => Some "BIGINT"
  | Value_D _ | Value_Q _ => Some "DOUBLE"
  | Value_F (Some (_, k)) => Some (if Nat.odd k then "FLOAT" else "DOUBLE")
  | Value_F None => Some "DOUBLE"
  | Value_string _ | Value_C _ => Some varchar_elem
  | Value_A (Some (t, _)) => Some t
  | _ => None
  end.

Definition elem_rank (t : string) : nat :=
  if String.prefix "VARCHAR" t then 5
  else if String.eqb t "DOUBLE" then 4
  else if String.eqb t "FLOAT" then 3
  else if String.eqb t "BIGINT UNSIGNED" then 2
  else 1.

(** the integer element types and their ranges *)
Definition int_type_range (t : string) : option (Z * Z) :=
  if String.eqb t "TINYINT" then Some ((-128)%Z, 127%Z)
  else if String.eqb t "SMALLINT" then Some ((-32768)%Z, 32767%Z)
  else if String.eqb t "MEDIUMINT" then Some ((-8388608)%Z, 8388607%Z)
  else if String.eqb t "INT" then Some ((-2147483648)%Z, 2147483647%Z)
  else if String.eqb t "BIGINT" then Some ((-9223372036854775808)%Z, 9223372036854775807%Z)
  else if String.eqb t "TINYINT UNSIGNED" then Some (0%Z, 255%Z)
  else if String.eqb t "SMALLINT UNSIGNED" then Some (0%Z, 65535%Z)
  else if String.eqb t "MEDIUMINT UNSIGNED" then Some (0%Z, 16777215%Z)
  else if String.eqb t "INT UNSIGNED" then Some (0%Z, 4294967295%Z)
  else if String.eqb t "BIGINT UNSIGNED" then Some (0%Z, 18446744073709551615%Z)
  else None.

Definition is_int_type (t : string) : bool := match int_type_range t with Some _ => true | None => false end.
Definition is_unsigned_type (t : string) : bool :=
  match int_type_range t with Some (lo, _) => Z.eqb lo 0 | None => false end.

(** the element type of two scalar element types: the string wins, then the double, the float; two
    different integer types give [BIGINT] ([array(CAST(1 AS UNSIGNED), -1)] is [ARRAY(BIGINT)], [array(true,
    1)] too) ([ObExprResultTypeUtil::get_deduce_element_type]) *)
Definition join_scalar (a b : string) : string :=
  if is_int_type a && is_int_type b then (if String.eqb a b then a else "BIGINT")
  else if Nat.leb (elem_rank a) (elem_rank b) then b else a.

(** the element type of the arrays of two element types: arrays of the same depth, their scalars joined
    ([join_scalar]); [None] when the depths differ ("array type mismatch") *)
Fixpoint join_elem (fuel : nat) (a b : string) : option string :=
  match fuel with
  | O => None
  | S f =>
    if String.eqb a b then Some a
    else if is_array_type a && is_array_type b then
      match coll_elem_type a, coll_elem_type b with
      | Some ea, Some eb => match join_elem f ea eb with Some e => Some ("ARRAY(" ++ e ++ ")") | None => None end
      | _, _ => None
      end
    else if (is_array_type a || is_array_type b || is_vector_type a || is_vector_type b || is_map_type a
             || is_map_type b)%bool then None
    else Some (join_scalar a b)
  end.

(** the element type of the arguments of [ARRAY]: the NULLs do not count; [TINYINT UNSIGNED] when every
    argument is NULL (the default of [deduce_array_element_type]); [None] when the arguments mix collections
    and scalars, or have a type which is not an element type *)
(** the joined type of two element types: two arrays of the same depth give the array of the joined type of their
    elements ([[[2],[1.0]]] is an [ARRAY(ARRAY(DOUBLE))], [[[1],['a']]] an [ARRAY(ARRAY(VARCHAR(262144)))]); an
    array and a scalar, or arrays of different depths, have none *)
Fixpoint join_types_n (n : nat) (a b : string) : option string :=
  if String.eqb a b then Some a
  else if is_vector_type a || is_vector_type b then None
  else if is_array_type a && is_array_type b then
    match n, paren_arg "ARRAY(" a, paren_arg "ARRAY(" b with
    | S n', Some x, Some y => option_map (fun e => "ARRAY(" ++ e ++ ")") (join_types_n n' x y)
    | _, _, _ => None
    end
  else if is_array_type a || is_array_type b then None
  else Some (join_scalar a b).

Definition join_elem_type (l : list value) : option string :=
  let ts := map elem_type_of (filter (fun v => negb (is_null v)) l) in
  match ts with
  | nil => Some "TINYINT UNSIGNED"
  | Some t :: r =>
    fold_left (fun acc o => match acc, o with
                            | Some a, Some b => join_types_n 8 a b
                            | _, _ => None
                            end) r (Some t)
  | None :: _ => None
  end.

(** the NULL element of an element type *)
Definition elem_null (t : string) : value :=
  if String.prefix "VARCHAR" t then Value_string None
  else if String.eqb t "DOUBLE" || String.eqb t "FLOAT" then Value_F None
  else if is_array_type t || is_map_type t || is_vector_type t then Value_A None
  else Value_Z None.

(** the conversion of a value to an element type; [None] when it has no value of the type. An unsigned
    integer beyond [BIGINT] is clamped ([array(18446744073709551615, -1)] is [[9223372036854775807,-1]]); a
    float is written with its 6 digits ([ob_flt_text]); an array is converted element by element to an array
    type of the same depth ([[[1]] = [[1.5]]] compares two [ARRAY(ARRAY(DOUBLE))]). *)
Fixpoint conv_elem (t : string) (v : value) {struct v} : option value :=
  if is_null v then Some (elem_null t)
  else if String.prefix "VARCHAR" t then
    match v with
    | Value_A _ => None
    | _ => match ob_flt_text v with
           | Some s => Some (Value_string (Some s))
           | None => match text_of v with Some s => Some (Value_string (Some s)) | None => None end
           end
    end
  else if String.eqb t "DOUBLE" || String.eqb t "FLOAT" then
    match v with
    | Value_F (Some (x, k)) => Some (if String.eqb t "FLOAT" then (if Nat.odd k then v else to_float true x)
                                     else if Nat.odd k then Value_F (Some (x, pred k)) else v)
    | _ => match rat_of_value v with
           | Some q => Some (to_float (String.eqb t "FLOAT") (Q2Qc q))
           | None => None
           end
    end
  else if is_array_type t || is_map_type t || is_vector_type t then
    match v with
    | Value_A (Some (u, l)) =>
      if String.eqb t u then Some v
      else if is_array_type t && is_array_type u then
        match coll_elem_type t with
        | Some e =>
          match (fix go (l : list value) : option (list value) :=
                   match l with
                   | nil => Some nil
                   | x :: r => match conv_elem e x, go r with
                               | Some y, Some ys => Some (y :: ys)
                               | _, _ => None
                               end
                   end) l with
          | Some es => Some (Value_A (Some (t, es)))
          | None => None
          end
        | None => None
        end
      else None
    | _ => None
    end
  else if String.eqb t "BIGINT UNSIGNED" then
    match v with
    | Value_Z (Some z) | Value_I (Some (z, _)) => Some (Value_I (Some (z, 1%nat)))
    | _ => None
    end
  else
    match v with
    | Value_Z (Some z) => Some (Value_Z (Some z))
    | Value_I (Some (z, _)) => Some (Value_Z (Some (Z.min z 9223372036854775807)))
    | Value_bool (Some b) => Some (Value_Z (Some (if b then 1 else 0)%Z))
    | _ => None
    end.

Fixpoint conv_all (t : string) (l : list value) : option (list value) :=
  match l with
  | nil => Some nil
  | v :: r => match conv_elem t v, conv_all t r with
              | Some w, Some ws => Some (w :: ws)
              | _, _ => None
              end
  end.

Definition err_invalid_type : value := Value_Err "Invalid data type for the operation".
Definition err_elem_type : value := Value_Err "array element type not supported".

(** ** [ARRAY (e1, ..., en)] and [[e1, ..., en]] ([ObExprArray::eval_array]) *)
Definition is_map (v : value) : bool := match v with Value_A (Some (t, _)) => is_map_type t | _ => false end.

Definition ob_array (l : list value) : value :=
  if existsb is_map l then err_invalid_type else
  match join_elem_type l with
  | Some t =>
    match conv_all t l with
    | Some es => VArray t es
    | None => err_invalid_type
    end
  | None =>
    if existsb (fun v => match elem_type_of v with None => negb (is_null v) | Some _ => false end) l
    then err_elem_type else err_invalid_type
  end.

(** ** The conversion of a text to a collection

    A string is converted to a collection type ([ObArrayCastUtils::string_cast], [ob_array_cast.cpp]) by the
    relaxed JSON parser of OceanBase ([JSN_RELAXED_FLAG]: a comma may end an array, [NULL] is in any case;
    anything else is "Invalid JSON text"); the text must be an array, whose items are converted to the element
    type ([add_json_node_to_array]): a number to an integer type is rounded to even and must be in its range
    (a [BIGINT] takes an unsigned integer modulo [2^64], a [BIGINT UNSIGNED] a negative one), a string to a
    number must be a number ("Data truncated"), a number to a string is its text (a decimal as a double:
    [1e2] is ["100.0"]), [true] is [1] or ["true"]; a [VARCHAR(n)] holds at most [n] characters ("Data too
    long"); an array of arrays is not empty. [Value_Err] for a text which does not convert. *)
Definition kw_at (k s : string) : bool := String.prefix k (string_map lower_ascii (substring 0 (String.length k) s)).

Fixpoint rjson_value (fuel : nat) (s : string) : option (json * string) :=
  match fuel with
  | O => None
  | S f =>
    let s := skip_ws s in
    if kw_at "null" s then Some (JNull, substring 4 (String.length s - 4) s)
    else if kw_at "true" s then Some (JBool true, substring 4 (String.length s - 4) s)
    else if kw_at "false" s then Some (JBool false, substring 5 (String.length s - 5) s)
    else match s with
         | String c r =>
           if Ascii.eqb c """" then
             match take_str (String.length r) r with Some (a, b) => Some (JStr a, b) | None => None end
           else if Ascii.eqb c "[" then
             (fix items (g : nat) (t : string) (acc : list json) : option (json * string) :=
                match g with
                | O => None
                | S g =>
                  match skip_ws t with
                  | String "]" t => Some (JArr (rev acc), t)
                  | _ =>
                    match rjson_value f t with
                    | Some (v, t) =>
                      match skip_ws t with
                      | String "," t => items g t (v :: acc)
                      | String "]" t => Some (JArr (rev (v :: acc)), t)
                      | _ => None
                      end
                    | None => None
                    end
                  end
                end) f r nil
           else let (t, rest) := take_num s in if valid_number t then Some (JNum t, rest) else None
         | EmptyString => None
         end
  end.

Definition rjson_parse (s : string) : option json :=
  match rjson_value (S (String.length s)) s with
  | Some (v, rest) => match skip_ws rest with EmptyString => Some v | _ => None end
  | None => None
  end.

Definition is_int_text (t : string) : bool :=
  negb (existsb (fun c => Ascii.eqb c "."%char || Ascii.eqb c "e"%char || Ascii.eqb c "E"%char) (list_ascii_of_string t)).

(** [n] rounded to an integer, ties to even *)
Definition qc_rint (q : Qc) : Z :=
  if Z.ltb (Qnum q) 0 then Z.opp (IEEE.round_half_even (Z.opp (Qnum q)) (Zpos (Qden q)))
  else IEEE.round_half_even (Qnum q) (Zpos (Qden q)).

Definition num_q (n : num) : Qc := match n with Num_Z z => Qc_of_Z z | Num_Q q => q end.

(** the text of a double of the JSON parser: an integer is written with [.0] *)
Definition json_double_text (q : Qc) : string :=
  if Z.eqb (Zpos (Qden q)) 1 && Z.ltb (Z.abs (Qnum q)) (10 ^ 15) then string_of_Z (Qnum q) ++ ".0"
  else match text_of (to_float false q) with Some x => x | None => "" end.

(** the integer of a JSON item for an integer type [t] *)
Definition json_int (t : string) (j : json) : option Z :=
  match int_type_range t with
  | Some (lo, hi) =>
    let in_range z := if Z.leb lo z && Z.leb z hi then Some z else None in
    match j with
    | JBool b => Some (if b then 1 else 0)%Z
    | JNum x =>
      let (n, ok) := parse_number x in
      if negb ok then None
      else if is_int_text x then
        let z := match n with Num_Z z => z | Num_Q q => Qc_round q end in
        if String.eqb t "BIGINT" then
          (if Z.leb z 18446744073709551615 && Z.leb (-9223372036854775808) z then Some (s64 z) else None)
        else if String.eqb t "BIGINT UNSIGNED" then
          (if Z.leb z 18446744073709551615 && Z.leb (-9223372036854775808) z then Some (u64 z) else None)
        else in_range z
      else in_range (qc_rint (num_q n))
    | JStr x =>
      let (n, ok) := parse_number x in
      match n with
      | Num_Z z => if ok && is_int_text x && negb (String.eqb (string_rtrim x) "") && String.eqb (string_ltrim x) x
                      && String.eqb (string_rtrim x) x
                   then in_range z else None
      | Num_Q _ => None
      end
    | _ => None
    end
  | None => None
  end.

(** a JSON item as an element of type [t] *)
Fixpoint json_elem (t : string) (j : json) {struct j} : option value :=
  match j with
  | JNull => Some (elem_null t)
  | JArr l =>
    if is_array_type t then
      match coll_elem_type t with
      | Some e =>
        match (fix go (l : list json) : option (list value) :=
                 match l with
                 | nil => Some nil
                 | x :: r => match json_elem e x, go r with Some y, Some ys => Some (y :: ys) | _, _ => None end
                 end) l with
        | Some es => Some (Value_A (Some (t, es)))
        | None => None
        end
      | None => None
      end
    else None
  | _ =>
    if is_array_type t || is_map_type t || is_vector_type t then None
    else if String.prefix "VARCHAR" t then
      let txt := match j with
                 | JStr x => Some x
                 | JBool b => Some (if b then "true" else "false")
                 | JNum x => let (n, ok) := parse_number x in
                             if negb ok then None
                             else if is_int_text x then Some (string_of_Z (match n with Num_Z z => z | Num_Q q => Qc_round q end))
                             else Some (json_double_text (num_q n))
                 | _ => None
                 end in
      match txt, paren_arg "VARCHAR(" t with
      | Some x, Some w => match Temporal.digits_of w with
                          | Some n => if Z.leb (Z.of_nat (List.length (utf8_chars x))) n then Some (Value_string (Some x))
                                      else None
                          | None => Some (Value_string (Some x))
                          end
      | Some x, None => Some (Value_string (Some x))
      | None, _ => None
      end
    else if String.eqb t "DOUBLE" || String.eqb t "FLOAT" then
      match j with
      | JBool b => Some (to_float (String.eqb t "FLOAT") (Qc_of_Z (if b then 1 else 0)))
      | JNum x | JStr x => let (n, ok) := parse_number x in
                           if ok then Some (to_float (String.eqb t "FLOAT") (num_q n)) else None
      | _ => None
      end
    else match json_int t j with
         | Some z => Some (if String.eqb t "BIGINT UNSIGNED" then Value_I (Some (z, 1%nat)) else Value_Z (Some z))
         | None => None
         end
  end.

Definition err_json : value := Value_Err "Invalid JSON text.".

(** the collection of type [t] which a text gives *)
Definition ob_coll_of_text (t : string) (s : string) : value :=
  match rjson_parse s with
  | Some (JArr l) =>
    match coll_elem_type t with
    | Some e =>
      if (is_array_type e && Nat.eqb (List.length l) 0)%bool then Value_Err "array type mismatch found between definition and data"
      else match json_elem t (JArr l) with
           | Some v => v
           | None => Value_Err "Data truncated"
           end
    | None => Value_Err "Invalid argument"
    end
  | Some _ => Value_Err "Invalid argument"
  | None => err_json
  end.

(** ** Comparison

    [a = b] for two collections ([ObExprEqual] on collections, [ObArrayUtil::compare]): the elements of both
    are converted to the element type of the two ([join_elem_type]), then compared one by one; two NULL
    elements are equal; the strings are compared byte by byte ([array('a') = array('A')] is 0, so is
    [array('a') = array('a ')]); [NULL] when one side is NULL. [<], [<=], [>], [>=] and [<=>] on a
    collection are errors ("Invalid data type for the operation"), so is [IN] with more than one element
    ([a IN (b)] is [a = b]). Two arrays of arrays are compared at the type of their joined scalars
    ([[[1]] = [[1.0]]] is 1, [[[1]] = [1]] is an error); a string is converted to the type of the array. *)
Fixpoint coll_same (a b : list value) : bool :=
  match a, b with
  | nil, nil => true
  | x :: a', y :: b' =>
    (match value_compare x y with Eq => true | _ => false end) && coll_same a' b'
  | _, _ => false
  end.

Definition is_coll (v : value) : bool := match v with Value_A _ => true | _ => false end.

(** two lists of elements of the element types [ea] and [eb], converted to the element type of the two *)
Definition elems_eq (ea : string) (la : list value) (eb : string) (lb : list value) : option bool :=
  if String.eqb ea eb then Some (coll_same la lb)
  else match join_elem 8 ea eb with
       | Some e => match conv_all e la, conv_all e lb with
                   | Some xa, Some xb => Some (coll_same xa xb)
                   | _, _ => None
                   end
       | None => None
       end.

(** two maps: their keys, then their values ([map(1,2) = map('1',2)] is 1; the keys being sorted, the order in
    which they were written does not matter); a map and an array are an error *)
Definition coll_eq (a b : value) : option bool :=
  match a, b with
  | Value_A (Some (ta, la)), Value_A (Some (tb, lb)) =>
    if String.eqb ta tb then Some (coll_same la lb)
    else if (is_map_type ta || is_map_type tb)%bool then
      match map_parts a, map_parts b, map_types ta, map_types tb with
      | Some (ka, va), Some (kb, vb), Some (kta, vta), Some (ktb, vtb) =>
        match elems_eq kta ka ktb kb, elems_eq vta va vtb vb with
        | Some x, Some y => Some (x && y)
        | _, _ => None
        end
      | _, _, _, _ => None
      end
    else match coll_elem_type ta, coll_elem_type tb with
         | Some ea, Some eb => elems_eq ea la eb lb
         | _, _ => None
         end
  (* a string is converted to the type of the collection ([ob_coll_of_text]): ['[1,2]' = array(1,2)] is 1 *)
  | Value_string (Some s), Value_A (Some (t, l)) | Value_A (Some (t, l)), Value_string (Some s) =>
    if is_array_type t then
      match ob_coll_of_text t s with
      | Value_A (Some (_, l')) => Some (coll_same l' l)
      | _ => None
      end
    else None
  | _, _ => None
  end.

(** the comparisons which fail on a collection *)
Definition coll_cmp_error (p : string) (l : list value) : bool :=
  existsb is_coll l &&
  (existsb (String.eqb p) ["<"; "<="; ">"; ">="; "<=>"]
   || (existsb (String.eqb p) ["in"; "not in"] && Nat.ltb 2 (List.length l))
   || (existsb (String.eqb p) ["="; "<>"; "!="; "in"; "not in"]
       && match l with
          | a :: b :: nil => if (is_null a || is_null b)%bool then false
                             else match coll_eq a b with Some _ => false | None => true end
          | _ => true
          end)).

(** [=], [<>] and [!=] when one side is a collection *)
Definition coll_eq3 (neg : bool) (a b : value) : bool3 :=
  if (is_null a || is_null b)%bool then unknown3
  else match coll_eq a b with
       | Some r => bool3_of_bool (if neg then negb r else r)
       | None => unknown3
       end.
