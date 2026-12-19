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
Require Import Bool3 Values ValueKit.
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
  | Value_Z _ | Value_bool _ => Some "BIGINT"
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

(** the element type of two scalar element types: the string wins, then the double, the float, the unsigned
    integer ([ObExprResultTypeUtil::get_deduce_element_type]) *)
Definition join_scalar (a b : string) : string := if Nat.leb (elem_rank a) (elem_rank b) then b else a.

(** the element type of the arguments of [ARRAY]: the NULLs do not count; [TINYINT UNSIGNED] when every
    argument is NULL (the default of [deduce_array_element_type]); [None] when the arguments mix collections
    and scalars, or have a type which is not an element type *)
Definition join_elem_type (l : list value) : option string :=
  let ts := map elem_type_of (filter (fun v => negb (is_null v)) l) in
  match ts with
  | nil => Some "TINYINT UNSIGNED"
  | Some t :: r =>
    fold_left (fun acc o => match acc, o with
                            | Some a, Some b =>
                              if is_array_type a || is_vector_type a || is_array_type b || is_vector_type b
                              then if String.eqb a b then Some a else None
                              else Some (join_scalar a b)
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

(** the conversion of a value to an element type; [None] when it has no value of the type *)
Definition conv_elem (t : string) (v : value) : option value :=
  if is_null v then Some (elem_null t)
  else if String.prefix "VARCHAR" t then
    match v with
    | Value_A _ => None
    | _ => match text_of v with Some s => Some (Value_string (Some s)) | None => None end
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
    | Value_A (Some (u, _)) => if String.eqb t u then Some v else None
    | _ => None
    end
  else if String.eqb t "BIGINT UNSIGNED" then
    match v with
    | Value_Z (Some z) | Value_I (Some (z, _)) => Some (Value_I (Some (z, 1%nat)))
    | _ => None
    end
  else
    match v with
    | Value_Z (Some z) | Value_I (Some (z, _)) => Some (Value_Z (Some z))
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

(** ** Comparison

    [a = b] for two collections ([ObExprEqual] on collections, [ObArrayUtil::compare]): the elements of both
    are converted to the element type of the two ([join_elem_type]), then compared one by one; two NULL
    elements are equal; the strings are compared byte by byte ([array('a') = array('A')] is 0, so is
    [array('a') = array('a ')]); [NULL] when one side is NULL. [<], [<=], [>], [>=] and [<=>] on a
    collection are errors ("Invalid data type for the operation"), so is [IN] with more than one element
    ([a IN (b)] is [a = b]). *)
Fixpoint coll_same (a b : list value) : bool :=
  match a, b with
  | nil, nil => true
  | x :: a', y :: b' =>
    (match value_compare x y with Eq => true | _ => false end) && coll_same a' b'
  | _, _ => false
  end.

Definition is_coll (v : value) : bool := match v with Value_A _ => true | _ => false end.

(** two lists of elements of the element types [ea] and [eb] *)
Definition elems_eq (ea : string) (la : list value) (eb : string) (lb : list value) : option bool :=
  if String.eqb ea eb then Some (coll_same la lb)
  else if (is_array_type ea || is_array_type eb || is_vector_type ea || is_vector_type eb)%bool then None
  else let e := join_scalar ea eb in
       match conv_all e la, conv_all e lb with
       | Some xa, Some xb => Some (coll_same xa xb)
       | _, _ => None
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
