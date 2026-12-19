(** * Maps, and the statements which fail on collections (OceanBase CE 4.4.2.1, MySQL mode)

    One of the groups of the functions on the collections of OceanBase ([ObCollections.v],
    [docs/COLLECTIONS.md]). [OceanBase.v] puts this table before its own functions; [base] is the table of
    the dialect, for the functions which this one completes.

    - [MAP (k1, v1, ..., kn, vn)] ([ob_map], [ObExprMap::calc_result_typeN], [deduce_element_type],
      [eval_map] and [construct_key_array] of [ob_expr_map.cpp]): the type of the keys is that of the keys
      ([join_elem_type]: [TINYINT UNSIGNED] when they are all NULL), that of the values that of the values; the
      keys are kept in ascending order (a [std::map] of the key type: numbers by value, strings byte by byte), a
      NULL key first, and a key which appears again keeps its last value ([map(1,'a',1,'b')] is [{1:"b"}]); the
      errors, in the order of the arguments: an odd number of arguments ("Incorrect parameter count"), a key
      which is a collection ("collection type as map key not supported"), a key or a value whose type is not an
      element type ("array element type not supported"), values which mix collections and scalars ("Invalid
      data type for the operation"); array values are joined level by level ([join_elem]: [map(1, [1], 2,
      ['x'])] is [{1:["1"],2:["x"]}]; arrays of different depths are "array type mismatch found between
      definition and data"); a map as a value is "Not supported feature or function";
    - [MAP_KEYS (m)] and [MAP_VALUES (m)] ([ob_expr_map_keys.cpp]): the array of the keys, of the values; NULL
      on NULL; an array is "Invalid data type for the operation", a scalar "Invalid argument";
    - the aggregates which fail on a collection ([ob_coll_agg_error]): [MAX] and [MIN] ("Invalid argument"),
      [SUM], [AVG] and the variances ("Not supported feature or function"), [GROUP_CONCAT] and the bit
      aggregates ("Invalid data type for the operation"), [JSON_ARRAYAGG] and [JSON_OBJECTAGG] ("Invalid
      argument"); [COUNT] counts them;
    - the sort keys ([ob_sort_key_error], the predicate ["sort key"] of [SqlFull.key_raises]): a collection as a
      key of [ORDER BY], [GROUP BY], [PARTITION BY] or the [ORDER BY] of a window is "Invalid data type for the
      operation" ([DISTINCT] and the set operations, which hash, accept it).
    The equality of two maps is [coll_eq] of [ObCollections.v]: the keys, then the values, each converted to
    the type of the two sides. *)
Require Import List String Ascii Bool ZArith.
Require Import Values ValueKit ObCollections.
Import ListNotations.
Import NullValues.
Open Scope string_scope.
Open Scope bool_scope.

Definition err_map_key_coll : value := Value_Err "collection type as map key not supported".
Definition err_not_supported : value := Value_Err "Not supported feature or function".
Definition err_invalid_arg : value := Value_Err "Invalid argument".
Definition err_param_count : value := Value_Err "Incorrect parameter count".
Definition err_array_mismatch : value := Value_Err "array type mismatch found between definition and data".

(** the keys and the values of the arguments of [MAP]; [None] for an odd number of arguments *)
Fixpoint map_pairs (l : list value) : option (list (value * value)) :=
  match l with
  | nil => Some nil
  | k :: v :: r => option_map (cons (k, v)) (map_pairs r)
  | _ :: nil => None
  end.

(** the first error of the arguments, in their order ([deduce_element_type]); [coll] tells whether the values
    seen so far are collections *)
Fixpoint map_arg_error (coll : option bool) (l : list (value * value)) : option value :=
  match l with
  | nil => None
  | (k, v) :: r =>
    if negb (is_null k) && is_coll k then Some err_map_key_coll
    else if negb (is_null k) && match elem_type_of k with None => true | Some _ => false end then Some err_elem_type
    else if is_null v then map_arg_error coll r
    else if is_coll v then
      match coll with
      | Some false => Some err_invalid_type
      | _ => map_arg_error (Some true) r
      end
    else match coll with
         | Some true => Some err_invalid_type
         | _ => match elem_type_of v with
                | None => Some err_elem_type
                | Some _ => map_arg_error (Some false) r
                end
         end
  end.

(** the insertion of a key and its value into the sorted keys: an equal key is replaced *)
Fixpoint kv_insert (k v : value) (l : list (value * value)) : list (value * value) :=
  match l with
  | nil => [(k, v)]
  | (k', v') :: r =>
    match value_compare k k' with
    | Lt => (k, v) :: l
    | Eq => (k, v) :: r
    | Gt => (k', v') :: kv_insert k v r
    end
  end.

Fixpoint conv_pairs (kt vt : string) (l : list (value * value)) : option (list (value * value)) :=
  match l with
  | nil => Some nil
  | (k, v) :: r =>
    match conv_elem kt k, conv_elem vt v, conv_pairs kt vt r with
    | Some k', Some v', Some r' => Some ((k', v') :: r')
    | _, _, _ => None
    end
  end.

(** [MAP (k1, v1, ..., kn, vn)] *)
Definition ob_map (l : list value) : value :=
  match map_pairs l with
  | None => err_param_count
  | Some ps =>
    match map_arg_error None ps with
    | Some e => e
    | None =>
      match join_elem_type (map fst ps), join_elem_type (map snd ps) with
      | Some kt, Some vt =>
        if is_map_type vt then err_not_supported
        else match conv_pairs kt vt ps with
             | Some cs =>
               let sorted := fold_left (fun acc kv => kv_insert (fst kv) (snd kv) acc) cs nil in
               VMap kt vt (map fst sorted) (map snd sorted)
             | None => err_invalid_type
             end
      | _, _ => if existsb (fun v => is_coll v && negb (is_null v)) (map snd ps) then err_array_mismatch
                else err_invalid_type
      end
    end
  end.

(** [MAP_KEYS (m)] ([keys] is [true]) and [MAP_VALUES (m)] *)
Definition ob_map_part (keys : bool) (l : list value) : value :=
  match l with
  | m :: nil =>
    match m with
    | Value_A (Some (t, Value_A (Some (kt, ks)) :: Value_A (Some (vt, vs)) :: nil)) =>
      if is_map_type t then (if keys then Value_A (Some (kt, ks)) else Value_A (Some (vt, vs)))
      else err_invalid_type
    | Value_A (Some _) => err_invalid_type
    | _ => if is_null m then Value_A None else err_invalid_arg
    end
  | _ => err_param_count
  end.

Definition ob_coll_map_funs (base : string -> option (list value -> value)) : list (string * (list value -> value)) :=
  [("map", ob_map); ("map_keys", ob_map_part true); ("map_values", ob_map_part false)].

(** ** The statements which fail on collections *)

(** the error of an aggregate of a collection ([None]: the aggregate accepts it) *)
Definition ob_coll_agg_error (name : string) : option value :=
  if existsb (String.eqb name) ["max"; "min"; "json_arrayagg"; "json_objectagg"] then Some err_invalid_arg
  else if existsb (String.eqb name) ["sum"; "avg"; "var_pop"; "variance"; "var_samp"; "std"; "stddev";
                                      "stddev_pop"; "stddev_samp"] then Some err_not_supported
  else if existsb (String.eqb name) ["group_concat"; "group_concat_sep"; "bit_and"; "bit_or"; "bit_xor"]
  then Some err_invalid_type
  else None.

(** the aggregates of [base], with the errors on a collection *)
Definition ob_coll_agg (base : string -> option (list value -> value)) (name : string)
  : option (list value -> value) :=
  match base name, ob_coll_agg_error name with
  | Some f, Some e => Some (fun l => if existsb is_coll (filter (fun v => negb (is_null v)) l) then e else f l)
  | o, _ => o
  end.

(** a collection as a key of [ORDER BY], [GROUP BY] or a window (the predicate ["sort key"] of [SqlFull]) *)
Definition ob_sort_key_error (p : string) (l : list value) : bool :=
  String.eqb p "sort key" && existsb (fun v => is_coll v && negb (is_null v)) l.

(** ** The column of a set operation, and the identity of two collections

    A column of [UNION] whose values are collections has the type of them all ([ObExprResultTypeUtil] on
    collections: the element types joined as by [ARRAY], the keys and the values of maps each): [array(1) UNION
    array('x')] is [["1"]], [["x"]] ([ob_coll_unify], [vs_unify]); the elements are converted where they are
    (the keys of a map are not sorted again). Two collections are the same row of [DISTINCT], [GROUP BY] or a
    set operation when their elements are the same numbers or the same strings, byte by byte ([ob_coll_canon]:
    [array(1) UNION array(1.0)] is one row). *)
Definition map_type_text (k v : string) : string := "MAP(" ++ k ++ String "044"%char (v ++ ")").

Definition coll_join_type (a b : string) : option string :=
  if String.eqb a b then Some a
  else if is_array_type a && is_array_type b then
    match coll_elem_type a, coll_elem_type b with
    | Some ea, Some eb =>
      if is_array_type ea || is_array_type eb || is_map_type ea || is_map_type eb then None
      else Some ("ARRAY(" ++ join_scalar ea eb ++ ")")
    | _, _ => None
    end
  else if is_map_type a && is_map_type b then
    match map_types a, map_types b with
    | Some (ka, va), Some (kb, vb) =>
      if is_array_type va || is_array_type vb || is_map_type va || is_map_type vb then None
      else Some (map_type_text (join_scalar ka kb) (join_scalar va vb))
    | _, _ => None
    end
  else None.

(** a collection converted to the type [u] (unchanged when it has no value of that type) *)
Definition coll_cast (u : string) (v : value) : value :=
  match v with
  | Value_A (Some (t, l)) =>
    if String.eqb t u then v
    else if is_array_type u then
      match coll_elem_type u with
      | Some e => match conv_all e l with Some l' => VArray e l' | None => v end
      | None => v
      end
    else match map_types u, map_parts v with
         | Some (kt, vt), Some (ks, vs) =>
           match conv_all kt ks, conv_all vt vs with
           | Some ks', Some vs' => VMap kt vt ks' vs'
           | _, _ => v
           end
         | _, _ => v
         end
  | _ => v
  end.

Definition coll_type_of (v : value) : option string :=
  match v with Value_A (Some (t, _)) => Some t | _ => None end.

Definition ob_coll_unify (l : list value) : list value :=
  match flat_map (fun v => match coll_type_of v with Some t => [t] | None => nil end) l with
  | nil => l
  | t :: r =>
    match fold_left (fun acc u => match acc with Some a => coll_join_type a u | None => None end) r (Some t) with
    | Some u => map (coll_cast u) l
    | None => l
    end
  end.

Definition coll_shape (t : string) : string :=
  if is_array_type t then "ARRAY" else if is_map_type t then "MAP" else t.

(** the key of a collection for the identity of rows: the numbers by their values, the strings as they are *)
Fixpoint ob_coll_canon (v : value) : value :=
  match v with
  | Value_A (Some (t, l)) => Value_A (Some (coll_shape t, map ob_coll_canon l))
  | Value_bool (Some b) => Value_Z (Some (if b then 1 else 0)%Z)
  | Value_string _ => v
  | _ => canon_numeric v
  end.
