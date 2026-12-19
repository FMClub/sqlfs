(** * Array functions with a lambda argument (OceanBase CE 4.4.2.1, MySQL mode)

    One of the groups of the functions on the collections of OceanBase ([ObCollections.v],
    [docs/COLLECTIONS.md]). [OceanBase.v] puts this table before its own functions; [base] is the table of
    the dialect, for the functions which this one completes.

    [array_map ((x1, ..., xn) -> e, a1, ..., an)], [array_filter], [array_sortby] and [array_first]
    ([ob_expr_array_map.cpp], [ob_expr_array_filter.cpp], [ob_expr_array_sortby.cpp], [ob_expr_array_first.cpp]
    of the tag [v4.4.2_CE_BP1]) are expressions [E_Lambda] of [SqlFull.v]: the evaluation reads the tuples to
    which the lambda is applied from the table function [lambda_rows] of the dialect ([ob_lambda_rows]: the i-th
    elements of the arrays), evaluates the body once for each of them, then calls the function with [n], the
    values of the arrays, and the values of the body ([lambda_parts]).

    What the model does not follow: the server types the lambda statically, the model reads the types of its
    values. A lambda whose body is the literal [NULL] has the type NULL ([array_filter] and [array_first] are
    NULL, whatever the arrays); a lambda of a type which the function refuses (a string or a decimal for
    [array_filter], an array for [array_sortby]) is an error on the server even when the arrays are empty or
    NULL, and in the model only when one of its values has that type. [array_sortby] sorts with [ob_sort]
    ([std::sort]), which keeps the order of the equal keys of the short arrays (insertion sort, up to 16
    elements) and may change it beyond; the model keeps it ([sortby_insert] is stable). *)
Require Import List String ZArith QArith Qcanon.
Require Import OrderedSet Values ValueKit ObCollections.
Import ListNotations.
Import NullValues.
Open Scope string_scope.

(** ** The arguments *)

(** the arguments of a function with a lambda ([E_Lambda]): the number [n] of the arrays, the arrays, the values of
    the lambda *)
Definition lambda_parts (l : list value) : option (list value * list value) :=
  match l with
  | Value_Z (Some n) :: rest => Some (firstn (Z.to_nat n) rest, skipn (Z.to_nat n) rest)
  | _ => None
  end.

(** the arrays of a call ([ObExprArrayMapCommon::eval_src_arrays] and the [calc_result_typeN] of the four
    functions): an argument which is neither an array nor a vector is an error ("Invalid data type for the
    operation"), even when another one is NULL; then the arrays are read in order: a NULL one makes the result
    NULL, one whose number of elements is not that of the first one is an error *)
Inductive src_arrays : Type :=
  | Src_Error : value -> src_arrays
  | Src_Null : src_arrays
  | Src_Ok : list (string * list value) -> src_arrays.

Definition coll_arg_ok (v : value) : bool :=
  match v with
  | Value_A (Some (t, _)) => is_array_type t || is_vector_type t
  | _ => is_null v
  end.

Fixpoint read_arrays (n : option nat) (l : list value) : src_arrays :=
  match l with
  | nil => Src_Ok nil
  | Value_A (Some (t, es)) :: r =>
    if match n with Some k => Nat.eqb k (List.length es) | None => true end
    then match read_arrays (Some (List.length es)) r with
         | Src_Ok ars => Src_Ok ((t, es) :: ars)
         | o => o
         end
    else Src_Error err_invalid_type
  | _ :: _ => Src_Null
  end.

Definition src_arrays_of (l : list value) : src_arrays :=
  if forallb coll_arg_ok l then read_arrays None l else Src_Error err_invalid_type.

(** the table function [lambda_rows] of [SqlFull.v]: the tuples of the i-th elements of the arrays (none when an
    argument is not an array, is NULL, or when the numbers of elements differ: the function is then NULL or an
    error without its lambda) *)
Definition ob_lambda_rows (l : list value) : list (list value) :=
  match src_arrays_of l with
  | Src_Ok ((t, es) :: ars) =>
    let cols := es :: map snd ars in
    map (fun i => map (fun c => nth i c (Value_Z None)) cols) (seq 0 (List.length es))
  | _ => nil
  end.

(** ** The values of the lambda *)

(** the first value of the lambda which failed: the server evaluates the lambda on every element (except
    [array_first], which stops at the first element it returns) *)
Definition first_err (l : list value) : option value := find is_err l.

(** a value of an integer type ([ob_is_int_uint_tc], the type which [array_filter] and [array_first] require of
    their lambda: the comparisons and the logical operators are integers) *)
Definition lambda_int (v : value) : bool :=
  match v with
  | Value_Z _ | Value_I _ | Value_bool _ => true
  | _ => is_null v
  end.

(** an integer which is not 0 ([get_int () != 0], [get_bool ()]) *)
Definition lambda_true (v : value) : bool :=
  match v with
  | Value_Z (Some z) | Value_I (Some (z, _)) => negb (Z.eqb z 0)
  | Value_bool (Some b) => b
  | _ => false
  end.

(** a decimal value of the lambda is converted to [BIGINT] when its scale is 0, to [DOUBLE] otherwise (the
    [calc_type] of [array_map] and [array_sortby]: "decimalint isn't supported in array") *)
Definition dec_elem (v : value) : value :=
  match v with
  | Value_D (Some (q, _, O)) => Value_Z (Some (Qc_floor q))
  | Value_D (Some (q, _, _)) => to_float false q
  | _ => v
  end.

(** ** [array_map ((x1, ..., xn) -> e, a1, ..., an)]

    The array of the values of the lambda, of the element type of the lambda ([ob_array]: a value which is not an
    element type, a date for instance, is "array element type not supported"; a lambda whose values are all NULL
    gives [TINYINT UNSIGNED], the default type); NULL when an array is NULL. *)
Definition ob_array_map (l : list value) : value :=
  match lambda_parts l with
  | None => err_invalid_type
  | Some (args, rs) =>
    match src_arrays_of args with
    | Src_Error e => e
    | Src_Null => Value_A None
    | Src_Ok _ =>
      match first_err rs with
      | Some e => e
      | None => ob_array (map dec_elem rs)
      end
    end
  end.

(** ** [array_filter ((x1, ..., xn) -> e, a1, ..., an)]

    The elements of [a1] for which the lambda is an integer other than 0 (NULL and 0 drop the element), in the
    type of [a1]; a lambda which is not an integer is an error. *)
Definition ob_array_filter (l : list value) : value :=
  match lambda_parts l with
  | None => err_invalid_type
  | Some (args, rs) =>
    match src_arrays_of args with
    | Src_Error e => e
    | Src_Null => Value_A None
    | Src_Ok nil => err_invalid_type
    | Src_Ok ((t, es) :: _) =>
      match first_err rs with
      | Some e => e
      | None =>
        if forallb lambda_int rs
        then Value_A (Some (t, map fst (filter (fun p => lambda_true (snd p)) (combine es rs))))
        else err_invalid_type
      end
    end
  end.

(** ** [array_sortby ((x1, ..., xn) -> e, a1, ..., an)]

    The elements of [a1] sorted by the values of the lambda, in ascending order, the NULLs last
    ([ObExprArraySortby::index_sort], [sort_cmp]: numbers by their values, strings byte by byte), in the type of
    [a1]; a value of the lambda which is a collection, or whose type is not an element type (a date), is an
    error. *)
Definition sort_key_ok (v : value) : bool :=
  is_null v ||
  match v with
  | Value_A _ => false
  | _ => match elem_type_of v with Some _ => true | None => false end
  end.

(** [k1] sorts before [k2]: a NULL is after everything *)
Definition key_lt (k1 k2 : value) : bool :=
  if is_null k1 then false
  else if is_null k2 then true
  else match rat_of_value k1, rat_of_value k2 with
       | Some q1, Some q2 => match Qcompare q1 q2 with Lt => true | _ => false end
       | _, _ => match Oset.compare OVal k1 k2 with Lt => true | _ => false end
       end.

(** inserts an element after those whose keys are not larger: the sort is stable *)
Fixpoint sortby_insert (k x : value) (l : list (value * value)) : list (value * value) :=
  match l with
  | nil => (k, x) :: nil
  | (k', x') :: r => if key_lt k k' then (k, x) :: l else (k', x') :: sortby_insert k x r
  end.

Definition sortby (ks xs : list value) : list value :=
  map snd (fold_left (fun acc p => sortby_insert (fst p) (snd p) acc) (combine ks xs) nil).

Definition ob_array_sortby (l : list value) : value :=
  match lambda_parts l with
  | None => err_invalid_type
  | Some (args, rs) =>
    match src_arrays_of args with
    | Src_Error e => e
    | Src_Null => Value_A None
    | Src_Ok nil => err_invalid_type
    | Src_Ok ((t, es) :: _) =>
      match first_err rs with
      | Some e => e
      | None =>
        let ks := map dec_elem rs in
        if forallb sort_key_ok ks then Value_A (Some (t, sortby ks es)) else err_invalid_type
      end
    end
  end.

(** ** [array_first ((x1, ..., xn) -> e, a1, ..., an)]

    The first element of [a1] for which the lambda is an integer other than 0, NULL when there is none; the
    server stops there. A NULL value of the lambda before it is an error ("Invalid data type for the
    operation"), so is a lambda which is not an integer. *)
Fixpoint first_match (es rs : list value) : value :=
  match es, rs with
  | e :: es', r :: rs' =>
    if is_err r then r
    else if is_null r then err_invalid_type
    else if lambda_true r then e
    else first_match es' rs'
  | _, _ => Value_Z None
  end.

Definition ob_array_first (l : list value) : value :=
  match lambda_parts l with
  | None => err_invalid_type
  | Some (args, rs) =>
    match src_arrays_of args with
    | Src_Error e => e
    | Src_Null => Value_Z None
    | Src_Ok nil => err_invalid_type
    | Src_Ok ((t, es) :: _) =>
      if existsb (fun r => negb (lambda_int r || is_err r)) rs then err_invalid_type
      else first_match es rs
    end
  end.

Definition ob_coll_lambda_funs (base : string -> option (list value -> value)) : list (string * (list value -> value)) :=
  ("array_map", ob_array_map) :: ("array_filter", ob_array_filter) :: ("array_sortby", ob_array_sortby)
  :: ("array_first", ob_array_first) :: nil.
