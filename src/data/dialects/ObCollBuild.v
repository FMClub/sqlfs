(** * Constructors, conversions and access of arrays (OceanBase CE 4.4.2.1, MySQL mode)

    One of the groups of the functions on the collections of OceanBase ([ObCollections.v],
    [docs/COLLECTIONS.md]). [OceanBase.v] puts this table before its own functions; [base] is the table of
    the dialect, for the functions which this one completes. *)
Require Import List String.
Require Import Values ValueKit ObCollections.
Import ListNotations.
Import NullValues.
Open Scope string_scope.

Definition ob_coll_build_funs (base : string -> option (list value -> value)) : list (string * (list value -> value)) :=
  ("array", ob_array) :: nil.
