(** Tests of the PolarDB-X dialect ([PolarDBX.v]). Each expected value is the one recorded on the server
    ([tools/spec/dialect_probes/polardbx-5.4.19/], [polardbx/polardb-x], CN 5.4.19, DN 8.0.32, 2026-12-18). *)

Require Import List String ZArith NArith.

Require Import Bool3 FlatData ListFacts OrderedSet
        FiniteSet FiniteBag FiniteCollection Tree Formula SqlFull.

Require Import Values TuplesImpl GenericInstance SqlSyntax SqlFullSyntax
        Dialects MySQL MariaDB PolarDBX Versions SystemFuns SpecRunner.

Import Tuple.
Import ListNotations.
Open Scope string_scope.

Ltac check := vm_compute; reflexivity.

Notation c0 := (Attr_Z "c0").

Definition acceptance (q : squery) :=
  map (fun d => accepted_by (dialect_of d) (vs_supports d) (to_dialect d q)) [MySQL; PolarDBX].

Definition nums := values_ [c0] [[int 1]; [int 2]].

(** [MINUS] is [EXCEPT]; [INTERSECT] and [EXCEPT] without [ALL] are accepted, with [ALL] refused *)
Example pdx_set_ops :
  (acceptance (set_op_ Inter Set_Distinct nums nums), acceptance (set_op_ Diff Set_Distinct nums nums),
   acceptance (set_op_ Inter Set_All nums nums), acceptance (set_op_ Diff Set_All nums nums))
  = ([true; true], [true; true], [true; false], [true; false]).
Proof. check. Qed.

Example pdx_joins :
  (acceptance (select_star_where [join J_Full (from_table "p") (from_table "q") c_true] c_true),
   acceptance (select_star_where [join_lateral J_Inner (from_table "p") (from_table "q") c_true] c_true),
   acceptance (select_star_where [join J_Right (from_table "p") (from_table "q") c_true] c_true))
  = ([false; false], [true; false], [true; true]).
Proof. check. Qed.

(** [GROUPING SETS] and [CUBE], which MySQL does not have *)
Example pdx_grouping_sets :
  (acceptance (select_grouped [as_ (agg "count" (col c0)) c0] [from_table "t"] (g_sets [[col c0]; []])),
   acceptance (select_grouped [as_ (agg "count" (col c0)) c0] [from_table "t"] (g_cube [col c0])),
   acceptance (select_grouped [as_ (agg "count" (col c0)) c0] [from_table "t"] (g_rollup [col c0])))
  = ([false; true], [false; true], [true; true]).
Proof. check. Qed.

(** [FILTER] and [NULLS LAST] are parsed and ignored by PolarDB-X: not in the model *)
Example pdx_filter_nulls :
  (acceptance (select_grouped [as_ (agg_filter "count" (col c0) (pred ">" [col c0; int 1])) c0] [from_table "t"] (g_by [])),
   acceptance (order_by nums [o_by_nulls (col c0) Asc Nulls_Last]))
  = ([false; false], [false; false]).
Proof. check. Qed.

Example pdx_with_ties :
  acceptance (fetch_first nums [o_by (col c0) Asc] None true false 1%N) = [false; false].
Proof. check. Qed.

(** no [ONLY_FULL_GROUP_BY] in the default [sql_mode]: a bare column is accepted *)
Example pdx_bare_column :
  acceptance (select_grouped [as_ (col c0) c0; as_ (agg "count" (col c0)) (Attr_Z "c1")] [from_table "t"] (g_by []))
  = [false; true].
Proof. check. Qed.

Definition run (d : vsem) (q : squery) :=
  eval_query_list ORN (dialect_of d) (_basesort _ init_db) (_instance _ init_db) (to_dialect d q).

Definition where_ (c : scond) := select_where [as_ (col c0) c0] [from_as nums [(c0, c0)]] c.

(** [utf8mb4_general_ci]: PAD SPACE ('a' = 'a ' is 1), case insensitive, accents folded ('a' with a
    diaeresis, U+00E4, is 'a'); MySQL 8's [utf8mb4_0900_ai_ci] is NO PAD *)
Example pdx_collation :
  map (fun d => (List.length (run d (where_ (pred "=" [str "a"; str "a "]))),
                 List.length (run d (where_ (pred "=" [str "a"; str "A"]))),
                 List.length (run d (where_ (pred "=" [str (String (Ascii.ascii_of_nat 195) (String (Ascii.ascii_of_nat 164) EmptyString)); str "a"])))))
      [MySQL; PolarDBX]
  = [(0, 2, 2); (2, 2, 2)]%nat.
Proof. check. Qed.

(** the functions which the compute node refuses (error 4526), though the data node has them *)
Example pdx_missing_functions :
  map (fun n => (orb (is_some (vs_symb MySQL n)) (is_some (vs_agg MySQL n)),
                 orb (is_some (vs_symb PolarDBX n)) (is_some (vs_agg PolarDBX n))))
      ["regexp_like"; "regexp_replace"; "any_value"; "inet_aton"; "json_overlaps"; "concat"; "json_arrayagg"]
  = [(true, false); (true, false); (true, false); (true, false); (true, false); (true, true); (true, true)].
Proof. check. Qed.

Example pdx_version :
  default_versions (vs_name PolarDBX) = "5.6.29-PXC-5.4.19-SNAPSHOT".
Proof. check. Qed.

Example pdx_version_record :
  accepted_by (dialect_of PolarDBX5_4_19) (vs_supports PolarDBX5_4_19)
    (to_dialect PolarDBX5_4_19 (select_grouped [as_ (agg "count" (col c0)) c0] [from_table "t"] (g_sets [[col c0]; []])))
  = true.
Proof. check. Qed.
