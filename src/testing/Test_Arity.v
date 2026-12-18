(** * Arity checking and unknown functions (TODO 2.10)

    The functions of the C library ([sqrt], [exp], [ln], [sin], ...) are correctly rounded; the
    [numeric] versions of PostgreSQL have the scale of [numeric.c]. The expected texts are the ones of
    the engines. *)
Require Import List String ZArith NArith.

Require Import Bool3 FlatData ListFacts OrderedSet
        FiniteSet FiniteBag FiniteCollection Tree Formula SqlFull.

Require Import Values TuplesImpl GenericInstance SqlSyntax SqlFullSyntax
        Dialects ValueKit PostgreSQL MySQL SQLite OceanBase SpecRunner.

Import Tuple.
Import ListNotations.
Open Scope string_scope.

Ltac check := vm_compute; reflexivity.

Notation c0 := (Attr_Z "c0").

Definition run (d : vsem) (q : squery) :=
  eval_query_list ORN (dialect_of d) (_basesort _ init_db) (_instance _ init_db) (to_dialect d q).

Definition text (d : vsem) (e : sexpr) : string :=
  match run d (select_where [as_ (fn "cast_string" [e]) c0] [] c_true) with
  | t :: nil => show_value (dot (TD d) t (out_attr 0))
  | _ => "?"
  end.

Definition fails (d : vsem) (e : sexpr) : bool :=
  match eval_query_result ORN (dialect_of d) (_basesort _ init_db) (_instance _ init_db) 
                          (to_dialect d (select_where [as_ e c0] [] c_true)) with
  | QR_Error _ => true
  | _ => false
  end.

Definition dbl (n : Z) := cst (VFl false n 0).
Require Import MariaDB.

Definition accepts (d : vsem) (e : sexpr) : bool :=
  accepted_by (dialect_of d) (vs_supports d) (to_dialect d (select_where [as_ e c0] [] c_true)).

(** [LPAD] takes three arguments in MySQL, two or three in MariaDB and PostgreSQL *)
Example lpad_my : accepts MySQL (fn "lpad" [str "a"; int 3]) = false.
Proof. check. Qed.
Example lpad_maria : accepts MariaDB (fn "lpad" [str "a"; int 3]) = true.
Proof. check. Qed.
Example lpad_pg : accepts PostgreSQL (fn "lpad" [str "a"; int 3]) = true.
Proof. check. Qed.
Example lpad_my_eval : fails MySQL (fn "lpad" [str "a"; int 3]) = true.
Proof. check. Qed.
(** an unknown function is rejected, and its evaluation is an error (not NULL) *)
Example unknown_acc : accepts PostgreSQL (fn "no_such_function" [int 1]) = false.
Proof. check. Qed.
Example unknown_eval : fails PostgreSQL (fn "no_such_function" [int 1]) = true.
Proof. check. Qed.
(** [COALESCE] needs two arguments in SQLite, one in PostgreSQL *)
Example coalesce_lite : accepts SQLite (fn "coalesce" [int 1]) = false.
Proof. check. Qed.
Example coalesce_pg : accepts PostgreSQL (fn "coalesce" [int 1]) = true.
Proof. check. Qed.
(** [GREATEST] needs two arguments in MySQL *)
Example greatest_my : accepts MySQL (fn "greatest" [int 1]) = false.
Proof. check. Qed.
Example round_ok : accepts MySQL (fn "round" [int 1; int 2]) = true.
Proof. check. Qed.
Example round_too_many : accepts MySQL (fn "round" [int 1; int 2; int 3]) = false.
Proof. check. Qed.

(** Static errors which the dialects share or differ on (the cases of the suites which expect an error; TODO 8.25):
    an aggregate in [GROUP BY] is rejected by every dialect; a [SELECT DISTINCT] ordered by an expression which
    is not selected is rejected by PostgreSQL, by Oracle mode and by [ONLY_FULL_GROUP_BY] (MySQL, TiDB), and
    accepted by SQLite, MariaDB and OceanBase's MySQL mode *)
Require Import TiDB.

Definition accepts_q (d : vsem) (q : squery) : bool :=
  accepted_by (dialect_of d) (vs_supports d) (to_dialect d q).
Notation v1 := (Attr_Z "v1").
Notation v2 := (Attr_Z "v2").
Definition tt := from_as (values_ [c0; Attr_Z "c1"] [[int 1; int 2]]) [(c0, v1); (Attr_Z "c1", v2)].
Definition group_by_agg := select_full Set_All (s_list [as_ (int 1) c0]) [tt] c_true (g_by [agg "sum" (col v1)]) c_true.
Definition distinct_order (key : sexpr) :=
  order_by (select_full Set_Distinct (s_list [as_ (col v1) c0]) [tt] c_true g_fine c_true) [o_by key Asc].

Example group_agg_rejected :
  map (fun d => accepts_q d group_by_agg) [PostgreSQL; MySQL; SQLite; MariaDB; OceanBaseMySQL; OceanBaseOracle; TiDB] =
  [false; false; false; false; false; false; false].
Proof. check. Qed.
Example distinct_order_not_selected :
  map (fun d => accepts_q d (distinct_order (col v2))) [PostgreSQL; MySQL; TiDB; OceanBaseOracle; SQLite; MariaDB; OceanBaseMySQL] =
  [false; false; false; false; true; true; true].
Proof. check. Qed.
(** the selected expression itself, or its output name, is accepted *)
Example distinct_order_selected :
  accepts_q PostgreSQL (distinct_order (col v1)) = true /\ accepts_q PostgreSQL (distinct_order (col c0)) = true.
Proof. split; check. Qed.

(** static errors of the windows (MariaDB's [win_*] tests; TODO 8.25): [NTILE (0)] and a frame which starts after
    its end are rejected by every dialect, [LAG] over a window without [ORDER BY] by MariaDB *)
Definition win (f : swfun TNull relname) (lo : list (sorder TNull relname)) :=
  window (select_full Set_All (s_list [as_ (col v1) c0]) [tt] c_true g_fine c_true) [w_as f [] lo (Attr_Z "w")].
Example ntile_zero :
  map (fun d => accepts_q d (win (w_ntile 0) [o_by (col c0) Asc])) [PostgreSQL; MySQL; MariaDB; SQLite] = [false; false; false; false].
Proof. check. Qed.
Example ntile_two :
  map (fun d => accepts_q d (win (w_ntile 2) [o_by (col c0) Asc])) [PostgreSQL; MySQL; MariaDB; SQLite] = [true; true; true; true].
Proof. check. Qed.
Example lag_without_order :
  map (fun d => accepts_q d (win (W_Lag (col c0) 1 (cst NullZ)) [])) [PostgreSQL; MySQL; MariaDB] = [true; true; false].
Proof. check. Qed.
Example frame_start_after_end :
  map (fun d => accepts_q d (win (w_agg "sum" (col c0) (Frame_Rows (Following 0) Current_Row)) [o_by (col c0) Asc]))
      [PostgreSQL; MySQL; MariaDB; SQLite] = [false; false; false; false].
Proof. check. Qed.
Example frame_ok :
  map (fun d => accepts_q d (win (w_agg "sum" (col c0) (Frame_Rows (Preceding 1) Current_Row)) [o_by (col c0) Asc]))
      [PostgreSQL; MySQL; MariaDB; SQLite] = [true; true; true; true].
Proof. check. Qed.

(** iteration 23 (TODO 8.25): MariaDB requires an [ORDER BY] for the ranks too ([is_order_list_mandatory]); a
    [RANGE] frame with an offset needs exactly one sort key in every engine; a [RANGE] frame bounded by
    [CURRENT ROW] does not, in MariaDB too ([ER_RANGE_FRAME_NEEDS_SIMPLE_ORDERBY] is raised only where a bound has
    an offset: [Window_frame_bound::is_unbounded] is [offset == NULL]; probes [c_range_keys], [c_range_no_order]
    of [tools/spec/dialect_probes/mariadb-12.0.2]) *)
Example rank_without_order :
  (map (fun d => accepts_q d (win w_rank [])) [PostgreSQL; MySQL; MariaDB; SQLite],
   map (fun d => accepts_q d (win w_cume_dist [])) [PostgreSQL; MariaDB],
   map (fun d => accepts_q d (win w_row_number [])) [PostgreSQL; MariaDB],
   accepts_q MariaDB (win w_rank [o_by (col c0) Asc]))
  = ([true; true; false; true], [true; false], [true; true], true).
Proof. check. Qed.
Definition two_keys := [o_by (col c0) Asc; o_by (col c0) Desc].
Example range_keys :
  (map (fun d => accepts_q d (win (w_agg "sum" (col c0) (Frame_Range (Preceding 1) Current_Row)) two_keys))
       [PostgreSQL; MySQL; MariaDB; SQLite],
   map (fun d => accepts_q d (win (w_agg "sum" (col c0) (Frame_Range (Preceding 1) Current_Row)) []))
       [PostgreSQL; MariaDB],
   map (fun d => accepts_q d (win (w_agg "sum" (col c0) (Frame_Range (Preceding 1) Current_Row)) [o_by (col c0) Asc]))
       [PostgreSQL; MySQL; MariaDB; SQLite],
   map (fun d => accepts_q d (win (w_agg "sum" (col c0) (Frame_Range Unbounded_Preceding Current_Row)) two_keys))
       [PostgreSQL; MySQL; MariaDB; SQLite],
   map (fun d => accepts_q d (win (w_agg "sum" (col c0) (Frame_Range Unbounded_Preceding Unbounded_Following)) two_keys))
       [PostgreSQL; MariaDB])
  = ([false; false; false; false], [false; false], [true; true; true; true], [true; true; true; true], [true; true]).
Proof. check. Qed.
