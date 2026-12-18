(** * Per-version flags (TODO 4.10): a construct introduced in version N is rejected before it *)
Require Import List String ZArith NArith.
Require Import Bool3 FlatData ListFacts OrderedSet
        FiniteSet FiniteBag FiniteCollection Tree Formula SqlFull.
Require Import Values TuplesImpl GenericInstance SqlSyntax SqlFullSyntax
        Dialects PostgreSQL MySQL SQLite MariaDB TiDB Versions.
Import ListNotations.
Open Scope string_scope.
Ltac check := vm_compute; reflexivity.
Notation c0 := (Attr_Z "c0").
Definition accepts (d : vsem) (q : squery) : bool := accepted_by (dialect_of d) (vs_supports d) (to_dialect d q).
Definition t := values_ [c0] [[int 1]; [int 2]].

(** [INTERSECT]: MySQL 8.0.31, MariaDB 10.3, TiDB 5.0 *)
Definition q_inter := set_op_ Inter Set_Distinct t t.
Example inter_80 : (accepts MySQL q_inter, accepts MySQL80 q_inter, accepts MySQL84 q_inter) = (true, false, true).
Proof. check. Qed.
Example inter_maria : (accepts MariaDB10_6 q_inter, accepts TiDB4 q_inter) = (true, false).
Proof. check. Qed.

(** window functions: MySQL 8.0.2, SQLite 3.25 *)
Definition q_win := window t [w_as w_row_number [] [] (Attr_Z "rn")].
Example win : (accepts MySQL57 q_win, accepts MySQL80 q_win, accepts SQLite3_24 q_win, accepts SQLite3_45 q_win)
              = (false, true, false, true).
Proof. check. Qed.

(** [RIGHT JOIN] in SQLite: 3.39 *)
Definition q_right := select_where [as_ (col c0) c0] [join J_Right (from_query t) (from_as t [(c0, Attr_Z "c1")]) c_true] c_true.
Example right_join : (accepts SQLite3_24 q_right, accepts SQLite3_45 q_right) = (false, true).
Proof. check. Qed.

(** a version only restricts: a query which the dialect rejects is rejected at every version *)
Example full_mysql : accepts MySQL84 (select_where [as_ (col c0) c0] [join J_Full (from_query t) (from_as t [(c0, Attr_Z "c1")]) c_true] c_true) = false.
Proof. check. Qed.

(** TiDB v8.5.3 (the release of the ValScope paper): the constructs which the server accepts and
    rejects, run on [pingcap/tidb:v8.5.3] on 2026-12-18 ([tools/spec/tidb/probes_v8.5.3.sql], the
    probes [c_*]; outputs in [tools/spec/tidb/results_v8.5.3.txt]). Rejected: [FULL [OUTER] JOIN],
    [LATERAL], [GROUPING SETS], [CUBE], [NULLS LAST], [FILTER], [FETCH ... WITH TIES], [PERCENT] and
    [EXCLUDE] (error 1064), [INTERSECT ALL], [EXCEPT ALL] (1105), [GROUPS], [IGNORE NULLS], [FROM LAST]
    (1235), [NTILE (0)] (1210), a frame whose start follows its end (3586), a [RANGE] offset over two
    keys (3587), an aggregate in the recursive term (3575) and in [GROUP BY] (1111). The bare column
    and [DISTINCT ... ORDER BY] a column which is not selected are rejected by [ONLY_FULL_GROUP_BY]
    (errors 1055, 8123, 3065), which the session of the dialect has, not by [vs_supports]. *)
Definition tidb853_features : list (feature * bool) :=
  [ (F_Right_Join, true); (F_Full_Join, false); (F_Lateral, false); (F_Intersect, true); (F_Except, true);
    (F_Intersect_All, false); (F_Except_All, false); (F_Window, true); (F_Frame_Groups, false);
    (F_Filter_Agg, false); (F_Nulls_Order, false); (F_Any_All, true); (F_With, true); (F_Recursive, true);
    (F_Grouping_Sets, false); (F_Rollup, true); (F_Cube, false); (F_Fetch_Ties, false);
    (F_Fetch_Percent, false); (F_Cond_Value, true); (F_Row_In, true); (F_Frame_Exclusion, false);
    (F_Null_Treatment, false); (F_From_Last, false); (F_Rec_Aggregate, false); (F_Group_Aggregate, false);
    (F_Frame_Bounds, false); (F_Ntile_Zero, false); (F_No_Order_List, true); (F_Range_Offset_Keys, false);
    (F_Range_Keys, true) ].

Example tidb_8_5_3_constructs :
  forallb (fun fb => Bool.eqb (vs_supports TiDB8_5_3 (fst fb)) (snd fb)) tidb853_features = true.
Proof. check. Qed.

Example tidb_8_5_3_lateral :
  accepts TiDB8_5_3 (select_where [as_ (col c0) c0] [join_lateral J_Inner (from_query t) (from_as t [(c0, Attr_Z "c1")]) c_true] c_true) = false.
Proof. check. Qed.
