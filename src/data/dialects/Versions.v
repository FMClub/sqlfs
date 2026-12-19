(** * Per-version flags of the dialects (TODO 4.10)

    A version is a list of numbers ([8; 0; 31] is MySQL 8.0.31), compared lexicographically. For each family,
    [introduced] gives the first release which accepts a construct, from the release notes of the engine; a
    construct which is not in the table is accepted by every version which the dialect record covers.
    [at_version d fam v] is the dialect [d] restricted to the constructs of version [v]. *)
Require Import List String Bool Arith.
Require Import SqlFull Dialects PostgreSQL MySQL SQLite MariaDB TiDB OceanBase Percona PolarDBX GenericInstance.
Import ListNotations.
Open Scope string_scope.

Definition version := list nat.

Fixpoint version_le (a b : version) : bool :=
  match a, b with
  | nil, _ => true
  | _ :: _, nil => forallb (Nat.eqb 0) a
  | x :: a', y :: b' => if Nat.ltb x y then true else if Nat.ltb y x then false else version_le a' b'
  end.

Inductive family : Type := Fam_PostgreSQL | Fam_MySQL | Fam_SQLite | Fam_MariaDB | Fam_TiDB | Fam_OceanBase | Fam_PolarDBX.

(** The first release which accepts a construct. Sources: the release notes of PostgreSQL (8.4, 9.3, 9.4, 9.5,
    11, 13), the MySQL 8.0 release notes (8.0.1, 8.0.2, 8.0.14, 8.0.31), the SQLite release history (3.8.3,
    3.15.0, 3.25.0, 3.28.0, 3.30.0, 3.39.0), the MariaDB release notes (10.2.1, 10.2.2, 10.3.0, 10.5.0, 10.6.0) and manual (13.2),
    and the TiDB release notes (3.0, 5.0, 5.1), with TiDB 8.5.4 and the development version
    9.0.0-beta.2.pre for [LATERAL]. *)
Definition introduced (fam : family) (f : feature) : option version :=
  match fam, f with
  | Fam_PostgreSQL, (F_Window | F_With | F_Recursive) => Some [8; 4]
  | Fam_PostgreSQL, F_Lateral => Some [9; 3]
  | Fam_PostgreSQL, F_Filter_Agg => Some [9; 4]
  | Fam_PostgreSQL, (F_Grouping_Sets | F_Rollup | F_Cube) => Some [9; 5]
  | Fam_PostgreSQL, (F_Frame_Groups | F_Frame_Exclusion) => Some [11]
  | Fam_PostgreSQL, F_Fetch_Ties => Some [13]
  | Fam_MySQL, (F_With | F_Recursive) => Some [8; 0; 1]
  | Fam_MySQL, F_Window => Some [8; 0; 2]
  | Fam_MySQL, F_Lateral => Some [8; 0; 14]
  | Fam_MySQL, (F_Intersect | F_Except | F_Intersect_All | F_Except_All) => Some [8; 0; 31]
  | Fam_SQLite, (F_With | F_Recursive) => Some [3; 8; 3]
  | Fam_SQLite, F_Row_In => Some [3; 15]
  | Fam_SQLite, F_Window => Some [3; 25]
  | Fam_SQLite, (F_Frame_Groups | F_Frame_Exclusion) => Some [3; 28]
  | Fam_SQLite, (F_Filter_Agg | F_Nulls_Order) => Some [3; 30]
  | Fam_SQLite, (F_Right_Join | F_Full_Join) => Some [3; 39]
  | Fam_MariaDB, (F_Window | F_With) => Some [10; 2; 1]
  | Fam_MariaDB, F_Recursive => Some [10; 2; 2]
  | Fam_MariaDB, (F_Intersect | F_Except) => Some [10; 3]
  | Fam_MariaDB, (F_Intersect_All | F_Except_All) => Some [10; 5]
  | Fam_MariaDB, F_Fetch_Ties => Some [10; 6]
  (* [FILTER (WHERE ...)]: MariaDB 13.2 (the archived manual, [aggregate-functions/filter.md]); the record
     [MariaDB] is the one of 12.0.2, which rejects it *)
  | Fam_MariaDB, F_Filter_Agg => Some [13; 2]
  | Fam_TiDB, F_Window => Some [3]
  | Fam_TiDB, (F_Intersect | F_Except) => Some [5]
  | Fam_TiDB, (F_With | F_Recursive) => Some [5; 1]
  (* the development version 9.0.0-beta.2.pre accepts [LATERAL]; 8.5.4 does not (a syntax error) *)
  | Fam_TiDB, F_Lateral => Some [9]
  (* the MySQL mode of OceanBase: "Starting from V4.2.2, OceanBase Database in MySQL-compatible mode introduces the
     [LATERAL] keyword" (documentation V4.4.2, [200.subquery-of-mysql-mode.md]); accepted by 4.4.2.1
     ([tools/spec/oceanbase/4.4.2.1/constructs.out]) *)
  | Fam_OceanBase, F_Lateral => Some [4; 2; 2]
  | _, _ => None
  end.

Definition supported_in (fam : family) (v : version) (f : feature) : bool :=
  match introduced fam f with Some v0 => version_le v0 v | None => true end.

Definition at_version (d : vsem) (fam : family) (v : version) : vsem :=
  {| vs_name := vs_name d; vs_pred := vs_pred d; vs_symb := vs_symb d; vs_agg := vs_agg d;
     vs_is_null := vs_is_null d; vs_truth := vs_truth d; vs_of_truth := vs_of_truth d; vs_eq3 := vs_eq3 d;
     vs_order := vs_order d; vs_canon := vs_canon d; vs_nulls_smallest := vs_nulls_smallest d;
     vs_supports := fun f => vs_supports d f && supported_in fam v f;
     vs_scalar_first := vs_scalar_first d; vs_pred_error := vs_pred_error d; vs_const := vs_const d;
     vs_truth_error := vs_truth_error d; vs_cmp_coerce := vs_cmp_coerce d; vs_unify := vs_unify d;
     vs_window_arg := vs_window_arg d; vs_window_result := vs_window_result d;
     vs_tmp_store := vs_tmp_store d; vs_merge_subquery_items := vs_merge_subquery_items d;
     vs_tmp_dedup := vs_tmp_dedup d;
     vs_table_fun := vs_table_fun d; vs_of_rat := vs_of_rat d; vs_client := vs_client d; vs_key_error := vs_key_error d |}.

(** A version restricts, and never extends, the constructs of the dialect *)
Lemma at_version_sub d fam v f : vs_supports (at_version d fam v) f = true -> vs_supports d f = true.
Proof. simpl. intro H. apply andb_true_iff in H. tauto. Qed.

(** The latest versions accept what the dialect records accept *)
Lemma version_le_refl v : version_le v v = true.
Proof. induction v as [|x v IH]; simpl; [reflexivity|]. rewrite Nat.ltb_irrefl. exact IH. Qed.

Lemma supported_at_intro fam f v0 : introduced fam f = Some v0 -> supported_in fam v0 f = true.
Proof. unfold supported_in. intros ->. apply version_le_refl. Qed.

(** * Refinement (TODO 6.4)

    A version of a dialect evaluates every query as the dialect ([version_eval]: its record of evaluation is the
    one of the dialect, the constructs being a part of acceptance only), and accepts only queries which the
    dialect accepts ([version_accepted]): a version refines its dialect. *)
Lemma version_dialect : forall d fam v, dialect_of (at_version d fam v) = dialect_of d.
Proof. reflexivity. Qed.

Lemma version_to_dialect :
  forall d fam v (rel : Type) (q : squery TNull rel), to_dialect (at_version d fam v) q = to_dialect d q.
Proof. reflexivity. Qed.

Theorem version_eval :
  forall d fam v (rel : Type) ORN basesort instance ce env (q : squery TNull rel),
    eval_squery ORN (dialect_of (at_version d fam v)) basesort instance ce env (to_dialect (at_version d fam v) q) =
    eval_squery ORN (dialect_of d) basesort instance ce env (to_dialect d q).
Proof. reflexivity. Qed.

Theorem version_accepted :
  forall d fam v (rel : Type) (q : squery TNull rel),
    accepted_by (dialect_of (at_version d fam v)) (vs_supports (at_version d fam v)) (to_dialect (at_version d fam v) q) = true ->
    accepted_by (dialect_of d) (vs_supports d) (to_dialect d q) = true.
Proof.
intros d fam v rel q A; apply (accepted_mono (dialect_of d) (vs_supports (at_version d fam v))); [ | exact A].
intro f; apply at_version_sub.
Qed.

Definition MySQL57 := at_version MySQL Fam_MySQL [5; 7].
Definition MySQL80 := at_version MySQL Fam_MySQL [8; 0; 30].
Definition MySQL84 := at_version MySQL Fam_MySQL [8; 4].
(** MySQL 9.4.0: the record [MySQL_9_4] (MySQL.v), which differs from [MySQL] by the rounding of the decimal results
    of arithmetic (from 9.3); no construct of [feature] was added or removed in 9.0-9.4 (the grammar of [SELECT] of
    [sql/sql_yacc.yy] at [mysql-8.4.13] and [mysql-9.4.0], and the probes of [tools/spec/mysql94/]) *)
Definition MySQL94 := at_version MySQL_9_4 Fam_MySQL [9; 4].
(** MySQL 8.0.43 and Percona Server 8.0.43-34, the release of the ValScope paper; Percona follows MySQL's
    release numbers. The probes of [tools/spec/probes/percona-8.0.43/] give the same acceptance on MySQL 8.0.43,
    Percona 8.0.43-34 and MySQL 8.4.7 ([mysql80_43_supports], [percona80_43_supports]). *)
Definition MySQL8_0_43 := at_version MySQL Fam_MySQL [8; 0; 43].
Definition Percona8_0_43 := at_version Percona Fam_MySQL [8; 0; 43].
Definition PostgreSQL12 := at_version PostgreSQL Fam_PostgreSQL [12].
Definition PostgreSQL17 := at_version PostgreSQL Fam_PostgreSQL [17].
Definition SQLite3_24 := at_version SQLite Fam_SQLite [3; 24].
Definition SQLite3_45 := at_version SQLite Fam_SQLite [3; 45].
Definition MariaDB10_4 := at_version MariaDB Fam_MariaDB [10; 4].
Definition MariaDB10_6 := at_version MariaDB Fam_MariaDB [10; 6].
(** the release of the ValScope paper, whose record [MariaDB] is ([MariaDB.v]) *)
Definition MariaDB12_0 := at_version MariaDB Fam_MariaDB [12; 0; 2].
Definition TiDB4 := at_version TiDB Fam_TiDB [4].
Definition TiDB8_5 := at_version TiDB Fam_TiDB [8; 5].
(** OceanBase CE 4.4.2.1 in MySQL mode, the release of the ValScope paper: the record [OceanBaseMySQL] is that
    release ([Test_OceanBase442.v]) *)
Definition OceanBase4_4_2 := at_version OceanBaseMySQL Fam_OceanBase [4; 4; 2; 1].
(** PolarDB-X: the record is established on the compute node 5.4.19 with the data node 8.0.32 (the release of
    the ValScope paper); no earlier release is modelled, so [introduced] has no entry for [Fam_PolarDBX] *)
Definition PolarDBX5_4_19 := at_version PolarDBX Fam_PolarDBX [5; 4; 19].

(** Every construct of the MySQL family in [introduced] is older than 8.0.43: the versions 8.0.43 accept what
    the dialect records accept *)
Lemma supported_mysql_8_0_43 : forall f, supported_in Fam_MySQL [8; 0; 43] f = true.
Proof. destruct f; reflexivity. Qed.

Lemma mysql80_43_supports : forall f, vs_supports MySQL8_0_43 f = vs_supports MySQL f.
Proof. intro f; unfold MySQL8_0_43; cbn [at_version vs_supports]; rewrite supported_mysql_8_0_43; apply andb_true_r. Qed.

Lemma percona80_43_supports : forall f, vs_supports Percona8_0_43 f = vs_supports Percona f.
Proof. intro f; unfold Percona8_0_43; cbn [at_version vs_supports]; rewrite supported_mysql_8_0_43; apply andb_true_r. Qed.
