(************************************************************************************)
(**                                                                                 *)
(**                 The Extension of SQLFormalSemantics Library                     *)
(**                                                                                 *)
(**                              The TiDB dialect                                   *)
(**                                                                                 *)
(************************************************************************************)

Require Import List String ZArith NArith.

Require Import Collation Bool3 OrderedSet SqlFull Values Dialects ValueKit MySQL.

Open Scope string_scope.

(** TiDB speaks the MySQL dialect: the semantics of the values is that of [MySQL.v]. The record is
    pinned to TiDB v8.5.3, the release of the ValScope paper (OSDI 2026): every rule below cites the
    source at the tag [v8.5.3] of [pingcap/tidb] (commit [dc2548aa], the hash the server reports) or the
    TiDB documentation of the branch [release-8.5] (archived in the project's [dialect-docs/tidb-8.5/]),
    and a run on the server [pingcap/tidb:v8.5.3] on 2026-12-18 ([tools/spec/tidb/probes_v8.5.3.sql],
    outputs in [tools/spec/tidb/results_v8.5.3.txt], probe ids in brackets). v8.5.4 gives the same outputs
    on every probe but the order of the rows of [c_rollup], which has no [ORDER BY]. What differs from MySQL:
    - the default collation is [utf8mb4_bin] with the attribute [PadSpace]
      ([pkg/parser/mysql/charset.go]: [DefaultCollationName]; [pkg/util/collate/bin.go]:
      [binPaddingCollator]; [character-set-and-collation.md]): strings are compared byte by byte, so the
      comparison is case sensitive, but trailing spaces are not significant ([collation_server],
      [s_case], [s_pad], [s_distinct]);
    - the default [sql_mode] has [ONLY_FULL_GROUP_BY] ([pkg/parser/mysql/const.go]: [DefaultSQLMode];
      [sql-mode.md]; [sql_mode], [c_bare_column_table], [c_bare_column_agg]);
    - no [LATERAL] derived tables: the grammar of v8.5.3 has none, a syntax error (1064) ([c_lateral]; the
      development version 9.0.0-beta.2.pre accepts them, [Versions.v]);
    - no [INTERSECT ALL] nor [EXCEPT ALL]: the planner refuses them ("TiDB do not support intersect all",
      error 1105; [pkg/planner/core/logical_plan_builder.go], [set-operators.md]; [c_intersect_all],
      [c_except_all]);
    - no [FULL OUTER JOIN]: a syntax error (1064) in v8.5.3, whose grammar has no full join
      ([c_full_join]; error 1235 in the development version);
    - [WITH ROLLUP] and the function [GROUPING], but no [CUBE] and no [GROUPING SETS]
      ([group-by-modifier.md]; [c_rollup_grouping], [c_cube], [c_grouping_sets]);
    - window frames [ROWS] and [RANGE]: [GROUPS], [IGNORE NULLS] and [FROM LAST] are parsed and rejected by
      the planner ([ErrNotSupportedYet], error 1235, [logical_plan_builder.go]; [c_frame_groups],
      [c_null_treatment], [c_from_last]), [EXCLUDE] is a syntax error ([c_frame_exclude]);
    - no [FILTER] clause, no [NULLS FIRST] / [NULLS LAST] in [ORDER BY], and
      [FETCH FIRST n ROWS ONLY] without [WITH TIES] nor [PERCENT] ([c_filter], [c_nulls_last],
      [c_fetch_only], [c_fetch_ties], [c_fetch_percent]);
    - [WITH RECURSIVE] and [ANY] / [ALL] subqueries are supported ([c_recursive], [c_any], [c_all]). *)
Definition tidb_supports (f : feature) : bool :=
  match f with
  | F_Frame_Groups | F_Filter_Agg | F_Nulls_Order | F_Grouping_Sets | F_Cube
  | F_Fetch_Ties | F_Fetch_Percent
  | F_Intersect_All | F_Except_All | F_Full_Join
  | F_Frame_Exclusion | F_Null_Treatment | F_From_Last | F_Rec_Aggregate | F_Group_Aggregate | F_Frame_Bounds | F_Ntile_Zero | F_Range_Offset_Keys => false
  | _ => true
  end.

(** The default session of v8.5.3: [utf8mb4_bin] (PAD SPACE, case sensitive), [div_precision_increment] = 4,
    [ONLY_FULL_GROUP_BY] in [sql_mode] ([mysql.DefaultSQLMode]), [group_concat_max_len] = 1024
    ([DefGroupConcatMaxLen] in [pkg/sessionctx/variable/tidb_vars.go]); the server gives these values
    ([collation_connection], [div_precision_increment], [sql_mode], [group_concat_max_len],
    [v_group_concat_len]). *)
Definition tidb_default_session : my_session := mk_my_session true Coll_Binary 4 false true 1024%N Eng_TiDB.

Definition TiDB : vsem := mysql_vs tidb_default_session "TiDB" tidb_supports.
