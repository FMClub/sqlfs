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

(** TiDB speaks the MySQL dialect: the semantics of the values is that of [MySQL.v]. What
    differs, established by the source of TiDB ([pkg/parser/parser.y],
    [pkg/parser/mysql/const.go], [pkg/parser/charset/charset.go],
    [pkg/planner/core/logical_plan_builder.go], master of November 2026):
    - the default collation is [utf8mb4_bin] with the attribute [PadSpace]
      ([charset.go]): strings are compared byte by byte, so the comparison is case
      sensitive, but trailing spaces are not significant;
    - the default [sql_mode] has [ONLY_FULL_GROUP_BY] ([mysql.DefaultSQLMode]), as MySQL;
    - [LATERAL] derived tables ([TableFactor: "LATERAL" SubSelect ...]): accepted by the
      development version (9.0.0-beta.2.pre), a syntax error in 8.5.4 ([Versions.v]);
    - no [INTERSECT ALL] nor [EXCEPT ALL]: the parser has them ([ast.IntersectAll],
      [ast.ExceptAll]), and the planner refuses them ("TiDB do not support intersect all",
      error 1105, in 8.5.4 and in the development version);
    - no [FULL OUTER JOIN]: the parser has the token [fullJoinType], and the planner refuses
      it ("This version of TiDB doesn't yet support 'FULL OUTER JOIN'", error 1235, in the
      development version; a syntax error in 8.5.4).
      The last two were found by running the statements on the servers; the record had them
      as supported, from the parser alone;
    - [WITH ROLLUP] and the function [GROUPING], but no [CUBE] and no [GROUPING SETS];
    - window frames [ROWS] and [RANGE]: [GROUPS] is parsed and rejected by the planner
      ([ErrNotSupportedYet("GROUPS")]);
    - no [FILTER] clause, no [NULLS FIRST] / [NULLS LAST] in [ORDER BY], and
      [FETCH FIRST n ROWS ONLY] without [WITH TIES] nor [PERCENT];
    - [WITH RECURSIVE] and [ANY] / [ALL] subqueries are supported. *)
Definition tidb_supports (f : feature) : bool :=
  match f with
  | F_Frame_Groups | F_Filter_Agg | F_Nulls_Order | F_Grouping_Sets | F_Cube
  | F_Fetch_Ties | F_Fetch_Percent
  | F_Intersect_All | F_Except_All | F_Full_Join
  | F_Frame_Exclusion | F_Null_Treatment | F_From_Last | F_Rec_Aggregate | F_Group_Aggregate | F_Frame_Bounds | F_Ntile_Zero | F_Lambda_Invalid | F_Range_Offset_Keys => false
  | _ => true
  end.

(** The default session: [utf8mb4_bin] (PAD SPACE, case sensitive), [ONLY_FULL_GROUP_BY] in
    [sql_mode] ([mysql.DefaultSQLMode]), [group_concat_max_len] = 1024
    ([DefGroupConcatMaxLen] in [pkg/sessionctx/vardef/tidb_vars.go]). *)
Definition tidb_default_session : my_session := mk_my_session true Coll_Binary 4 false true 1024%N Eng_TiDB.

Definition TiDB : vsem := mysql_vs tidb_default_session "TiDB" tidb_supports.
