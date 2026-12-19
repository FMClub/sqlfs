(************************************************************************************)
(**                                                                                 *)
(**                 The Extension of SQLFormalSemantics Library                     *)
(**                                                                                 *)
(**                              The MariaDB dialect                                *)
(**                                                                                 *)
(************************************************************************************)

Require Import List String ZArith NArith.

Require Import Collation Bool3 OrderedSet SqlFull Values Dialects ValueKit MySQL.

Open Scope string_scope.

(** MariaDB is a fork of MySQL: the semantics of the values (three-valued comparisons, string to
    number conversions, [div_precision_increment], the aggregates, the functions of
    [MySQL.v]) is that of MySQL. The record is pinned to MariaDB Community Server 12.0.2, the
    release of the ValScope paper. Every difference below is established by the source of the
    server at the tag [mariadb-12.0.2] (commit [aab83aec], files [sql/sql_yacc.yy],
    [sql/sys_vars.cc], [sql/sql_window.cc], [cmake/character_sets.cmake]) and by a query run on
    the Docker image [mariadb:12.0.2], whose output is recorded in
    [tools/spec/dialect_probes/mariadb-12.0.2/results.txt] (the probe identifiers are given in
    brackets below):
    - the default collation is [utf8mb4_uca1400_ai_ci]: case and accent insensitive, and
      [PAD SPACE] (the variants without padding are named [..._nopad_...]) ([s_collation_connection],
      [v_case_eq], [v_accent], [v_nopad]);
    - the default [sql_mode] is [STRICT_TRANS_TABLES, ERROR_FOR_DIVISION_BY_ZERO,
      NO_AUTO_CREATE_USER, NO_ENGINE_SUBSTITUTION] ([s_sql_mode]): no [ONLY_FULL_GROUP_BY], so a
      column which is neither grouped nor aggregated is accepted (its value is the one of an
      arbitrary row, which is not modelled) ([c_bare_column], [c_order_not_selected]), and no
      [PIPES_AS_CONCAT], so [||] is the logical OR ([v_pipes]);
    - [INTERSECT [ALL]] and [EXCEPT [ALL]] ([union_option] is shared by the three set
      operators), [FETCH FIRST ... WITH TIES] ([only_or_with_ties]) and no [PERCENT]
      ([c_intersect_all], [c_except_all], [c_fetch_ties], [c_fetch_percent]);
    - no [FILTER (WHERE ...)] on aggregates: the grammar of 12.0.2 has no such clause, which
      MariaDB 13.2 adds ([attach_func_filter]; the archived manual, [aggregate-functions/filter.md])
      ([c_filter]);
    - window frames in [ROWS] and [RANGE] mode only ([Window_frame::UNITS_ROWS],
      [UNITS_RANGE]: no [GROUPS]) ([c_frame_groups]), no frame exclusion
      ([ER_FRAME_EXCLUSION_NOT_SUPPORTED]) ([c_frame_exclusion]), no [IGNORE NULLS] and no
      [FROM LAST] ([c_ignore_nulls], [c_from_last]);
    - a [RANGE] frame needs an [ORDER BY] of one key only where one of its bounds has an offset
      ([ER_RANGE_FRAME_NEEDS_SIMPLE_ORDERBY] in [setup_windows] is raised unless both bounds
      are "unbounded", and [Window_frame_bound::is_unbounded] is [offset == NULL], which holds for
      [CURRENT ROW] too): a frame bounded by [CURRENT ROW] over several keys or none is accepted,
      the peers being the rows equal on every key ([c_range_offset_keys], [c_range_keys],
      [c_range_keys_peers], [c_range_no_order]);
    - no [FULL JOIN] (the join productions have [LEFT], [RIGHT], [INNER], [CROSS],
      [NATURAL]) and no [LATERAL] (no such token in [sql/lex.h]) ([c_full_join], [c_lateral]);
    - [WITH ROLLUP] only: [WITH CUBE] is rejected ([ER_NOT_SUPPORTED_YET], error 1235), and
      there is no [GROUPING SETS] ([c_with_rollup], [c_with_cube], [c_grouping_sets]);
    - no [NULLS FIRST] / [NULLS LAST]: the token does not exist ([c_nulls_last]);
    - [WITH RECURSIVE] and [ANY] / [ALL] subqueries are supported ([c_recursive], [c_any_all]).
    Not in this record, being later than 12.0.2: [FILTER] (13.2), the JSON operators [->] and
    [->>] (13.1), [IS JSON] (12.3), [TO_DATE] (12.3), [XXH3] and [XXH32] (13.1), [MONTHS_BETWEEN],
    [TO_NUMBER] and [TRUNC] (13.x), and [JSON_DEPTH] without bound (12.2; 32 levels before). *)
Definition maria_supports (f : feature) : bool :=
  match f with
  | F_Full_Join | F_Lateral | F_Frame_Groups | F_Nulls_Order | F_Filter_Agg
  | F_Grouping_Sets | F_Cube | F_Fetch_Percent
  | F_Frame_Exclusion | F_Null_Treatment | F_From_Last | F_Rec_Aggregate | F_Group_Aggregate | F_Frame_Bounds | F_Ntile_Zero | F_Lambda_Invalid | F_Range_Offset_Keys => false
  (* [ER_NO_ORDER_LIST_IN_WINDOW_SPEC] ([c_no_order_list]) *)
  | F_No_Order_List => false
  | _ => true
  end.

(** The default session: [utf8mb4_uca1400_ai_ci] (PAD SPACE, case insensitive), no
    [ONLY_FULL_GROUP_BY] nor [PIPES_AS_CONCAT] in [sql_mode], [div_precision_increment] = 4,
    [group_concat_max_len] = 1048576 ([Sys_group_concat_max_len] in [sql/sys_vars.cc];
    [s_div_prec], [s_gc_max_len]). *)
Definition maria_default_session : my_session := mk_my_session true Coll_UCA900_AI_CI 4 false false 1048576%N Eng_MariaDB.

Definition MariaDB : vsem := mysql_vs maria_default_session "MariaDB" maria_supports.
