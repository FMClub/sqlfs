(************************************************************************************)
(**                                                                                 *)
(**                 The Extension of SQLFormalSemantics Library                     *)
(**                                                                                 *)
(**              The PolarDB-X dialect (compute node 5.4.19, DN 8.0.32)             *)
(**                                                                                 *)
(************************************************************************************)

Require Import List String NArith.

Require Import Collation SqlFull Dialects MySQL.

Import ListNotations.
Open Scope string_scope.

(** * PolarDB-X

    PolarDB-X is the distributed, open-source edition of Alibaba's PolarDB (not PolarDB for MySQL,
    which is [PolarDB.v]). It is the "PolarDB" of the ValScope paper (OSDI 2026), whose server reports
    the data node "X-Cluster 8.0.32". A query goes to a compute node (CN, [polardbx-sql], Java, a
    Calcite-based optimizer), which parses and validates it, then sends the parts which it can push
    down, as MySQL text, to the data nodes (DN, [polardbx-engine], MySQL 8.0.32), and evaluates the rest
    itself (joins and aggregates across shards, set operations, window functions, grouping sets,
    recursive common table expressions).

    Sources, cited below as [src] and [run]:
    - [src]: [github.com/polardb/polardbx-sql], tag [polardbx-sql-5.4.19-20250822-17558320] (commit
      [b1019bbf]), the latest 5.4.19 build; the official manual ([doc.polardbx.com]) is not archived
      (the host is not reachable from the cloud environment), so no behaviour rests on it;
    - [run]: the Docker image [polardbx/polardb-x:latest] (CN [5.6.29-PXC-5.4.19-SNAPSHOT], DN
      [8.0.32-X-Cluster-8.4.19]), the one the paper and the ValScope campaigns used, started on
      2026-12-18; the queries and their outputs are recorded in [tools/spec/dialect_probes/polardbx-5.4.19/].

    ** What the record models

    The value semantics is that of the DN, MySQL 8.0.32 ([mysql_vs], the kernel of [MySQL.v]), under the
    session of PolarDB-X; the constructs are those which the CN accepts and implements; the functions are
    those of MySQL which the CN's validator knows. On a table of a database created by [CREATE DATABASE d]
    (mode [drds], the default; ValScope's campaigns create their databases so), a query over tables
    of one group is pushed down whole ([EXPLAIN]: one [LogicalView] with the text of the query), so the DN
    computes the values ([run]: [a / 3] is [0.3333], [9223372036854775807 + a] is error 1690 of the DN, as
    in MySQL).

    The session ([run]: [SELECT @@sql_mode, @@collation_connection, @@div_precision_increment,
    @@group_concat_max_len]; [SHOW CREATE TABLE]):
    - [sql_mode] is [NO_ENGINE_SUBSTITUTION]: no [ONLY_FULL_GROUP_BY] ([SELECT a, b FROM t GROUP BY b]
      and [SELECT DISTINCT b FROM t ORDER BY a] are accepted), no [PIPES_AS_CONCAT] ([||] is the
      logical OR: ['a' || 'b'] is [0]);
    - the collation of the connection is [utf8mb3_general_ci], and that of the columns of a table of a
      [drds] database [utf8mb4_general_ci]: one weight per character, case and accent insensitive
      (['a' = 'A'], ['ä' = 'a'] and ['ß' = 's'] are [1]), [PAD SPACE] (['a' = 'a '] is [1]; on the DN,
      ['A ' LIKE 'A'] is [0]);
    - [div_precision_increment] is 4, [group_concat_max_len] is 1024.

    ** What depends on the plan, and is not modelled

    Where the CN evaluates an expression itself, its Java evaluator differs from the DN; which node
    evaluates an expression depends on the plan. Observed ([run]):
    - an expression whose operands are all constants is folded by the optimizer: [7 / 2] is
      [3.500000000], [1 / 7] is [0.142857142] and [1.2345678 / 3] is [0.411522600000000000] (the quotient
      truncated at the scale of [FastDecimalUtils.div], [frac1 + frac2 + 4] rounded up to a multiple of
      9 digits, without the rounding to [frac1 + 4] which MySQL's [Item_func_div] does; [src]:
      [Decimal.divide], [AbstractDecimalCalculator.doDivide]); [9223372036854775807 + 1] wraps around to
      [-9223372036854775808] instead of error 1690; ['abc' REGEXP 'B'] is [0] (case sensitive) and
      ['a' LIKE 'a '] is [1]; the same expressions over a column of a table are computed by the DN as
      MySQL does ([7 / 2] in [SELECT 7 / 2 FROM t] is [3.5000]);
    - the CN prints the doubles which the DN returns in Java's notation ([1.0], [1.0E-4], [4.0] where
      MySQL prints [1], [0.0001], [4]), and those which it computes itself as MySQL does; the
      client-level text of a result ([vs_client]) is therefore not modelled.

    ** Parsed and ignored: not modelled

    [agg (...) FILTER (WHERE ...)] and [NULLS FIRST] / [NULLS LAST] are accepted by the parser and
    dropped by the optimizer ([run], [EXPLAIN]: the text pushed down has neither): [COUNT (1) FILTER
    (WHERE a > 1)] counts every row, and [ORDER BY a NULLS LAST] puts the NULLs first. A query which
    uses them has no meaning in the model ([F_Filter_Agg] and [F_Nulls_Order] are not supported), so
    no relation proved for this dialect relies on them. *)

(** * The constructs

    Established by running each construct ([run]; the error codes are those of the CN):
    - [INTERSECT], [EXCEPT] and [MINUS] (a synonym of [EXCEPT]); [INTERSECT ALL] is a syntax error
      (4500) and [EXCEPT ALL] is refused ("EXCEPT ALL not support!", 4500). The set operators have
      the same precedence, from left to right: [SELECT 1 UNION SELECT 1 INTERSECT SELECT 2] is empty
      (MySQL: one row), which is a matter of the parser ([tools/spec/sql2coq.py]);
    - [RIGHT JOIN]; no [FULL JOIN] ("Do not support join type FULL_OUTER_JOIN", 4500) and no
      [LATERAL] (4501);
    - [GROUP BY ... WITH ROLLUP], [ROLLUP (...)], [CUBE (...)], [WITH CUBE], [GROUPING SETS] and
      [GROUPING] (computed by the CN: [Expand] and [HashAgg]);
    - window functions with [ROWS] and [RANGE] frames; no [GROUPS] (a syntax error), no [EXCLUDE],
      no [IGNORE NULLS], no [FROM LAST]; [RANK], [DENSE_RANK] and [PERCENT_RANK] need an [ORDER BY]
      in their window (4518, "RANK or DENSE_RANK functions require ORDER BY clause"), and [CUME_DIST]
      without one fails (4700); [LAG] and [LEAD] without [ORDER BY] are accepted, which the model,
      with one feature [F_No_Order_List] for the six functions, does not tell apart (it rejects them:
      an under-approximation of the accepted queries); a [RANGE] frame over an [ORDER BY] of several
      keys is refused, even unbounded ("RANGE clause cannot be used with compound ORDER BY clause",
      4518); [NTILE (0)] fails (4700, "/ by zero"); a frame whose start is after its end is refused
      ("Frame is invalid!", 4500);
    - [FETCH FIRST n ROWS ONLY], without [WITH TIES] (4500) nor [PERCENT] (4500);
    - [WITH RECURSIVE], [ANY] / [ALL] subqueries, [(a, b) IN (SELECT ...)];
    - [FILTER] and [NULLS FIRST] / [NULLS LAST]: parsed and ignored (above). *)
Definition pdx_supports (f : feature) : bool :=
  match f with
  | F_Full_Join | F_Lateral | F_Intersect_All | F_Except_All => false
  | F_Frame_Groups | F_Frame_Exclusion | F_Null_Treatment | F_From_Last => false
  | F_No_Order_List | F_Range_Keys | F_Range_Offset_Keys | F_Ntile_Zero | F_Lambda_Invalid | F_Frame_Bounds => false
  | F_Filter_Agg | F_Nulls_Order => false
  | F_Fetch_Ties | F_Fetch_Percent => false
  | F_Rec_Aggregate | F_Group_Aggregate => false
  | _ => true
  end.

(** The default session ([run]): [utf8mb4_general_ci] (PAD SPACE, case and accent insensitive),
    [sql_mode] [NO_ENGINE_SUBSTITUTION] (no [ONLY_FULL_GROUP_BY], no [PIPES_AS_CONCAT]),
    [div_precision_increment] 4, [group_concat_max_len] 1024; the DN is MySQL 8.0.32, whose library of
    regular expressions is ICU ([Eng_MySQL]). *)
Definition pdx_default_session : my_session :=
  mk_my_session true Coll_General_CI 4 false false 1024%N Eng_MySQL.

(** * The functions

    The CN validates every call against its operator table ([TddlOperatorTable] and Calcite's
    [SqlStdOperatorTable], [src]) before anything is pushed down: a function which it does not know is
    refused ("No match found for function signature", 4526), even when the DN has it. Each function of
    the MySQL record was called on the server ([run], [functions.out]): these are refused. *)
Definition pdx_missing_functions : list string :=
  [ "any_value"; "inet_aton"; "inet_ntoa"; "is_ipv4"; "json_overlaps";
    "regexp_like"; "regexp_instr"; "regexp_substr"; "regexp_replace";
    (* a synonym of [TIMESTAMPDIFF] in the tables of [MySQL.v], refused by the CN *)
    "timestamp_diff" ].

Definition pdx_missing (s : string) : bool := existsb (String.eqb s) pdx_missing_functions.

(** the MySQL record without the functions which the CN refuses *)
Definition pdx_restrict (d : vsem) : vsem :=
  {| vs_name := vs_name d;
     vs_pred := fun s => if pdx_missing s then None else vs_pred d s;
     vs_symb := fun s => if pdx_missing s then None else vs_symb d s;
     vs_agg := fun s => if pdx_missing s then None else vs_agg d s;
     vs_is_null := vs_is_null d; vs_truth := vs_truth d; vs_of_truth := vs_of_truth d; vs_eq3 := vs_eq3 d;
     vs_order := vs_order d; vs_canon := vs_canon d; vs_nulls_smallest := vs_nulls_smallest d;
     vs_supports := vs_supports d;
     vs_scalar_first := vs_scalar_first d; vs_pred_error := vs_pred_error d; vs_const := vs_const d;
     vs_truth_error := vs_truth_error d; vs_cmp_coerce := vs_cmp_coerce d; vs_unify := vs_unify d;
     vs_window_arg := vs_window_arg d; vs_window_result := vs_window_result d;
     vs_tmp_store := vs_tmp_store d; vs_merge_subquery_items := vs_merge_subquery_items d;
     vs_tmp_dedup := vs_tmp_dedup d;
     vs_table_fun := vs_table_fun d; vs_of_rat := vs_of_rat d; vs_client := vs_client d; vs_key_error := vs_key_error d |}.

(** PolarDB-X under a session [ss] (a script which changes [sql_mode] or [div_precision_increment]:
    [my_with pdx_default_session ...]) *)
Definition polardbx_vs (ss : my_session) : vsem := pdx_restrict (mysql_vs ss "PolarDB-X" pdx_supports).

Definition PolarDBX : vsem := polardbx_vs pdx_default_session.

(** The restriction changes only the tables of functions: the evaluation of a query which uses none of
    the refused functions is that of the MySQL kernel under the same session. *)
Lemma pdx_restrict_supports d f : vs_supports (pdx_restrict d) f = vs_supports d f.
Proof. reflexivity. Qed.
