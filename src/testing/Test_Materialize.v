(************************************************************************************)
(**                                                                                 *)
(**                 The Extension of SQLFormalSemantics Library                     *)
(**                                                                                 *)
(**   Tests of the values of materialized derived tables, common table              *)
(**   expressions and set operations ([tmp_store], [squery_merges]).                *)
(**                                                                                 *)
(************************************************************************************)

(** The cases were run on MySQL 8.4.13 and MariaDB 13.1.2 with the tables [t(y INT)] holding [-1], [0],
    [0] and [u(x INT)] holding [1], [2], [-1], [3]; the expected texts are those of both servers unless
    a case says otherwise. A [DECIMAL] holds more digits than its scale ([y / 3] has scale 4 and the
    9 digits [-0.333333333], [AVG(y)] too); a derived table or a common table expression which is
    materialized keeps its values as fields of their types, which rounds them to their scale, ties away
    from zero, and the digits held become the scale ([a / 7] divides [-0.3333]). A query which the
    optimizer merges into the query which reads it keeps the digits. Multiplying by [100000000] shows
    them. *)

Require Import List String ZArith NArith.

Require Import Bool3 FlatData ListFacts OrderedSet
        FiniteSet FiniteBag FiniteCollection Tree Formula SqlFull.

Require Import Values TuplesImpl GenericInstance SqlSyntax SqlFullSyntax
        Dialects ValueKit PostgreSQL MySQL MariaDB TiDB SpecRunner.

Import Tuple.
Import ListNotations.
Open Scope string_scope.

Ltac check := vm_compute; reflexivity.

Notation c0 := (Attr_Z "c0").
Notation c1 := (Attr_Z "c1").
Notation y := (Attr_Z "y").
Notation x := (Attr_Z "x").
Notation a := (Attr_Z "a").
Notation a1 := (Attr_Z "a1").
Notation a2 := (Attr_Z "a2").
Notation b := (Attr_Z "b").
Notation n := (Attr_Z "n").
Notation r := (Attr_Z "r").

Definition tabs : list table_spec :=
  [("t", [y], [[VZ (-1)]; [VZ 0]; [VZ 0]]); ("u", [x], [[VZ 1]; [VZ 2]; [VZ (-1)]; [VZ 3]])].

Definition is_m1 := pred "=" [col y; int (-1)].
Definition third := fn "/" [col y; int 3].
Definition big (e : sexpr) := fn "*" [e; int 100000000].
(** [SELECT a * 100000000 FROM (q) d] *)
Definition outer (q : squery) := select_where [as_ (big (col a)) c0] [from_query q] c_true.
Definition avg_y := select_where [as_ (agg "avg" (col y)) a] [from_table "t"] c_true.
Definition third_m1 := select_where [as_ third a] [from_table "t"] is_m1.

Definition case (id : string) (q : squery) (expected : list (list string)) (sql : string) :=
  mk_case id false tabs q expected sql.

Definition common : list spec_case :=
  [ case "aggregate" (outer avg_y) [["-33330000.0000"]]
      "SELECT a*100000000 FROM (SELECT AVG(y) a FROM t) d";
    (* the same aggregate, not stored *)
    case "aggregate_direct" (select_where [as_ (big (agg "avg" (col y))) c0] [from_table "t"] c_true)
      [["-33333333.3000"]] "SELECT AVG(y)*100000000 FROM t";
    (* a derived table which is merged *)
    case "merged" (outer third_m1) [["-33333333.3000"]]
      "SELECT a*100000000 FROM (SELECT y/3 a FROM t WHERE y = -1) d";
    case "distinct" (outer (select_distinct [as_ third a] [from_table "t"] is_m1)) [["-33330000.0000"]]
      "SELECT a*100000000 FROM (SELECT DISTINCT y/3 a FROM t WHERE y = -1) d";
    case "limit" (outer (order_limit third_m1 [] None (Some 5%N))) [["-33330000.0000"]]
      "SELECT a*100000000 FROM (SELECT y/3 a FROM t WHERE y = -1 LIMIT 5) d";
    case "union_all" (outer (set_op_ Union Set_All third_m1 (select_where [as_ (int 0) a] [] c_true)))
      [["-33330000.0000"]; ["0.0000"]]
      "SELECT a*100000000 FROM (SELECT y/3 a FROM t WHERE y = -1 UNION ALL SELECT 0) d";
    (* the column of the set operation has the largest scale, 6, and [1/3] is stored with 6 digits *)
    case "union_scale"
      (outer (set_op_ Union Set_All (select_where [as_ (fn "/" [int 1; int 3]) a] [] c_true)
                                    (select_where [as_ (cst (VD 500000 6)) a] [] c_true)))
      [["33333300.000000"]; ["50000000.000000"]]
      "SELECT a*100000000 FROM (SELECT 1/3 a UNION ALL SELECT 0.500000) d";
    case "window"
      (select_where [as_ (big (col a)) c0; as_ (col r) c1]
                    [from_query (window third_m1 [w_as w_row_number [] [] r])] c_true)
      [["-33330000.0000"; "1"]]
      "SELECT a*100000000, r FROM (SELECT y/3 a, ROW_NUMBER() OVER () r FROM t WHERE y = -1) d";
    case "group_by" (outer (select_group [as_ third a] [from_table "t"] is_m1 [col y] c_true)) [["-33330000.0000"]]
      "SELECT a*100000000 FROM (SELECT y/3 a FROM t WHERE y = -1 GROUP BY y) d";
    case "having" (outer (select_full Set_All (s_list [as_ third a]) [from_table "t"] is_m1 g_fine (pred "<" [third; int 0])))
      [["-33330000.0000"]]
      "SELECT a*100000000 FROM (SELECT y/3 a FROM t WHERE y = -1 HAVING a < 0) d";
    (* no table: [SELECT 1/3] *)
    case "literal" (outer (select_where [as_ (fn "/" [int (-1); int 3]) a] [] c_true)) [["-33330000.0000"]]
      "SELECT a*100000000 FROM (SELECT -1/3 a) d";
    (* an [ORDER BY] without [LIMIT] does not prevent the merge *)
    case "order" (outer (order_by third_m1 [o_by (col y) Asc])) [["-33333333.3000"]]
      "SELECT a*100000000 FROM (SELECT y/3 a FROM t WHERE y = -1 ORDER BY y) d";
    (* the derived table of a merged derived table is materialized *)
    case "nested" (outer (select_where [as_ (col a) a] [from_query avg_y] c_true)) [["-33330000.0000"]]
      "SELECT a*100000000 FROM (SELECT a FROM (SELECT AVG(y) a FROM t) d0) d";
    (* the digits held become the scale: [-0.3333 / 7] *)
    case "digits" (select_where [as_ (fn "/" [col a; int 7]) c0] [from_query avg_y] c_true) [["-0.04761429"]]
      "SELECT a/7 FROM (SELECT AVG(y) a FROM t) d";
    (* ties away from zero: [1/20000] is [0.0001], [-1/20000] is [-0.0001], [3/20000] is [0.0002] *)
    case "ties"
      (select_where [as_ (col x) c0; as_ (big (col a)) c1]
         [from_query (order_limit (select_where [as_ (col x) x; as_ (fn "/" [col x; int 20000]) a] [from_table "u"] c_true)
                                  [] None (Some 9%N))] c_true)
      [["1"; "10000.0000"]; ["2"; "10000.0000"]; ["-1"; "-10000.0000"]; ["3"; "20000.0000"]]
      "SELECT x, a*100000000 FROM (SELECT x, x/20000 a FROM u LIMIT 9) d";
    (* a common table expression which is merged, and one which is materialized and read twice *)
    case "cte_merged" (with_ "c" third_m1 (select_where [as_ (big (col a)) c0] [from_table "c"] c_true))
      [["-33333333.3000"]]
      "WITH c AS (SELECT y/3 a FROM t WHERE y = -1) SELECT a*100000000 FROM c";
    case "cte_twice"
      (with_ "c" avg_y (select_where [as_ (big (col a1)) c0; as_ (big (col a2)) c1]
                                     [from_as (table "c") [(a, a1)]; from_as (table "c") [(a, a2)]] c_true))
      [["-33330000.0000"; "-33330000.0000"]]
      "WITH c AS (SELECT AVG(y) a FROM t) SELECT c1.a*100000000, c2.a*100000000 FROM c c1, c c2";
    (* a recursive common table expression is materialized *)
    case "recursive"
      (with_rec Set_All "c" (select_where [as_ third a; as_ (int 1) n] [from_table "t"] is_m1)
         (select_where [as_ (col a) a; as_ (fn "+" [col n; int 1]) n] [from_table "c"] (pred "<" [col n; int 2]))
         (select_where [as_ (big (col a)) c0; as_ (col n) c1] [from_table "c"] c_true))
      [["-33330000.0000"; "1"]; ["-33330000.0000"; "2"]]
      "WITH RECURSIVE c(a, n) AS (SELECT y/3, 1 FROM t WHERE y = -1 UNION ALL SELECT a, n+1 FROM c WHERE n < 2) SELECT a*100000000, n FROM c";
    (* a subquery of the select list which is constant for the execution does not prevent the merge *)
    case "const_subquery"
      (outer (select_where [as_ third a; as_ (e_sub (select_where [as_ (agg "max" (col x)) c0] [from_table "u"] c_true)) b]
                           [from_table "t"] is_m1))
      [["-33333333.3000"]]
      "SELECT a*100000000 FROM (SELECT y/3 a, (SELECT MAX(x) FROM u) b FROM t WHERE y = -1) d";
    (* a scalar subquery: a set operation is stored, a block with a [LIMIT] is not *)
    case "scalar_set"
      (select_where [as_ (big (e_sub (order_limit (set_op_ Union Set_All (select_where [as_ third c0] [from_table "t"] is_m1)
                                                                       (select_where [as_ (int 7) c0] [] c_true))
                                                    [o_by (col c0) Asc] None (Some 1%N)))) c0] [] c_true)
      [["-33330000.0000"]]
      "SELECT (SELECT y/3 FROM t WHERE y = -1 UNION ALL SELECT 7 ORDER BY 1 LIMIT 1)*100000000";
    case "scalar_limit"
      (select_where [as_ (big (e_sub (order_limit (select_where [as_ third c0] [from_table "t"] is_m1)
                                                    [o_by (col c0) Asc] None (Some 1%N)))) c0] [] c_true)
      [["-33333333.3000"]]
      "SELECT (SELECT y/3 FROM t WHERE y = -1 ORDER BY 1 LIMIT 1)*100000000" ].

(** The cases where the two servers differ: their rules of the merge *)
Definition dependent_subquery :=
  outer (select_where [as_ third a;
                       as_ (e_sub (select_where [as_ (agg "max" (col x)) c0] [from_table "u"] (pred ">" [col x; col y]))) b]
                      [from_table "t"] is_m1).
Definition dependent_sql := "SELECT a*100000000 FROM (SELECT y/3 a, (SELECT MAX(x) FROM u WHERE x > y) b FROM t WHERE y = -1) d".
Definition order_subquery :=
  outer (order_by third_m1 [o_by (e_sub (select_where [as_ (agg "max" (col x)) c0] [from_table "u"] c_true)) Asc]).
Definition order_sql := "SELECT a*100000000 FROM (SELECT y/3 a FROM t WHERE y = -1 ORDER BY (SELECT MAX(x) FROM u)) d".

(** MySQL: an item of the select list with a subquery which reads [y] prevents the merge; a subquery in
    [ORDER BY] does not *)
Definition mysql_cases : list spec_case :=
  [ case "dependent_subquery" dependent_subquery [["-33330000.0000"]] dependent_sql;
    case "order_subquery" order_subquery [["-33333333.3000"]] order_sql ].

(** MariaDB: the converse *)
Definition maria_cases : list spec_case :=
  [ case "dependent_subquery" dependent_subquery [["-33333333.3000"]] dependent_sql;
    case "order_subquery" order_subquery [["-33330000.0000"]] order_sql ].

Example materialize_mysql : failures MySQL (common ++ mysql_cases) = [].
Proof. check. Qed.

Example materialize_mariadb : failures MariaDB (common ++ maria_cases) = [].
Proof. check. Qed.

(** TiDB 8.5.4, run on 2026-12-03 on the same tables. Its plans have no temporary table for a derived
    table or a common table expression: it rounds a [DECIMAL] to its scale where an operation which
    removes duplicates ([DISTINCT], [UNION], [EXCEPT]) produces the rows a query reads, and keeps the
    value where MySQL and MariaDB round a grouped block, a [HAVING], a [LIMIT], a window, a block without
    a table and a recursive common table expression ([tmp_dedup]). Re-run on TiDB v8.5.3 on 2026-12-18
    with the same SQL (the cases [mat_*] of [tools/spec/tidb/probes_v8.5.3.sql]): the same texts. TiDB's
    [AVG(y)] holds its scale only ([SELECT AVG(y)*100000000 FROM t] is [-33330000.0000]), a rule of its
    [AVG] and not of temporary tables (the case [aggregate]). *)
Notation big30 e := (fn "*" [e; int 1000000000000000000000000000000]).
(** [y * 0.0000000000000003 * 0.000000000000005]: a product of scale 30 (16 + 15 places, capped at
    [DECIMAL_MAX_SCALE]) which holds 31 places: [-0.0000000000000000000000000000015] for [y = -1] *)
Definition prod := fn "*" [fn "*" [col y; cst (VD 3 16)]; cst (VD 5 15)].
Definition prod_m1 := select_where [as_ prod a] [from_table "t"] is_m1.
Definition outer30 (q : squery) := select_where [as_ (big30 (col a)) c0] [from_query q] c_true.
Definition m15 := "-1.500000000000000000000000000000".
Definition m2 := "-2.000000000000000000000000000000".
Definition z30 := "0.000000000000000000000000000000".

Definition tidb_cases : list spec_case :=
  [ case "aggregate" (outer avg_y) [["-33330000.0000"]] "SELECT a*100000000 FROM (SELECT AVG(y) a FROM t) d";
    case "merged" (outer third_m1) [["-33333333.3000"]]
      "SELECT a*100000000 FROM (SELECT y/3 a FROM t WHERE y = -1) d";
    case "distinct" (outer (select_distinct [as_ third a] [from_table "t"] is_m1)) [["-33330000.0000"]]
      "SELECT a*100000000 FROM (SELECT DISTINCT y/3 a FROM t WHERE y = -1) d";
    case "distinct_limit" (outer (order_limit (select_distinct [as_ third a] [from_table "t"] is_m1) [] None (Some 5%N)))
      [["-33330000.0000"]]
      "SELECT a*100000000 FROM (SELECT DISTINCT y/3 a FROM t WHERE y = -1 LIMIT 5) d";
    case "limit" (outer (order_limit third_m1 [] None (Some 5%N))) [["-33333333.3000"]]
      "SELECT a*100000000 FROM (SELECT y/3 a FROM t WHERE y = -1 LIMIT 5) d";
    case "union" (outer (set_op_ Union Set_Distinct third_m1 (select_where [as_ (int 0) a] [] c_true)))
      [["-33330000.0000"]; ["0.0000"]]
      "SELECT a*100000000 FROM (SELECT y/3 a FROM t WHERE y = -1 UNION SELECT 0) d";
    case "except" (outer (set_op_ Diff Set_Distinct third_m1 (select_where [as_ (int 0) a] [] c_true)))
      [["-33330000.0000"]]
      "SELECT a*100000000 FROM (SELECT y/3 a FROM t WHERE y = -1 EXCEPT SELECT 0) d";
    (* two blocks of the same type: no conversion to the type of the column, the value is kept *)
    case "union_all_same" (outer (set_op_ Union Set_All third_m1 third_m1))
      [["-33333333.3000"]; ["-33333333.3000"]]
      "SELECT a*100000000 FROM (SELECT y/3 a FROM t WHERE y = -1 UNION ALL SELECT y/3 FROM t WHERE y = -1) d";
    case "window"
      (select_where [as_ (big (col a)) c0; as_ (col r) c1]
                    [from_query (window third_m1 [w_as w_row_number [] [] r])] c_true)
      [["-33333333.3000"; "1"]]
      "SELECT a*100000000, r FROM (SELECT y/3 a, ROW_NUMBER() OVER () r FROM t WHERE y = -1) d";
    case "group_by" (outer (select_group [as_ third a] [from_table "t"] is_m1 [col y] c_true)) [["-33333333.3000"]]
      "SELECT a*100000000 FROM (SELECT y/3 a FROM t WHERE y = -1 GROUP BY y) d";
    case "having" (outer (select_full Set_All (s_list [as_ third a]) [from_table "t"] is_m1 g_fine (pred "<" [third; int 0])))
      [["-33333333.3000"]]
      "SELECT a*100000000 FROM (SELECT y/3 a FROM t WHERE y = -1 HAVING a < 0) d";
    case "literal" (outer (select_where [as_ (fn "/" [int (-1); int 3]) a] [] c_true)) [["-33333333.3000"]]
      "SELECT a*100000000 FROM (SELECT -1/3 a) d";
    case "order" (outer (order_by third_m1 [o_by (col y) Asc])) [["-33333333.3000"]]
      "SELECT a*100000000 FROM (SELECT y/3 a FROM t WHERE y = -1 ORDER BY y) d";
    case "ties"
      (select_where [as_ (col x) c0; as_ (big (col a)) c1]
         [from_query (order_limit (select_where [as_ (col x) x; as_ (fn "/" [col x; int 20000]) a] [from_table "u"] c_true)
                                  [] None (Some 9%N))] c_true)
      [["1"; "5000.0000"]; ["2"; "10000.0000"]; ["-1"; "-5000.0000"]; ["3"; "15000.0000"]]
      "SELECT x, a*100000000 FROM (SELECT x, x/20000 a FROM u LIMIT 9) d";
    case "cte_merged" (with_ "c" third_m1 (select_where [as_ (big (col a)) c0] [from_table "c"] c_true))
      [["-33333333.3000"]]
      "WITH c AS (SELECT y/3 a FROM t WHERE y = -1) SELECT a*100000000 FROM c";
    case "cte_distinct"
      (with_ "c" (select_distinct [as_ third a] [from_table "t"] is_m1) (select_where [as_ (big (col a)) c0] [from_table "c"] c_true))
      [["-33330000.0000"]]
      "WITH c AS (SELECT DISTINCT y/3 a FROM t WHERE y = -1) SELECT a*100000000 FROM c";
    case "recursive"
      (with_rec Set_All "c" (select_where [as_ third a; as_ (int 1) n] [from_table "t"] is_m1)
         (select_where [as_ (col a) a; as_ (fn "+" [col n; int 1]) n] [from_table "c"] (pred "<" [col n; int 2]))
         (select_where [as_ (big (col a)) c0; as_ (col n) c1] [from_table "c"] c_true))
      [["-33333333.3000"; "1"]; ["-33333333.3000"; "2"]]
      "WITH RECURSIVE c(a, n) AS (SELECT y/3, 1 FROM t WHERE y = -1 UNION ALL SELECT a, n+1 FROM c WHERE n < 2) SELECT a*100000000, n FROM c";
    case "recursive_distinct"
      (with_rec Set_Distinct "c" (select_where [as_ third a; as_ (int 1) n] [from_table "t"] is_m1)
         (select_where [as_ (col a) a; as_ (fn "+" [col n; int 1]) n] [from_table "c"] (pred "<" [col n; int 2]))
         (select_where [as_ (big (col a)) c0; as_ (col n) c1] [from_table "c"] c_true))
      [["-33333333.3000"; "1"]; ["-33333333.3000"; "2"]]
      "WITH RECURSIVE c(a, n) AS (SELECT y/3, 1 FROM t WHERE y = -1 UNION SELECT a, n+1 FROM c WHERE n < 2) SELECT a*100000000, n FROM c";
    case "const_subquery"
      (outer (select_where [as_ third a; as_ (e_sub (select_where [as_ (agg "max" (col x)) c0] [from_table "u"] c_true)) b]
                           [from_table "t"] is_m1))
      [["-33333333.3000"]]
      "SELECT a*100000000 FROM (SELECT y/3 a, (SELECT MAX(x) FROM u) b FROM t WHERE y = -1) d";
    case "dependent_subquery" dependent_subquery [["-33333333.3000"]] dependent_sql;
    case "order_subquery" order_subquery [["-33333333.3000"]] order_sql;
    (* scalar subqueries: one whose row [DISTINCT] or [UNION] produces is rounded, one under a [LIMIT] is not *)
    case "scalar_distinct"
      (select_where [as_ (big (e_sub (select_distinct [as_ third c0] [from_table "t"] is_m1))) c0] [] c_true)
      [["-33330000.0000"]]
      "SELECT (SELECT DISTINCT y/3 FROM t WHERE y = -1)*100000000";
    case "scalar_union"
      (select_where [as_ (big (e_sub (order_limit (set_op_ Union Set_Distinct (select_where [as_ third c0] [from_table "t"] is_m1)
                                                                       (select_where [as_ (int 7) c0] [] c_true))
                                                    [o_by (col c0) Asc] None (Some 1%N)))) c0] [] c_true)
      [["-33330000.0000"]]
      "SELECT (SELECT y/3 FROM t WHERE y = -1 UNION SELECT 7 ORDER BY 1 LIMIT 1)*100000000";
    case "scalar_limit"
      (select_where [as_ (big (e_sub (order_limit (select_where [as_ third c0] [from_table "t"] is_m1)
                                                    [o_by (col c0) Asc] None (Some 1%N)))) c0] [] c_true)
      [["-33333333.3000"]]
      "SELECT (SELECT y/3 FROM t WHERE y = -1 ORDER BY 1 LIMIT 1)*100000000";
    (* a product of decimal literals with 31 places: the same rule *)
    case "product" (outer30 prod_m1) [[m15]]
      "SELECT a*1000000000000000000000000000000 FROM (SELECT y*0.0000000000000003*0.000000000000005 a FROM t WHERE y = -1) d";
    case "product_distinct" (outer30 (select_distinct [as_ prod a] [from_table "t"] is_m1)) [[m2]]
      "SELECT a*1000000000000000000000000000000 FROM (SELECT DISTINCT y*0.0000000000000003*0.000000000000005 a FROM t WHERE y = -1) d";
    case "product_limit" (outer30 (order_limit prod_m1 [] None (Some 5%N))) [[m15]]
      "SELECT a*1000000000000000000000000000000 FROM (SELECT y*0.0000000000000003*0.000000000000005 a FROM t WHERE y = -1 LIMIT 5) d";
    case "product_group" (outer30 (select_group [as_ prod a] [from_table "t"] is_m1 [col y] c_true)) [[m15]]
      "SELECT a*1000000000000000000000000000000 FROM (SELECT y*0.0000000000000003*0.000000000000005 a FROM t WHERE y = -1 GROUP BY y) d";
    (* the block of the product has the type of the column: no conversion, the value is kept *)
    case "product_union_all" (outer30 (set_op_ Union Set_All prod_m1 (select_where [as_ (int 0) a] [] c_true))) [[m15]; [z30]]
      "SELECT a*1000000000000000000000000000000 FROM (SELECT y*0.0000000000000003*0.000000000000005 a FROM t WHERE y = -1 UNION ALL SELECT 0) d";
    case "product_except" (outer30 (set_op_ Diff Set_Distinct prod_m1 (select_where [as_ (int 0) a] [] c_true))) [[m2]]
      "SELECT a*1000000000000000000000000000000 FROM (SELECT y*0.0000000000000003*0.000000000000005 a FROM t WHERE y = -1 EXCEPT SELECT 0) d";
    case "product_scalar_distinct"
      (select_where [as_ (big30 (e_sub (select_distinct [as_ prod c0] [from_table "t"] is_m1))) c0] [] c_true) [[m2]]
      "SELECT (SELECT DISTINCT y*0.0000000000000003*0.000000000000005 FROM t WHERE y = -1)*1000000000000000000000000000000" ].

Example materialize_tidb : failures TiDB tidb_cases = [].
Proof. check. Qed.

(** Not modelled in TiDB's record (recorded here, not tested):
    - a block of a [UNION ALL] whose type is not that of the column is converted to it (a [Cast] in the
      plan), which rounds: [SELECT a*100000000 FROM (SELECT y/3 a FROM t WHERE y = -1 UNION ALL SELECT
      0) d] is [-33330000.0000] (the column is [DECIMAL(20,6)], the block [y/3] is not),
      [SELECT 1/3 a UNION ALL SELECT 0.500000] stores [0.333333], [(SELECT y/3 FROM t WHERE y = -1 UNION
      ALL SELECT 7 ORDER BY 1 LIMIT 1)] is [-0.3333], and the product above under [UNION ALL SELECT y
      FROM t WHERE y = -1] is rounded; [SqlFull.v] has no widths of types to decide it;
    - a [DISTINCT] block under a [UNION ALL] is rounded ([(SELECT DISTINCT y/3 a FROM t WHERE y = -1)
      UNION ALL (SELECT y/3 FROM t WHERE y = -1)] gives [-0.3333] and [-0.333333333]): the model rounds
      where the rows of the query read are produced, not inside;
    - a [DISTINCT] that a key makes redundant is removed by the planner and does not round
      ([SELECT DISTINCT d/3 x, a FROM t GROUP BY a, d] with the primary key [a]);
    - [x IN (SELECT DISTINCT ...)] and [x IN (... UNION ...)] compare [x] with the rounded values of
      the sub-query (a semi join over a hash aggregation), as [INTERSECT] does (TB2 of SQLMRLab);
    - a [DECIMAL] holding more than 30 places has no key in TiDB: [UNION] keeps its duplicates
      ([SELECT y*0.0000000000000003*0.000000000000005 a FROM t WHERE y = 0 UNION SELECT 0] has three
      rows), [INTERSECT] fails with error 8029 [Bad Number]; MySQL 8.4 gives one row and [-0.0...02].
      On v8.5.3 and v8.5.4 (2026-12-18, the probes [nm_wide_union] and [nm_wide_intersect]) the [UNION]
      still has three rows, and [SELECT y*0.0000000000000003*0.000000000000005 a FROM t WHERE y = 0
      INTERSECT SELECT 0] gives its row twice instead of an error. *)

(** PostgreSQL's [numeric] keeps its digits in a temporary table: [tmp_store] is the identity there, and
    the aggregate read through a derived table is the aggregate itself *)
Definition pg_rows (q : squery) := map (map show_cell) (run_rows PostgreSQL (case "" q [] "") 1).
Example materialize_postgresql :
  pg_rows (outer avg_y) = pg_rows (select_where [as_ (big (agg "avg" (col y))) c0] [from_table "t"] c_true).
Proof. check. Qed.

(** Not modelled (recorded here, not tested):
    - [SELECT a FROM (SELECT AVG(y) a FROM t) d WHERE a = -0.3333]: no row in MySQL 8.4, which pushes the
      condition into the derived table ([derived_condition_pushdown]) and compares the value before it
      is stored, and [-0.3333] in MariaDB, as here; with [derived_condition_pushdown=off] MySQL returns
      [-0.3333] too.
    - the rows of a set operation are compared, for [UNION], [INTERSECT], [EXCEPT], as they are stored:
      [SELECT 1/3 UNION SELECT 0.3333] is one row on both servers, two rows here.
    - a scalar subquery with [DISTINCT] over a table without an index is stored by MySQL 8.4 and MariaDB:
      [SELECT (SELECT DISTINCT y/3 FROM t WHERE y = -1)*100000000] is [-33330000.0000] on both, here
      [-33333333.3000]; with a lookup by a primary key it is not stored;
    - a grouped query which aggregates through a temporary table (no index for the [GROUP BY]) stores its
      aggregates: [SELECT g, SUM(y/3) FROM v GROUP BY g] over three rows [(1, -1)] is [-0.9999] without an
      index on [g] and [-1.0000] with one, on both servers. *)
