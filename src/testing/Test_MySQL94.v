(** * MySQL 9.4 ([MySQL94] of Versions.v, the record [MySQL_9_4] of MySQL.v)

    Every expected text is the output of the Docker image [mysql:9.4.0] (and, where the case says so, of
    [mysql:8.4.13] for the record [MySQL] of 8.4), recorded on 2026-12-18 by the probes of
    [tools/spec/mysql94/] ([results/]). The difference of value between 8.4 and 9.4 which the model has: from 9.3
    the decimal result of an arithmetic operator is rounded to its scale wherever it is used
    ([my_round_dec_vs], [Item_func_numhybrid::val_decimal] of [sql/item_func.cc] at [mysql-9.4.0]), where 8.4 keeps the
    digits of the long division until the value is displayed. *)
Require Import List String ZArith NArith.

Require Import Bool3 FlatData ListFacts OrderedSet
        FiniteSet FiniteBag FiniteCollection Tree Formula SqlFull.

Require Import Values TuplesImpl GenericInstance SqlSyntax SqlFullSyntax
        Dialects ValueKit MySQL Versions SpecRunner Test_Materialize.

Import Tuple.
Import ListNotations.
Open Scope string_scope.

Ltac check := vm_compute; reflexivity.

Notation c0 := (Attr_Z "c0").
Notation c1 := (Attr_Z "c1").
Notation y := (Attr_Z "y").

Definition run (d : vsem) (q : squery) :=
  eval_query_list ORN (dialect_of d) (_basesort _ init_db) (_instance _ init_db) (to_dialect d q).

(** the text of [CAST(e AS CHAR)] in a query without a table *)
Definition text (d : vsem) (e : sexpr) : string :=
  match run d (select_where [as_ (fn "cast_string" [e]) c0] [] c_true) with
  | t :: nil => show_value (dot (TD d) t (out_attr 0))
  | _ => "?"
  end.

(** [SELECT 1 WHERE p] has a row *)
Definition holds (d : vsem) (p : scond) : bool :=
  Nat.eqb (List.length (run d (select_where [as_ (int 1) c0] [] p))) 1.

Definition dbl (n : Z) := cst (VFl false n 0).
Definition q (a b : Z) := fn "/" [int a; int b].
Definition d4 (n : Z) := cst (VD n 4).

(** ** The version string *)
Example version_94 : text MySQL94 (fn "version" []) = "9.4.0". Proof. check. Qed.

(** ** The rounding of decimal results (MySQL 9.3 and later)

    [SELECT 1/3*3, 1/3+1/3+1/3, (1/7)*7, 2/3*3]: [1.0000 1.0000 1.0000 2.0000] on 8.4.13, [0.9999 0.9999 1.0003
    2.0001] on 9.4.0. *)
Example times_94 :
  map (text MySQL94) [fn "*" [q 1 3; int 3]; fn "+" [fn "+" [q 1 3; q 1 3]; q 1 3]; fn "*" [q 1 7; int 7];
                      fn "*" [q 2 3; int 3]]
  = ["0.9999"; "0.9999"; "1.0003"; "2.0001"].
Proof. check. Qed.
Example times_84 :
  map (text MySQL84) [fn "*" [q 1 3; int 3]; fn "+" [fn "+" [q 1 3; q 1 3]; q 1 3]; fn "*" [q 1 7; int 7];
                      fn "*" [q 2 3; int 3]]
  = ["1.0000"; "1.0000"; "1.0000"; "2.0000"].
Proof. check. Qed.

(** [SELECT 1/7/3, 1/3 * 1.000000000, -(1/3)*3, ABS(1/3)*3, MOD(1, 1/3)]: [0.04761905 0.3333333330000 -1.0000 1.0000
    0.0000] on 8.4.13, [0.04763333 0.3333000000000 -0.9999 0.9999 0.0001] on 9.4.0 *)
Definition chain := [fn "/" [q 1 7; int 3]; fn "*" [q 1 3; cst (VD 1000000000 9)]; fn "*" [fn "opp" [q 1 3]; int 3];
                     fn "*" [fn "abs" [q 1 3]; int 3]; fn "mod" [int 1; q 1 3]].
Example chain_94 : map (text MySQL94) chain = ["0.04763333"; "0.3333000000000"; "-0.9999"; "0.9999"; "0.0001"].
Proof. check. Qed.
(** The record of 8.4 gives [0.000000001] for [MOD(1, 1/3)], where 8.4.13 displays [0.0000]: its [MOD] of decimals
    does not keep the scale of the operands (docs/OPEN_ISSUES.md, I12); 9.4 hides it, the operand being rounded. *)
Example chain_84 : map (text MySQL84) chain = ["0.04761905"; "0.3333333330000"; "-1.0000"; "1.0000"; "0.000000001"].
Proof. check. Qed.

(** a conversion to a double: [SELECT 1/7 * 1e0, 2/3 * 1e0] is [0.142857142 0.666666666] on 8.4.13 and
    [0.1429 0.6667] on 9.4.0 *)
Example double_94 : map (text MySQL94) [fn "*" [q 1 7; dbl 1]; fn "*" [q 2 3; dbl 1]] = ["0.1429"; "0.6667"].
Proof. check. Qed.
Example double_84 : map (text MySQL84) [fn "*" [q 1 7; dbl 1]; fn "*" [q 2 3; dbl 1]] = ["0.142857142"; "0.666666666"].
Proof. check. Qed.

(** a comparison: [1/7 = 0.1429] is 0 on 8.4.13 and 1 on 9.4.0; [1/3 IN (0.3333)] too *)
Example compare_94 : (holds MySQL94 (pred "=" [q 1 7; d4 1429]), holds MySQL94 (pred "=" [q 1 3; d4 3333])) = (true, true).
Proof. check. Qed.
Example compare_84 : (holds MySQL84 (pred "=" [q 1 7; d4 1429]), holds MySQL84 (pred "=" [q 1 3; d4 3333])) = (false, false).
Proof. check. Qed.

(** [AVG] is not an operator of arithmetic: its value keeps its digits in 9.4 as in 8.4, and a product of it is
    rounded to the scale of the product. [SELECT AVG(y)*100000000 FROM t] is [-33333333.3000] on both. *)
Example avg_both :
  map (fun d => failures d [Test_Materialize.case "aggregate_direct"
                              (select_where [as_ (big (agg "avg" (col y))) c0] [from_table "t"] c_true)
                              [["-33333333.3000"]] "SELECT AVG(y)*100000000 FROM t"]) [MySQL84; MySQL94] = [[]; []].
Proof. check. Qed.

(** ** The cases of Test_Materialize.v on 9.4.0

    The rounding of 9.3 makes the merge of a derived table invisible for [/]: every case of a quotient which 8.4.13
    keeps with its 9 digits (a merged derived table or common table expression, a subquery with [ORDER BY] and
    [LIMIT]) shows the rounded value [-0.3333] on 9.4.0, as a materialized one does; [1/3] stored in a column of
    scale 6 is [0.333300]. The other cases give the texts of 8.4.13. *)
Definition rounded94 : list string :=
  ["merged"; "order"; "cte_merged"; "const_subquery"; "scalar_limit"; "order_subquery"].

Definition on94 (c : spec_case) : spec_case :=
  if existsb (String.eqb (sc_id c)) rounded94 then
    mk_spec_case (sc_id c) (sc_ordered c) (sc_tables c) (sc_query c) [["-33330000.0000"]] (sc_sql c)
                 (sc_limit c) (sc_error c) (sc_dialect c)
  else if String.eqb (sc_id c) "union_scale" then
    mk_spec_case (sc_id c) (sc_ordered c) (sc_tables c) (sc_query c) [["33330000.000000"]; ["50000000.000000"]]
                 (sc_sql c) (sc_limit c) (sc_error c) (sc_dialect c)
  else c.

Example materialize_94 : failures MySQL94 (map on94 (common ++ mysql_cases)) = [].
Proof. check. Qed.

(** and the record of 8.4 does not give the texts of 9.4.0 *)
Example materialize_84_differs :
  failures MySQL84 (map on94 (common ++ mysql_cases))
  = ["merged"; "union_scale"; "order"; "cte_merged"; "const_subquery"; "scalar_limit"; "order_subquery"].
Proof. check. Qed.

(** ** [WITH ROLLUP] on no row

    The grand total row: [SELECT y, COUNT( * ) FROM t WHERE y < -5 GROUP BY y WITH ROLLUP] is [NULL 0] on 9.4.0
    ([AggregateIterator::Read] of [sql/iterators/composite_iterators.cc] at [mysql-9.4.0], lines 270-279, first in
    [mysql-9.1.0]); 8.4.13 returns no row (docs/OPEN_ISSUES.md, I12). *)
Example rollup_empty_94 :
  failures MySQL94 [Test_Materialize.case "rollup_empty"
                      (select_full Set_All (s_list [as_ (col y) c0; as_ count_star c1]) [from_table "t"]
                                   (pred "<" [col y; int (-5)]) (g_rollup [col y]) c_true)
                      [["NULL"; "0"]] "SELECT y, COUNT(*) FROM t WHERE y < -5 GROUP BY y WITH ROLLUP"] = [].
Proof. check. Qed.

(** ** Constructs: those of 8.4 *)
Definition accepts (d : vsem) (q : squery) : bool := accepted_by (dialect_of d) (vs_supports d) (to_dialect d q).

Example same_features : forall f, vs_supports MySQL94 f = vs_supports MySQL84 f.
Proof. destruct f; vm_compute; reflexivity. Qed.
