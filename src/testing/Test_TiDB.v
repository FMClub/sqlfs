(************************************************************************************)
(**                                                                                 *)
(**                 The Extension of SQLFormalSemantics Library                     *)
(**                                                                                 *)
(**   Tests of the TiDB dialect against TiDB v8.5.3, the release of the ValScope    *)
(**   paper: the probes of tools/spec/tidb/probes_v8.5.3.sql which the translator   *)
(**   of the conformance harness (sql2coq.py) does not read.                        *)
(**                                                                                 *)
(************************************************************************************)

(** Each case gives the SQL and the text which [pingcap/tidb:v8.5.3] returned on 2026-12-18 (default
    configuration, a session opened with [SET NAMES utf8mb4]; [tools/spec/tidb/results_v8.5.3.txt], the
    probe id is the name of the case). The other probes are checked by [tools/spec/tidb/check.sh], the
    temporary tables by [Test_Materialize.v] and the constructs by [Test_Versions.v]. *)

Require Import List String ZArith NArith.

Require Import Bool3 FlatData ListFacts OrderedSet
        FiniteSet FiniteBag FiniteCollection Tree Formula SqlFull.

Require Import Values TuplesImpl GenericInstance SqlSyntax SqlFullSyntax
        Dialects ValueKit MySQL TiDB Versions SpecRunner.

Import Tuple.
Import ListNotations.
Open Scope string_scope.

Ltac check := vm_compute; reflexivity.

Notation c0 := (Attr_Z "c0").
Notation c1 := (Attr_Z "c1").
Notation c2 := (Attr_Z "c2").
Notation c3 := (Attr_Z "c3").
Notation c4 := (Attr_Z "c4").
Notation c5 := (Attr_Z "c5").
Notation c6 := (Attr_Z "c6").
Notation a := (Attr_Z "a").

(** a query of one row and one column, without table *)
Definition one (e : sexpr) := select_where [as_ e c0] [] c_true.
Definition case1 (id : string) (e : sexpr) (expected : string) (sql : string) :=
  mk_case id false [] (one e) [[expected]] sql.
Definition coll (s n : string) := fn "collate" [str s; str n].
Definition eq_coll (x y n : string) := e_cond (pred "=" [str x; coll y n]).

(** * The collations of [utf8mb4] under the new collation framework (on by default:
      [new_collation_enabled] is [True]) *)
Definition collation_cases : list spec_case :=
  [ case1 "s_general_case" (eq_coll "a" "A" "utf8mb4_general_ci") "1" "SELECT 'a' = 'A' COLLATE utf8mb4_general_ci";
    case1 "s_general_pad" (eq_coll "a" "a " "utf8mb4_general_ci") "1" "SELECT 'a' = 'a ' COLLATE utf8mb4_general_ci";
    case1 "s_general_accent" (eq_coll "e" "é" "utf8mb4_general_ci") "1" "SELECT 'e' = 'é' COLLATE utf8mb4_general_ci";
    case1 "s_general_sharp_s" (eq_coll "ß" "s" "utf8mb4_general_ci") "1" "SELECT 'ß' = 's' COLLATE utf8mb4_general_ci";
    case1 "s_unicode_case" (eq_coll "a" "A" "utf8mb4_unicode_ci") "1" "SELECT 'a' = 'A' COLLATE utf8mb4_unicode_ci";
    case1 "s_unicode_pad" (eq_coll "a" "a " "utf8mb4_unicode_ci") "1" "SELECT 'a' = 'a ' COLLATE utf8mb4_unicode_ci";
    case1 "s_unicode_sharp_s" (eq_coll "ß" "ss" "utf8mb4_unicode_ci") "1" "SELECT 'ß' = 'ss' COLLATE utf8mb4_unicode_ci";
    case1 "s_0900_ai_case" (eq_coll "a" "A" "utf8mb4_0900_ai_ci") "1" "SELECT 'a' = 'A' COLLATE utf8mb4_0900_ai_ci";
    case1 "s_0900_ai_pad" (eq_coll "a" "a " "utf8mb4_0900_ai_ci") "0" "SELECT 'a' = 'a ' COLLATE utf8mb4_0900_ai_ci";
    case1 "s_0900_bin_pad" (eq_coll "a" "a " "utf8mb4_0900_bin") "0" "SELECT 'a' = 'a ' COLLATE utf8mb4_0900_bin";
    case1 "s_like_general" (e_cond (pred "like" [str "A"; coll "a" "utf8mb4_general_ci"])) "1"
      "SELECT 'A' LIKE 'a' COLLATE utf8mb4_general_ci";
    case1 "s_regexp_general" (e_cond (pred "regexp" [str "A"; coll "a" "utf8mb4_general_ci"])) "1"
      "SELECT 'A' REGEXP 'a' COLLATE utf8mb4_general_ci";
    (* the default collation, [utf8mb4_bin] with PAD SPACE *)
    case1 "s_case" (e_cond (pred "=" [str "a"; str "A"])) "0" "SELECT 'a' = 'A'";
    case1 "s_pad" (e_cond (pred "=" [str "a"; str "a "])) "1" "SELECT 'a' = 'a '";
    case1 "s_order_case" (e_cond (pred "<" [str "B"; str "a"])) "1" "SELECT 'B' < 'a'" ].

Example tidb_collations : failures TiDB collation_cases = [].
Proof. check. Qed.

(** * Values *)
Definition zeros (n : nat) (first : Z) : squery :=
  values_ [a] ([int first] :: map (fun _ => [int 0]) (seq 0 n)).
Definition avg_tie (first : Z) :=
  select_where [as_ (fn "*" [agg "avg" (col a); int 100000000]) c0] [from_query (zeros 31 first)] c_true.

Definition value_cases : list spec_case :=
  [ case1 "version" (fn "version" []) "8.0.11-TiDB-v8.5.3" "SELECT version()";
    mk_case "v_cast_int" false []
      (select_where [as_ (fn "cast_int" [str "3.7"]) c0; as_ (fn "cast_int" [cst (VD 37 1)]) c1;
                     as_ (fn "cast_int" [str "-3.7"]) c2; as_ (fn "cast_int" [str "3.7e1"]) c3;
                     as_ (fn "cast_int" [str " 12.9abc"]) c4; as_ (fn "cast_int" [str "-0.5"]) c5;
                     as_ (fn "cast_unsigned" [str "3.7"]) c6] [] c_true)
      [["3"; "4"; "-3"; "3"; "12"; "0"; "3"]]
      "SELECT CAST('3.7' AS SIGNED), CAST(3.7 AS SIGNED), CAST('-3.7' AS SIGNED), CAST('3.7e1' AS SIGNED), CAST(' 12.9abc' AS SIGNED), CAST('-0.5' AS SIGNED), CAST('3.7' AS UNSIGNED)";
    (* [AVG] holds its scale only, rounded half away from zero (MySQL 8.4.13: [3125000.0000]) *)
    mk_case "v_avg_tie" false [] (avg_tie 1) [["3130000.0000"]]
      "SELECT avg(a)*100000000 FROM (SELECT 1 a UNION ALL SELECT 0 ...)";
    mk_case "v_avg_tie_neg" false [] (avg_tie (-1)) [["-3130000.0000"]]
      "SELECT avg(a)*100000000 FROM (SELECT -1 a UNION ALL SELECT 0 ...)";
    mk_case "v_round_half" false []
      (select_where [as_ (fn "round" [cst (VD 25 1)]) c0; as_ (fn "round" [cst (VD (-25) 1)]) c1] [] c_true)
      [["3"; "-3"]] "SELECT round(2.5), round(-2.5)" ].

Example tidb_values : failures TiDB value_cases = [].
Proof. check. Qed.

(** MySQL 8.4.13 gives the same [CAST]s (run on [mysql:8.4] on 2026-12-18), and its [AVG] holds more
    digits than its scale *)
Example mysql_cast_avg :
  failures MySQL [ nth 1 value_cases (case1 "" (int 0) "" "");
                   mk_case "avg_tie" false [] (avg_tie 1) [["3125000.0000"]] "" ] = [].
Proof. check. Qed.
