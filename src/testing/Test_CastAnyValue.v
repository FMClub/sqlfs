(************************************************************************************)
(**                                                                                 *)
(**   Two deviations of the MySQL family fixed on 2026-12-18: [CAST (s AS SIGNED)]   *)
(**   and [CAST (s AS UNSIGNED)] of a string read its integer prefix (no rounding), *)
(**   and [ANY_VALUE (x)] over a group is a value of the group (not NULL). Each      *)
(**   expected text was given by MySQL 8.4.13, MariaDB 13.0.2 and TiDB v8.5.8 for    *)
(**   the query in the comment (probes of 2026-12-18; also                          *)
(**   [tools/spec/probes/percona-8.0.43/out-*.txt], labels [cast_int] and           *)
(**   [bare_col_any_value], on Percona 8.0.43-34, MySQL 8.0.43 and 8.4.7).          *)
(**                                                                                 *)
(************************************************************************************)
Require Import List String ZArith NArith.

Require Import Bool3 FlatData ListFacts OrderedSet
        FiniteSet FiniteBag FiniteCollection Tree Formula SqlFull.

Require Import Values TuplesImpl GenericInstance SqlSyntax SqlFullSyntax
        Dialects ValueKit MySQL MariaDB TiDB Percona Versions SpecRunner.

Import Tuple.
Import ListNotations.
Open Scope string_scope.

Ltac check := vm_compute; reflexivity.

Notation c0 := (Attr_Z "c0").
Notation c1 := (Attr_Z "c1").
Notation c2 := (Attr_Z "c2").

Definition run (d : vsem) (q : squery) :=
  eval_query_list ORN (dialect_of d) (_basesort _ init_db) (_instance _ init_db) (to_dialect d q).

(** the text of the value of [e], as the dialect prints it *)
Definition text (d : vsem) (e : sexpr) : string :=
  match run d (select_where [as_ e c0] [] c_true) with
  | t :: nil => show_value (dot (TD d) t (out_attr 0))
  | _ => "?"
  end.

(** the texts on MySQL 8.4, MariaDB and TiDB *)
Definition texts (e : sexpr) : list string := [text MySQL84 e; text MariaDB e; text TiDB e].

Definition signed (s : string) := fn "cast_int" [str s].
Definition unsigned (s : string) := fn "cast_unsigned" [str s].

(** * [CAST (s AS SIGNED)], [CONVERT (s, SIGNED)]: the integer prefix of the string, truncated *)

(** [CAST('3.7' AS SIGNED)]: 3 (warning 1292, "Truncated incorrect INTEGER value: '3.7'") *)
Example cast_str_37 : texts (signed "3.7") = ["3"; "3"; "3"]. Proof. check. Qed.
(** [CAST('-3.7' AS SIGNED)]: -3 *)
Example cast_str_m37 : texts (signed "-3.7") = ["-3"; "-3"; "-3"]. Proof. check. Qed.
(** [CAST('3.7' AS UNSIGNED)]: 3 *)
Example cast_str_37_u : texts (unsigned "3.7") = ["3"; "3"; "3"]. Proof. check. Qed.
(** [CAST('-3.7' AS UNSIGNED)]: 18446744073709551613 *)
Example cast_str_m37_u : texts (unsigned "-3.7") = ["18446744073709551613"; "18446744073709551613"; "18446744073709551613"].
Proof. check. Qed.
(** [CAST(3.7 AS SIGNED)], [CAST(-3.5 AS SIGNED)]: a number is rounded, 4 and -4 *)
Example cast_num_37 : texts (fn "cast_int" [cst (VD 37 1)]) = ["4"; "4"; "4"]. Proof. check. Qed.
Example cast_num_m35 : texts (fn "cast_int" [cst (VD (-35) 1)]) = ["-4"; "-4"; "-4"]. Proof. check. Qed.
(** [CAST('1e2' AS SIGNED)], [CAST('3.5e0' AS SIGNED)], [CAST('-0.5' AS SIGNED)], [CAST(' 3.9x' AS SIGNED)],
    [CAST('+3.7' AS SIGNED)], [CAST('00012.9' AS SIGNED)]: 1, 3, 0, 3, 3, 12 *)
Example cast_str_prefix :
  map (fun s => text MySQL84 (signed s)) ["1e2"; "3.5e0"; "-0.5"; " 3.9x"; "+3.7"; "00012.9"] = ["1"; "3"; "0"; "3"; "3"; "12"].
Proof. check. Qed.
(** [CAST('abc' AS SIGNED)], [CAST('' AS SIGNED)], [CAST('.5' AS SIGNED)], [CAST('- 3' AS SIGNED)],
    [CAST('0x10' AS SIGNED)], [CAST('-' AS SIGNED)]: 0 *)
Example cast_str_zero :
  map (fun s => text MySQL84 (signed s)) ["abc"; ""; ".5"; "- 3"; "0x10"; "-"] = ["0"; "0"; "0"; "0"; "0"; "0"].
Proof. check. Qed.
(** [CAST('\t5' AS SIGNED)] (a tab): 5 *)
Example cast_str_tab : texts (signed (String (Ascii.ascii_of_nat 9) "5")) = ["5"; "5"; "5"]. Proof. check. Qed.
(** beyond the range: [CAST('99999999999999999999' AS SIGNED)] is -1 (clamped to 2^64 - 1, which wraps),
    [CAST('-99999999999999999999' AS SIGNED)] and [CAST('9223372036854775808' AS SIGNED)] are
    -9223372036854775808, [CAST('-99999999999999999999' AS UNSIGNED)] is 9223372036854775808,
    [CAST('99999999999999999999' AS UNSIGNED)] is 18446744073709551615 *)
Example cast_str_range :
  [texts (signed "99999999999999999999"); texts (signed "-99999999999999999999"); texts (signed "9223372036854775808");
   texts (unsigned "-99999999999999999999"); texts (unsigned "99999999999999999999")] =
  [["-1"; "-1"; "-1"]; ["-9223372036854775808"; "-9223372036854775808"; "-9223372036854775808"];
   ["-9223372036854775808"; "-9223372036854775808"; "-9223372036854775808"];
   ["9223372036854775808"; "9223372036854775808"; "9223372036854775808"];
   ["18446744073709551615"; "18446744073709551615"; "18446744073709551615"]].
Proof. check. Qed.
(** a string used as a number is still read as a number, not truncated: ['3.7' + 0] is 3.7 *)
Example str_plus : texts (fn "+" [str "3.7"; int 0]) = ["3.7"; "3.7"; "3.7"]. Proof. check. Qed.

(** * [ANY_VALUE (x)] over a group: the value of the first row (the server's choice is unspecified) *)

Definition abt := values_ [c0; c1] [[int 1; str "x"]; [int 1; str "y"]; [int 2; cst NullZ]].

(** [SELECT a, ANY_VALUE(b), COUNT( * ) FROM (SELECT 1 a, 'x' b UNION ALL SELECT 1, 'y' UNION ALL SELECT 2, NULL) t
    GROUP BY a ORDER BY a]: [(1, 'x', 2), (2, NULL, 1)] on MySQL 8.4.13 and TiDB v8.5.8 *)
Definition any_rows (d : vsem) (c : scond) : list (list string) :=
  map (fun t => map (fun i => show_value (dot (TD d) t (out_attr i))) [0; 1; 2]%nat)
      (run d (select_full Set_All (s_list [as_ (col c0) c0; as_ (agg "any_value" (col c1)) c1; as_ count_star c2])
                          [from_as abt [(c0, c0); (c1, c1)]] c (g_by [col c0]) c_true)).
Example any_value_group : any_rows MySQL84 c_true = [["1"; "x"; "2"]; ["2"; "NULL"; "1"]]. Proof. check. Qed.
Example any_value_group_tidb : any_rows TiDB c_true = [["1"; "x"; "2"]; ["2"; "NULL"; "1"]]. Proof. check. Qed.
(** [SELECT ANY_VALUE(b), COUNT( * ) FROM (SELECT 1 a, 'x' b) t WHERE a > 5]: [(NULL, 0)] *)
Example any_value_empty :
  map (fun t => map (fun i => show_value (dot (TD MySQL84) t (out_attr i))) [0; 1]%nat)
      (run MySQL84 (select_full Set_All (s_list [as_ (agg "any_value" (col c1)) c0; as_ count_star c1])
                                [from_as abt [(c0, c0); (c1, c1)]] (pred ">" [col c0; int 5]) g_fine c_true))
  = [["NULL"; "0"]].
Proof. check. Qed.
(** [SELECT ANY_VALUE(5), ANY_VALUE(NULL), ANY_VALUE('a')]: the function is the identity *)
Example any_value_scalar : map (text MySQL84) [fn "any_value" [int 5]; fn "any_value" [cst NullZ]; fn "any_value" [str "a"]]
                           = ["5"; "NULL"; "a"].
Proof. check. Qed.

(** * Percona Server 8.0.43-34 ([tools/spec/probes/percona-8.0.43/out-ps80.txt])

    [cast_int]: [SELECT CAST('3.7' AS SIGNED), CAST(3.7 AS SIGNED), CAST(-3.5 AS SIGNED)] is [3 4 -4] *)
Example percona_cast_int :
  map (text Percona) [signed "3.7"; fn "cast_int" [cst (VD 37 1)]; fn "cast_int" [cst (VD (-35) 1)]] = ["3"; "4"; "-4"].
Proof. check. Qed.
(** [bare_col_any_value]: the first row of each group *)
Example percona_any_value : any_rows Percona c_true = [["1"; "x"; "2"]; ["2"; "NULL"; "1"]]. Proof. check. Qed.
