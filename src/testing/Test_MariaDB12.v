(************************************************************************************)
(**                                                                                 *)
(**                 The Extension of SQLFormalSemantics Library                     *)
(**                                                                                 *)
(**   Tests of the MariaDB record against MariaDB Community Server 12.0.2, the      *)
(**   release of the ValScope paper.                                                *)
(**                                                                                 *)
(************************************************************************************)

(** Each case names the probe of [tools/spec/dialect_probes/mariadb-12.0.2/probes.txt] whose output, recorded
    in [results.txt] of the same folder on the Docker image [mariadb:12.0.2], gives the expected result. *)

Require Import List String ZArith NArith.

Require Import Bool3 FlatData ListFacts OrderedSet
        FiniteSet FiniteBag FiniteCollection Tree Formula SqlFull.

Require Import Values TuplesImpl GenericInstance SqlSyntax SqlFullSyntax
        Dialects ValueKit PostgreSQL MySQL MariaDB Versions SpecRunner.

Import Tuple.
Import ListNotations.
Open Scope string_scope.

Ltac check := vm_compute; reflexivity.

Notation c0 := (Attr_Z "c0").
Notation c1 := (Attr_Z "c1").
Notation v1 := (Attr_Z "v1").
Notation v2 := (Attr_Z "v2").

Definition run (d : vsem) (q : squery) :=
  eval_query_list ORN (dialect_of d) (_basesort _ init_db) (_instance _ init_db) (to_dialect d q).

Definition text (d : vsem) (e : sexpr) : string :=
  match run d (select_where [as_ (fn "cast_string" [e]) c0] [] c_true) with
  | t :: nil => show_value (dot (TD d) t (out_attr 0))
  | _ => "?"
  end.

Definition accepts_q (d : vsem) (q : squery) : bool := accepted_by (dialect_of d) (vs_supports d) (to_dialect d q).
Definition accepts (d : vsem) (e : sexpr) : bool := accepts_q d (select_where [as_ e c0] [] c_true).

Definition tt := from_as (values_ [c0; c1] [[int 1; int 2]]) [(c0, v1); (c1, v2)].

(** [c_filter]: no [FILTER (WHERE ...)] before MariaDB 13.2 *)
Definition q_filter := select_where [as_ (agg_filter "count" (col v1) (pred ">" [col v1; int 0])) c0] [tt] c_true.
Example m12_filter : map (fun d => accepts_q d q_filter) [PostgreSQL; MySQL; MariaDB; MariaDB12_0] = [true; false; false; false].
Proof. check. Qed.

(** [c_range_keys], [c_range_no_order], [c_range_offset_keys]: a [RANGE] frame bounded by [CURRENT ROW] needs no
    single sort key; one with an offset does *)
Definition win (f : swfun TNull relname) (lo : list (sorder TNull relname)) :=
  window (select_full Set_All (s_list [as_ (col v1) c0]) [tt] c_true g_fine c_true) [w_as f [] lo (Attr_Z "w")].
Definition two_keys := [o_by (col v1) Asc; o_by (col v2) Asc].
Example m12_range_keys :
  (accepts_q MariaDB (win (w_agg "sum" (col v1) (Frame_Range Unbounded_Preceding Current_Row)) two_keys),
   accepts_q MariaDB (win (w_agg "count" (col v1) (Frame_Range Current_Row Current_Row)) []),
   accepts_q MariaDB (win (w_agg "sum" (col v1) (Frame_Range (Preceding 1) Current_Row)) two_keys))
  = (true, true, false).
Proof. check. Qed.

(** [c_json_arrow], [f_any_value], [f_regexp_like]: names of MySQL which MariaDB 12.0.2 does not have *)
Example m12_absent_names :
  (map (accepts MySQL) [fn "->" [str "{}"; str "$.a"]; fn "->>" [str "{}"; str "$.a"];
                        fn "any_value" [int 1]; fn "regexp_like" [str "a"; str "a"]],
   map (accepts MariaDB) [fn "->" [str "{}"; str "$.a"]; fn "->>" [str "{}"; str "$.a"];
                          fn "any_value" [int 1]; fn "regexp_like" [str "a"; str "a"]],
   accepts MariaDB (fn "json_extract" [str "{}"; str "$.a"]))
  = ([true; true; true; true], [false; false; false; false], true).
Proof. check. Qed.

(** [s_version] *)
Example m12_version : text MariaDB (fn "version" []) = "12.0.2-MariaDB-ubu2404".
Proof. check. Qed.

(** [v_div], [v_div_scale]: [div_precision_increment] = 4 *)
Example m12_div : (text MariaDB (fn "/" [int 7; int 2]), text MariaDB (fn "/" [int 1; int 0]),
                   text MariaDB (fn "/" [cst (VD 10 1); int 3])) = ("3.5000", "NULL", "0.33333").
Proof. check. Qed.

(** [v_round_scale]: at most 38 decimals ([DECIMAL_MAX_SCALE]), the quotient holding 9 digits *)
Example m12_round_scale :
  text MariaDB (fn "round" [fn "/" [int 1; int 3]; int 40]) = "0.33333333300000000000000000000000000000".
Proof. check. Qed.

(** [v_lpad_empty], [v_lpad_2arg] *)
Example m12_lpad : (text MariaDB (fn "lpad" [str "ab"; int 5; str ""]), text MariaDB (fn "rpad" [str "ab"; int 5; str ""]),
                    text MariaDB (fn "lpad" [str "ab"; int 4]))
                   = ("NULL", "NULL", "  ab").
Proof. check. Qed.

(** [v_pipes], [v_concat_null], [v_str2num] *)
Example m12_misc : (text MariaDB (fn "||" [str "a"; str "b"]), text MariaDB (fn "concat" [str "a"; cst NullZ]),
                    text MariaDB (fn "+" [str "12abc"; int 1]))
                   = ("0", "NULL", "13").
Proof. check. Qed.

(** [v_variance_dec], [v_variance_int]: the decimals of the argument plus 4 *)
Definition agg1 (d : vsem) (f : string) (t : squery) : list string :=
  map (fun t => show_value (dot (TD d) t (out_attr 0)))
      (run d (select_where [as_ (fn "cast_string" [agg f (col c0)]) c0] [from_as t [(c0, c0)]] c_true)).
Example m12_variance :
  (agg1 MariaDB "variance" (values_ [c0] [[cst (VD 15 1)]; [cst (VD 25 1)]]),
   agg1 MariaDB "stddev" (values_ [c0] [[cst (VD 15 1)]; [cst (VD 25 1)]]),
   agg1 MariaDB "var_samp" (values_ [c0] [[cst (VD 15 1)]; [cst (VD 25 1)]]),
   agg1 MariaDB "variance" (values_ [c0] [[int 1]; [int 2]]))
  = (["0.25000"], ["0.50000"], ["0.50000"], ["0.2500"]).
Proof. check. Qed.
