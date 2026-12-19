(************************************************************************************)
(**                                                                                 *)
(**                 The Extension of SQLFormalSemantics Library                     *)
(**                                                                                 *)
(**                    The Percona Server for MySQL dialect                         *)
(**                                                                                 *)
(************************************************************************************)

Require Import List String Bool ZArith QArith Qcanon.

Require Import SqlFull Values Dialects ValueKit IEEE MySQL.

Import NullValues.
Open Scope string_scope.

(** * Percona Server for MySQL 8.0.43-34

    The release of the ValScope paper (OSDI 2026): [percona/percona-server] at the tag
    [Percona-Server-8.0.43-34] (commit [e2841f91], the revision which the server reports), built on
    [mysql/mysql-server] at [mysql-8.0.43] (commit [2d6d5e10]). Docker image
    [percona/percona-server:8.0.43].

    The diff of the two trees ([sql/], [sql-common/], [strings/], [include/]; 2026-12-18; the classification of
    every changed file is in [docs/closeouts/Percona.md]) finds one change to the result of a [SELECT]: the table
    function [PERCONA_SEQUENCE_TABLE] (below). The other changes are administration statements and their keywords
    ([SHOW USER_STATISTICS], compression dictionaries, the thread pool, backup locks, the slow log), plans (the
    clustering keys of [sql_select.cc] and [sql_optimizer.cc], which choose an index but not the rows),
    instrumentation ([filesort.cc], [query_result.cc]), encryption of temporary files, a fix of the semi-join
    pull-out of [JSON_TABLE] ([sql_resolver.cc], [Table_function::fix_after_pullout]: a crash fix, the rows are
    MySQL's), and the scanner of the old UCA collations on ill-formed strings ([strings/ctype-uca.cc]), which a
    query cannot reach: a conversion to [utf8mb4] of an ill-formed string is NULL with warning 1300 on both
    servers. No built-in function is added ([sql/item_create.cc] is the same file); Percona's hash functions
    ([fnv1a_64], [murmur_hash], ...) are loadable components which the default server does not load (error 1305,
    [mysql.func] is empty).

    The default session is MySQL 8.0.43's, which is the one of [my_default_session]: [sql_mode] with
    [ONLY_FULL_GROUP_BY], [utf8mb4_0900_ai_ci], [div_precision_increment = 4], [group_concat_max_len = 1024]
    (recorded on the server: [tools/spec/probes/percona-8.0.43/]). The 86 probes of that folder which are not
    about the sequence table give the same output on Percona 8.0.43-34, MySQL 8.0.43 and MySQL 8.4.7. *)

(** ** [PERCONA_SEQUENCE_TABLE (n) [AS] alias]

    [sql/table_function.cc] ([Table_function_sequence]) and [sql/sql_yacc.yy] of Percona 8.0.43-34; Percona's
    documentation, [docs/percona-sequence-table.md] of [psmysql-docs] at [db10cc6] (archived in
    [dialect-docs/percona-8.0.43-34/]). One column [value] of type [BIGINT UNSIGNED], the rows [0, 1, ..., n - 1].
    [n] is the argument's [val_int] ([val_uint] when it is unsigned: [calculate_upper_bound]): rounded half away
    from zero for a decimal, rounded half to even for a double ([rint]; beyond the range of [BIGINT] it is its
    bound), the integer which a string starts with. NULL, 0 and a negative number give no row. More than
    [@@tf_sequence_table_max_upper_bound] rows (default 1048576, [sys_vars.cc]) is error 7023. The argument may
    refer to the columns of the tables before it in the [FROM] clause: the function is lateral, as
    [JSON_TABLE] ([Fr_Fun]). [SEQUENCE_TABLE] is the deprecated name of the same function (warning 1287).

    Not modelled: the alias is mandatory (error 3667) and an argument with a subquery or an aggregate is
    rejected (error 1210): both are decided before the evaluation, on the syntax, which [Fr_Fun] does not keep;
    [PERCONA_SEQUENCE_TABLE] is a reserved word (not an identifier), which the lexer decides. *)

Definition ps_seq_max : Z := 1048576.

(** [rint]: the nearest integer, ties to even *)
Definition q_rint (q : Q) : Z :=
  if (0 <=? Qnum q)%Z then round_half_even (Qnum q) (Zpos (Qden q))
  else (- round_half_even (- Qnum q) (Zpos (Qden q)))%Z.

Definition ps_int_max : Z := 9223372036854775807.

(** [Item::val_int] (or [val_uint]) of the argument; [None] for NULL *)
Definition ps_val_int (v : value) : option Z :=
  match v with
  | Value_Z (Some z) | Value_I (Some (z, _)) => Some z
  | Value_bool (Some b) => Some (if b then 1 else 0)%Z
  | Value_Q (Some q) | Value_D (Some (q, _, _)) => Some (Qc_round q)
  | Value_F (Some (q, _)) => Some (Z.min ps_int_max (Z.max (- ps_int_max - 1) (q_rint (Qcanon.this q))))
  | Value_string (Some t) => Some (my_int_prefix t)
  | Value_T (Some _) =>
    match my_temporal_number v with Some (q, _) => Some (Qround.Qfloor (Qplus (Qcanon.this q) (1 # 2))) | None => None end
  | _ => None
  end.

Definition ps_sequence_table (l : list value) : list (list value) :=
  match l with
  | v :: nil =>
    match v with
    | Value_J (Some _) | Value_C (Some _) | Value_V (Some _) =>
      (Value_Err "PERCONA_SEQUENCE_TABLE: an argument of this type is not modelled" :: nil) :: nil
    | _ =>
      let n := match ps_val_int v with Some z => Z.max 0 z | None => 0%Z end in
      if (ps_seq_max <? n)%Z
      then (Value_Err ("The number of records generated by PERCONA_SEQUENCE_TABLE() cannot exceed 1048576 ("
                         ++ string_of_Z n ++ " requested)") :: nil) :: nil
      else map (fun i => Value_I (Some (Z.of_nat i, 1%nat)) :: nil) (seq 0 (Z.to_nat n))
    end
  | _ => (Value_Err "Incorrect parameter count in the call to native function 'PERCONA_SEQUENCE_TABLE'" :: nil) :: nil
  end.

Definition percona_tf_name (name : string) : bool :=
  String.eqb name "percona_sequence_table" || String.eqb name "sequence_table".

Definition percona_table_funs (name : string) : option (list value -> list (list value)) :=
  if percona_tf_name name then Some ps_sequence_table else my_table_funs name.

(** a record with other table functions *)
Definition with_table_funs (d : vsem) (tf : string -> option (list value -> list (list value))) : vsem :=
  {| vs_name := vs_name d; vs_pred := vs_pred d; vs_symb := vs_symb d; vs_agg := vs_agg d;
     vs_is_null := vs_is_null d; vs_truth := vs_truth d; vs_of_truth := vs_of_truth d; vs_eq3 := vs_eq3 d;
     vs_order := vs_order d; vs_canon := vs_canon d; vs_nulls_smallest := vs_nulls_smallest d;
     vs_supports := vs_supports d;
     vs_scalar_first := vs_scalar_first d; vs_pred_error := vs_pred_error d; vs_const := vs_const d;
     vs_truth_error := vs_truth_error d; vs_cmp_coerce := vs_cmp_coerce d; vs_unify := vs_unify d;
     vs_window_arg := vs_window_arg d; vs_window_result := vs_window_result d;
     vs_tmp_store := vs_tmp_store d; vs_merge_subquery_items := vs_merge_subquery_items d;
     vs_tmp_dedup := vs_tmp_dedup d;
     vs_table_fun := tf; vs_of_rat := vs_of_rat d; vs_client := vs_client d; vs_key_error := vs_key_error d |}.

(** Percona in a session (the translator of the conformance harness uses it after a [SET]) *)
Definition percona_vs (ss : my_session) : vsem :=
  with_table_funs (mysql_vs ss "Percona Server for MySQL" my_supports) percona_table_funs.

Definition Percona : vsem := percona_vs my_default_session.
