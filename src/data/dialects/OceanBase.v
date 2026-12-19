(************************************************************************************)
(**                                                                                 *)
(**                 The Extension of SQLFormalSemantics Library                     *)
(**                                                                                 *)
(**                   The OceanBase dialects (MySQL and Oracle modes)               *)
(**                                                                                 *)
(************************************************************************************)

Require Import List String Ascii ZArith NArith QArith Qcanon.

Require IEEE Qabs.
Require Import Json Collation Bool3 OrderedSet SqlFull Temporal Values Dialects ValueKit MySQL Hash StringFuns Regex RegexFuns Aggregates TemporalFuns SystemFuns.
Require Import ObCollections ObCollBuild ObCollSet ObCollMap ObCollLambda ObVector.

Close Scope Q_scope.
Close Scope Qc_scope.
Open Scope string_scope.
Open Scope Z_scope.

Import NullValues.

(** OceanBase has two compatibility modes, chosen when a tenant is created and which
    cannot be changed afterwards. *)

(** * MySQL mode

    The semantics of the values is that of MySQL, with the differences which follow, and
    which are established by the source of OceanBase (the grammar
    [src/sql/parser/sql_parser_mysql_mode.y], the default values of the system variables
    [ob_system_variable_init.json], [deps/oblib/src/common/sql_mode/ob_sql_mode.h]) and by
    its test suite ([tools/deploy/mysql_test], expected results):
    - the default collation is [utf8mb4_general_ci], which is case insensitive and [PAD SPACE]:
      ['a' = 'a '] is true and ['a' LIKE 'a '] is false (MySQL 8: [utf8mb4_0900_ai_ci], no padding);
    - the default [sql_mode] is [STRICT_ALL_TABLES, NO_ZERO_IN_DATE, NO_AUTO_CREATE_USER]: there is
      neither [ONLY_FULL_GROUP_BY] (a query may select a column which is not grouped), nor
      [PIPES_AS_CONCAT] ([||] is the logical OR: [length(trim('     hi' || 'dir '))] is 1), nor
      [ERROR_FOR_DIVISION_BY_ZERO];
    - the grammar has [LATERAL] derived tables, [FULL [OUTER] JOIN], [INTERSECT], [EXCEPT] and
      [MINUS] (without [ALL]: [INTERSECT ALL] is a syntax error), [ROLLUP], [CUBE], [GROUPING SETS],
      [WITH RECURSIVE], [ROWS] and [RANGE] window frames (no [GROUPS]), but no [FILTER] clause on
      aggregates, and [NULLS FIRST/LAST] only in the [ORDER BY] of [ARRAY_AGG];
    - unlike MySQL, [IGNORE NULLS] / [RESPECT NULLS] in [FIRST_VALUE], [LAST_VALUE], [NTH_VALUE], [LAG] and [LEAD],
      and [FROM FIRST] / [FROM LAST] in [NTH_VALUE] ([opt_respect_or_ignore_nulls], [opt_from_first_or_last] of the
      grammar; the pages [first_value], [nth-value] of the MySQL-mode functions of the 4.4.2 documentation).

    The record is that of OceanBase CE 4.4.2.1 (the release of the ValScope paper; tag [v4.4.2_CE_BP1], commit
    [8cf64ed], which the server reports as its build), checked on that server in Docker on 2026-12-18: every
    construct of [SqlFull.feature] was run ([tools/spec/oceanbase/constructs.tsv], recorded answers in
    [tools/spec/oceanbase/4.4.2.1/constructs.out]) and [src/testing/Test_OceanBase442.v] checks that this
    function gives what the server accepts. The run corrected [F_Null_Treatment] and [F_From_Last], which the
    record had as unsupported. *)

Definition ob_my_supports (f : feature) : bool :=
  match f with
  | F_Frame_Groups | F_Filter_Agg | F_Nulls_Order | F_Intersect_All | F_Except_All
  | F_Fetch_Ties | F_Fetch_Percent
  | F_Frame_Exclusion | F_Rec_Aggregate | F_Group_Aggregate | F_Frame_Bounds | F_Ntile_Zero | F_Lambda_Invalid | F_Range_Offset_Keys => false
  | _ => true
  end.

(** The default session: [utf8mb4_general_ci] (PAD SPACE, case insensitive), [sql_mode] without
    [ONLY_FULL_GROUP_BY] nor [PIPES_AS_CONCAT], [div_precision_increment] = 4, [group_concat_max_len] = 1024
    ([src/share/system_variable/ob_system_variable_init.json]); the same values are those of a new session of a
    MySQL tenant of the 4.4.2.1 server ([tools/spec/oceanbase/4.4.2.1/server.txt]). *)
Definition ob_my_default_session : my_session := mk_my_session true Coll_General_CI 4 false false 1024%N Eng_MySQL.


(** ** The functions of the MySQL mode which MySQL does not have, and where OceanBase differs

    Checked on OceanBase CE 4.4.2.1 (the same server, 2026-12-19: [tools/spec/oceanbase/values.test], recorded in
    [tools/spec/oceanbase/4.4.2.1/values.result], checked by [src/testing/Test_OceanBase442.v]) and read in the
    source of the tag [v4.4.2_CE_BP1] ([src/sql/engine/expr/ob_expr_*.cpp], named below). *)

(** The time zone of a new session is [+08:00] ([time_zone] of [ob_system_variable_init.json]; [SELECT
    @@time_zone] on the server). The temporal values of the model are the wall-clock times of the session; the
    functions which convert them to or from the instants of the epoch ([UNIX_TIMESTAMP], [FROM_UNIXTIME],
    [TIME_TO_USEC], [USEC_TO_TIME], the [UTC_] functions) move them by eight hours. *)
Local Open Scope Z_scope.

Definition ob_tz : Z := 8 * 3600000000.

(** a rational rounded to an integer, ties to even (the conversion of a double to an integer, [rint]) *)
Definition qc_half_even (q : Qc) : Z :=
  let n := Qnum q in
  let d := Zpos (Qden q) in
  if n <? 0 then - IEEE.round_half_even (- n) d else IEEE.round_half_even n d.

(** an argument which the engine converts to an integer ([set_calc_type (ObIntType)]): a decimal or a string
    rounded half away from zero ([PAD ('a', 'x', '2.5')] pads to 3), a double half to even ([2.5e0] is 2) *)
Definition ob_int_arg (v : value) : option Z :=
  match v, lenient v with
  | Value_F _, Some (Num_Q q) => Some (qc_half_even q)
  | _, _ => z_arg v
  end.

(** [ROUND (x, d)] and [TRUNCATE (x, d)] ([ObExprFuncRound::set_res_scale_prec], [ObExprTruncate]): the
    number of digits [d] gives the scale of a decimal result only when it is an integer literal; otherwise
    (a decimal, a double, a string, a boolean) the result keeps the scale of [x] and [d] is converted to an
    integer as [ob_int_arg] does: [ROUND (1.2345, 2.5)] is [1.2350], [ROUND (1.2345, '2')] is [1.2300],
    [TRUNCATE (1.2345, 2.5)] is [1.2340]. With an integer, [ROUND] keeps at most the scale of [x]
    ([ROUND (1.2345, 10)] is [1.2345], [TRUNCATE (1.2345, 10)] is [1.2345000000]). The model has values, not
    literals: an integer which is not a literal (a column, [1 + 1]) is taken as one; the server keeps the
    scale of [x] for it. *)
(** [ROUND] and [TRUNCATE] of a double ([round_double] of [ob_expr_func_round.cpp]): the double [x * 10^n]
    rounded to an integer, ties to even ([rint]; [ROUND (2.5e0)] is 2), or truncated, then divided by [10^n], each
    operation in doubles *)
Definition dbl (q : Q) : Qc := snd (IEEE.round_q IEEE.binary64 q).

Definition ob_round_double (trunc : bool) (x : Qc) (n : Z) : Qc :=
  let p := dbl (inject_Z (10 ^ Z.abs n)) in
  let r (q : Qc) : Z := if trunc then Qc_trunc q else qc_half_even q in
  if 0 <=? n then dbl (Qdiv (inject_Z (r (dbl (Qmult x p)))) p)
  else dbl (Qmult (inject_Z (r (dbl (Qdiv x p)))) p).

Definition ob_round (trunc : bool) (base : list value -> value) (l : list value) : value :=
  (* a string is a double *)
  let dbl_arg (x : value) := match x with
                             | Value_string (Some _) => match lenient x with Some a => my_double (value_of_num a) | None => x end
                             | _ => x end in
  let on_double (x : value) (n : Z) (k : value -> value) :=
      match x with
      | Value_F (Some (q, kd)) =>
        let r := ob_round_double trunc q n in
        (* the decimal of [n] digits nearest to [r], which [base] rounds or truncates to itself *)
        let r := if 0 <=? n then Qcdiv (Qc_of_Z (Qc_round (Qcmult r (Qc_of_Z (10 ^ n))))) (Qc_of_Z (10 ^ n)) else r in
        k (Value_F (Some (r, kd)))
      | _ => k x end in
  match l with
  | x :: nil => on_double (dbl_arg x) 0 (fun x => base (x :: nil))
  | x :: d :: nil =>
    let x := dbl_arg x in
    match d with
    | Value_Z (Some n) | Value_I (Some (n, _)) =>
      match x with
      | Value_D (Some (_, _, s)) => if negb trunc && (Z.of_nat s <? n) then base (x :: Value_Z (Some (Z.of_nat s)) :: nil)
                                    else base (x :: d :: nil)
      | _ => on_double x n (fun x => base (x :: d :: nil))
      end
    | _ =>
      if is_null d then base (x :: d :: nil)
      else match ob_int_arg d, x with
           | Some n, Value_D (Some (q, f, s)) =>
             match my_dround trunc q (Z.max (-65) (Z.min 30 n)) with
             | Value_D (Some (r, _, _)) => VDec r f s
             | r => r
             end
           | Some n, _ => on_double x n (fun x => base (x :: Value_Z (Some n) :: nil))
           | None, _ => base (x :: d :: nil)
           end
    end
  | _ => base l
  end.

(** [ORA_DECODE (e, s1, r1, ..., [default])] ([ObExprOracleDecode]): the first [ri] whose [si] equals [e], two
    NULLs being equal. The comparison is that of the type of [s1]: strings under the collation of the session
    when [s1] is a string ([ORA_DECODE (1, '1abc', ...)] does not match, [ORA_DECODE ('A', 'a', ...)] does), numbers
    when it is a number ([ORA_DECODE ('abc', 0, ...)] matches). When [r1] is a number, the result has the
    largest scale of the decimal results ([ORA_DECODE (1, 1, 2, 3.5)] is [2.0]). *)
Definition ob_decode (eq3 : value -> value -> bool3) (l : list value) : value :=
  match l with
  | e :: s1 :: r1 :: rest =>
    let as_text (v : value) := match text_of v with Some t => Value_string (Some t) | None => v end in
    let same (a b : value) : bool :=
        if is_null a || is_null b then is_null a && is_null b
        else match s1 with
             | Value_Z (Some _) | Value_I (Some _) | Value_D (Some _) | Value_F (Some _) | Value_Q (Some _) | Value_bool (Some _) =>
               match lenient a, lenient b with
               | Some x, Some y => match num_cmp x y with Eq => true | _ => false end
               | _, _ => false
               end
             | Value_T (Some _) => match eq3 a b with true3 => true | _ => false end
             | _ => match eq3 (as_text a) (as_text b) with true3 => true | _ => false end
             end in
    let results := r1 :: (fix rs (r : list value) := match r with _ :: x :: r' => x :: rs r' | x :: nil => x :: nil | nil => nil end) rest in
    let scale := fold_left (fun acc v => match v with Value_D (Some (_, _, s)) => Nat.max acc s | _ => acc end) results 0%nat in
    let unify (v : value) :=
        match r1, v with
        | (Value_Z (Some _) | Value_I (Some _) | Value_D (Some _)), (Value_Z (Some _) | Value_I (Some _) | Value_D (Some _)) =>
          if existsb (fun v => match v with Value_D (Some _) => true | _ => false end) results
          then match lenient v with Some n => VDec (Qc_of_num n) 65 scale | None => v end
          else v
        | _, _ => v
        end in
    let fix go (r : list value) : value :=
        match r with
        | s :: x :: r' => if same e s then unify x else go r'
        | x :: nil => unify x
        | nil => match r1 with Value_Z _ | Value_I _ | Value_D _ => Value_Z None | _ => Value_string None end
        end in
    if same e s1 then unify r1 else go rest
  | _ => Value_Err "Incorrect parameter count in the call to native function 'ora_decode'"
  end.

(** [ORA_TRUNC (x [, f])] ([ObExprOracleTrunc]): Oracle's [TRUNC]. A datetime is truncated to the unit of the
    format ([DD] by default; [Q] the quarter, [DAY] the Sunday which starts the week); any other value is a
    number, truncated to the integer part of [f] digits ([ORA_TRUNC (1.2345, 2.7)] is [1.23]) and printed
    without trailing zeros; a [DATE] is the number [YYYYMMDD]. *)
Definition ob_ora_trunc (l : list value) : value :=
  let num_part (x : value) (n : Z) :=
      match x with
      | Value_F (Some _) | Value_string (Some _) =>
        match lenient x with Some a => my_double (value_of_num (num_trunc a n)) | None => Value_F None end
      | _ => match lenient x with
             | Some a => let q := Qc_of_num (num_trunc a n) in VDec q 65 (qc_scale q)
             | None => Value_D None
             end
      end in
  let date_num (x : value) := match temporal_parts x with
                              | Some (0%nat, d, _) => let '(y, m, dd) := civil_from_days d in Value_Z (Some (y * 10000 + m * 100 + dd))
                              | _ => x end in
  match l with
  | x :: rest =>
    if existsb is_null l then match x with Value_T _ => Value_T None | _ => Value_D None end else
    match temporal_parts x, rest with
    | Some (2%nat, t, _), _ =>
      match match rest with nil => Some "DD"%string | f :: nil => text_of f | _ => None end with
      | Some f =>
        let days := ts_days t in
        let '(y, m, _) := civil_from_days days in
        match Temporal.upper_string f with
        | "Q"%string => VTs (ts_of (days_from_civil y (3 * ((m - 1) / 3) + 1) 1) 0) 0
        | "DAY"%string | "DY"%string | "D"%string => VTs (ts_of (days - day_of_week days) 0) 0
        | _ => match ora_trunc_round false t f with Some r => VTs r 0 | None => Value_Err "Incorrect value" end
        end
      | None => Value_T None
      end
    | _, nil => num_part (date_num x) 0
    | _, f :: nil => match lenient f with Some n => num_part (date_num x) (Qc_trunc (Qc_of_num n)) | None => Value_D None end
    | _, _ => Value_Err "Incorrect parameter count in the call to native function 'ora_trunc'"
    end
  | nil => Value_Err "Incorrect parameter count in the call to native function 'ora_trunc'"
  end.

(** [PAD (s, p, n)] ([ObExprPad]): [s] padded on the right with [p] to [n] characters when it is shorter, [s]
    otherwise; an empty [p] gives NULL ([RPAD] of OceanBase) *)
Definition ob_pad (rpad : list value -> value) (l : list value) : value :=
  match l with
  | s :: p :: n :: nil =>
    if existsb is_null l then Value_string None
    else match text_of s, text_of p, ob_int_arg n with
         | Some s', Some p', Some k =>
           if Z.of_nat (List.length (cps s')) <? k
           then if String.eqb p' EmptyString then Value_string None
                else rpad (Value_string (Some s') :: Value_Z (Some k) :: Value_string (Some p') :: nil)
           else Value_string (Some s')
         | _, _, _ => Value_string None
         end
  | _ => Value_Err "Incorrect parameter count in the call to native function 'pad'"
  end.

(** the byte positions of the occurrences of [d] in [s], from the left, without overlap ([ObCharset::instrb]: the
    bytes, whatever the collation) *)
Fixpoint split_positions (fuel : nat) (d s : string) (from : nat) : list nat :=
  match fuel with
  | O => nil
  | S f => match index from d s with
           | Some i => i :: split_positions f d s (i + String.length d)
           | None => nil
           end
  end.

(** [SPLIT_PART (s, d, start [, end])] ([ObExprSplitPart::calc_split_part]): the parts [start] to [end] of [s] cut
    at the occurrences of [d], counted from 1, from the end when both are negative; [start] 0 is 1; out of range,
    the empty string; [end] below [start], or one of them negative, is an error *)
Definition ob_split_part (l : list value) : value :=
  let parts (s d : string) (sp ep : Z) (four : bool) : value :=
      let sp := if Z.eqb sp 0 then 1 else sp in
      let ep := if four then ep else sp in
      if String.eqb d EmptyString then
        Value_string (Some (if (Z.eqb (sp) (1)) || (Z.eqb (sp) (-1)) then s else EmptyString))
      else if String.eqb s EmptyString then Value_string (Some EmptyString)
      else
        (* the search compares the bytes under the collation of the session, [utf8mb4_general_ci]: the ASCII letters
           without their case ([SPLIT_PART ('aXbxc', 'x', 2)] is ['b']) *)
        let fold (t : string) := string_map Temporal.upper_ascii t in
        let pos := split_positions (S (String.length s)) (fold d) (fold s) 0 in
        let total := Z.of_nat (List.length pos) in
        (* the array of the splits: [- |d|], the positions, [|s|] *)
        let marks := (- Z.of_nat (String.length d)) :: map Z.of_nat pos ++ Z.of_nat (String.length s) :: nil in
        let cnt := total + 2 in
        if ep <? sp then Value_Err "Incorrect arguments to SPLIT_PART function. The end part must be greater than start part."
        else
          let both := (sp <? 0) && (ep <? 0) in
          let '(sp, ep) := if both then (sp + cnt, ep + cnt) else (sp, ep) in
          if negb both && ((sp <? 0) || (ep <? 0)) then Value_Err "Incorrect arguments to SPLIT_PART function. The start_part and end_part must both be either positive or negative numbers."
          else if (total + 1 <? sp) || (sp <? 1) || (ep <? 1) then Value_string (Some EmptyString)
          else
            let start := nth (Z.to_nat (sp - 1)) marks 0 + Z.of_nat (String.length d) in
            let stop := if total + 1 <? ep then Z.of_nat (String.length s) else nth (Z.to_nat ep) marks 0 in
            if stop <=? start then Value_string (Some EmptyString)
            else Value_string (Some (substring (Z.to_nat start) (Z.to_nat (stop - start)) s)) in
  match l with
  | s :: d :: sp :: rest =>
    if existsb is_null l then Value_string None
    else match text_of s, text_of d, ob_int_arg sp, rest with
         | Some s, Some d, Some a, nil => parts s d a a false
         | Some s, Some d, Some a, e :: nil => match ob_int_arg e with Some b => parts s d a b true | None => Value_string None end
         | _, _, _, _ => Value_string None
         end
  | _ => Value_Err "Incorrect parameter count in the call to native function 'split_part'"
  end.

(** [INT2IP (n)] ([ObExprInt2ip]): the dotted text of [n] in [0, 2^32), NULL otherwise; a string gives its integer
    prefix *)
Definition ob_int2ip (l : list value) : value :=
  match l with
  | v :: nil =>
    let n := match v with Value_string (Some t) => Some (my_int_prefix t) | _ => ob_int_arg v end in
    match n with
    | Some z => if (z <? 0) || (2 ^ 32 <=? z) then Value_string None
                else Value_string (Some (string_of_Z (z / 2 ^ 24) ++ "." ++ string_of_Z ((z / 2 ^ 16) mod 256) ++ "." ++
                                         string_of_Z ((z / 256) mod 256) ++ "." ++ string_of_Z (z mod 256)))
    | None => Value_string None
    end
  | _ => Value_Err "Incorrect parameter count in the call to native function 'int2ip'"
  end.

(** a number of [inet_aton] of glibc ([strtoul] with the base 0): [0x] and hexadecimal digits, [0] and octal
    digits, or decimal digits; the number and the rest *)
Definition c_digit (base : Z) (c : ascii) : option Z :=
  let n := Z.of_nat (nat_of_ascii c) in
  let d := if (48 <=? n) && (n <=? 57) then n - 48
           else if (97 <=? n) && (n <=? 102) then n - 87
           else if (65 <=? n) && (n <=? 70) then n - 55 else 99 in
  if d <? base then Some d else None.

Fixpoint c_digits (base : Z) (l : list ascii) (acc : Z) : Z * list ascii :=
  match l with
  | c :: r => match c_digit base c with Some d => c_digits base r (acc * base + d) | None => (acc, l) end
  | nil => (acc, nil)
  end.

Definition c_strtoul (l : list ascii) : Z * list ascii :=
  match l with
  | "0"%char :: (("x"%char | "X"%char) :: c :: _) as r =>
    match c_digit 16 c with Some _ => c_digits 16 (tl r) 0 | None => (0, r) end
  | "0"%char :: r => c_digits 8 r 0
  | _ => c_digits 10 l 0
  end.

Definition c_isdigit (c : ascii) : bool := let n := nat_of_ascii c in Nat.leb 48 n && Nat.leb n 57.
Definition c_isspace (c : ascii) : bool := existsb (fun k => Nat.eqb (nat_of_ascii c) k) (32 :: 9 :: 10 :: 11 :: 12 :: 13 :: nil)%nat.

(** the four numbers of [a.b.c.d] ([inet_aton] of glibc: each part starts with a digit, the address ends with the
    text or with a space) *)
Fixpoint ip_parts (fuel : nat) (l : list ascii) : option (list Z) :=
  match fuel with
  | O => None
  | S f =>
    match l with
    | c :: _ => if negb (c_isdigit c) then None else
                let '(v, r) := c_strtoul l in
                match r with
                | "."%char :: r' => match ip_parts f r' with Some vs => Some (v :: vs) | None => None end
                | nil => Some (v :: nil)
                | c' :: _ => if c_isspace c' then Some (v :: nil) else None
                end
    | nil => None
    end
  end.

(** [IP2INT (s)] ([ObExprIp2int::ip2int]): at most 15 characters, three dots, [inet_aton] *)
Definition ob_ip2int (l : list value) : value :=
  match l with
  | v :: nil =>
    match text_of v with
    | Some t =>
      let cs := list_ascii_of_string t in
      if Nat.ltb 15 (List.length cs) || negb (Nat.eqb (List.length (filter (Ascii.eqb "."%char) cs)) 3) then Value_Z None
      else match ip_parts 5 cs with
           | Some (a :: b :: c :: d :: nil) =>
             if forallb (fun x => x <=? 255) (a :: b :: c :: d :: nil)
             then Value_Z (Some (((a * 256 + b) * 256 + c) * 256 + d)) else Value_Z None
           | _ => Value_Z None
           end
    | None => Value_Z None
    end
  | _ => Value_Err "Incorrect parameter count in the call to native function 'ip2int'"
  end.

(** [URL_ENCODE (s)], [URL_DECODE (s)] ([ObExprURLCodec]): the bytes of the text, those but [A-Z a-z 0-9 - _ . ~]
    as [%XX]; the decoding of [%XX] (an incomplete or invalid one is an error), [+] is kept *)
Definition url_unreserved (c : ascii) : bool :=
  let n := nat_of_ascii c in
  (Nat.leb 65 n && Nat.leb n 90) || (Nat.leb 97 n && Nat.leb n 122) || (Nat.leb 48 n && Nat.leb n 57)
  || existsb (Ascii.eqb c) ("-"%char :: "_"%char :: "."%char :: "~"%char :: nil).

Definition url_encode (s : string) : string :=
  string_of_list_ascii (flat_map (fun c => if url_unreserved c then c :: nil
                                           else let b := Z.of_nat (nat_of_ascii c) in
                                                "%"%char :: hex_digit true (b / 16) :: hex_digit true (b mod 16) :: nil)
                                 (list_ascii_of_string s)).

Fixpoint url_decode_l (l : list ascii) : option (list ascii) :=
  match l with
  | "%"%char :: a :: b :: r =>
    match c_digit 16 a, c_digit 16 b, url_decode_l r with
    | Some x, Some y, Some r' => Some (ascii_of_nat (Z.to_nat (x * 16 + y)) :: r')
    | _, _, _ => None
    end
  | "%"%char :: _ => None
  | c :: r => match url_decode_l r with Some r' => Some (c :: r') | None => None end
  | nil => Some nil
  end.

Definition ob_url (decode : bool) (l : list value) : value :=
  match l with
  | v :: nil =>
    match text_of v with
    | Some t => if decode then match url_decode_l (list_ascii_of_string t) with
                               | Some r => Value_string (Some (string_of_list_ascii r))
                               | None => Value_Err ("Incorrect arguments to URL_DECODE, illegal input: " ++ t)
                               end
                else Value_string (Some (url_encode t))
    | None => Value_string None
    end
  | _ => Value_Err "Incorrect parameter count"
  end.

(** [GET_FORMAT ({DATE | TIME | DATETIME | TIMESTAMP}, s)] ([ObExprGetFormat], the table of MySQL): the front end
    gives the type as a string *)
Definition ob_get_format (l : list value) : value :=
  match l with
  | ty :: s :: nil =>
    match text_of ty, s with
    | Some ty, Value_string (Some s) =>
      let s := Temporal.upper_string s in
      let r := match Temporal.upper_string ty with
               | "DATE" => match s with "USA" => Some "%m.%d.%Y" | "JIS" | "ISO" => Some "%Y-%m-%d"
                                       | "EUR" => Some "%d.%m.%Y" | "INTERNAL" => Some "%Y%m%d" | _ => None end
               | "TIME" => match s with "USA" => Some "%h:%i:%s %p" | "JIS" | "ISO" => Some "%H:%i:%s"
                                       | "EUR" => Some "%H.%i.%s" | "INTERNAL" => Some "%H%i%s" | _ => None end
               | "DATETIME" | "TIMESTAMP" =>
                 match s with "USA" | "EUR" => Some "%Y-%m-%d %H.%i.%s" | "JIS" | "ISO" => Some "%Y-%m-%d %H:%i:%s"
                         | "INTERNAL" => Some "%Y%m%d%H%i%s" | _ => None end
               | _ => None
               end%string in
      Value_string r
    | _, _ => Value_string None
    end
  | _ => Value_Err "Incorrect parameter count"
  end.

(** a temporal argument: the wall-clock time and the digits of its fraction ([ObTimeConverter::datetime_to_str]
    with the scale of the argument: a string has the digits of its microseconds when there are some) *)
Definition ob_temporal_arg (v : value) : option (Z * nat) :=
  match temporal_parts v with
  | Some (0%nat, d, _) => Some (ts_of d 0, 0%nat)
  | Some (1%nat, u, f) => Some (ts_of (ts_days statement_time) u, f)
  | Some (_, t, f) => Some (t, f)
  | None => match my_ts_of v with
            | Some (t, _) => Some (t, match v with Value_string _ => if Z.eqb (ts_usec t mod 1000000) 0 then 0%nat else 6%nat | _ => 0%nat end)
            | None => None
            end
  end.

(** [TIMESTAMPADD (unit, n, d)] ([ObExprTimeStampAdd::calc]): a string (the text of a datetime with the digits
    of the fraction of [d]); [n] is an integer ([ob_int_arg]); a [MONTH] keeps the day in the month (the last
    day when it is shorter), a [QUARTER] and a [YEAR] keep the number of the day, which runs into the next
    month ([TIMESTAMPADD (YEAR, 1, '2020-02-29')] is [2021-03-01 00:00:00]); out of the years 1 to 9999, NULL *)
Definition ob_timestampadd (l : list value) : value :=
  match l with
  | u :: n :: d :: nil =>
    if existsb is_null l then Value_string None else
    match text_of u, ob_int_arg n, ob_temporal_arg d with
    | Some u, Some k, Some (t, f) =>
      let days := ts_days t in
      let us := ts_usec t in
      let '(y, m, dd) := civil_from_days days in
      let months (k : Z) (clamp : bool) :=
          let mo := y * 12 + (m - 1) + k in
          let y' := mo / 12 in let m' := mo mod 12 + 1 in
          Some (ts_of (days_from_civil y' m' (if clamp then Z.min dd (days_in_month y' m') else dd)) us) in
      let r := match Temporal.upper_string u with
               | "MICROSECOND" => Some (t + k) | "SECOND" => Some (t + k * 1000000)
               | "MINUTE" => Some (t + k * 60000000) | "HOUR" => Some (t + k * 3600000000)
               | "DAY" => Some (t + k * usec_per_day) | "WEEK" => Some (t + k * 7 * usec_per_day)
               | "MONTH" => months k true | "QUARTER" => months (3 * k) false
               | "YEAR" => Some (ts_of (days_from_civil (y + k) m dd) us)
               | _ => None
               end%string in
      match r with
      | Some r => let '(y', _, _) := civil_from_days (ts_days r) in
                  if (y' <? 1) || (9999 <? y') then Value_string None
                  else Value_string (Some (timestamp_text r (if Z.eqb (ts_usec r mod 1000000) 0 then f else if Nat.eqb f 0 then 6%nat else f)))
      | None => Value_string None
      end
    | _, _, _ => Value_string None
    end
  | _ => Value_Err "Incorrect parameter count"
  end.

(** [YEARWEEK (d [, mode])] ([calc_week] of MySQL with [WEEK_YEAR]): the year and the week, [year * 100 + week];
    the bits of the mode: 1 the week starts on Monday, 4 the first week is the one with the first day of the
    week (otherwise the one with 4 days or more), the bit 4 is inverted when the week starts on Sunday *)
Definition calc_yearweek (days : Z) (mode : Z) : Z :=
  let mode := Z.land mode 7 in
  let mode := if Z.testbit mode 0 then mode else Z.lxor mode 4 in
  let monday_first := Z.testbit mode 0 in
  let first_weekday := Z.testbit mode 2 in
  let '(y, m, d) := civil_from_days days in
  let year_days (y : Z) := if is_leap y then 366 else 365 in
  (* the day of the week of the 1st of January: 0 is Monday (Sunday when the week starts on Sunday) *)
  let wd (n : Z) := if monday_first then (iso_weekday n - 1) else day_of_week n in
  let first := days_from_civil y 1 1 in
  let weekday := wd first in
  let '(year, first, weekday) :=
      if (Z.eqb (m) (1)) && (d <=? 7 - weekday)
      then let dy := year_days (y - 1) in (y - 1, first - dy, (weekday + 53 * 7 - dy) mod 7)
      else (y, first, weekday) in
  let skip := (first_weekday && negb (Z.eqb (weekday) (0))) || (negb first_weekday && (4 <=? weekday)) in
  let n := if skip then days - (first + (7 - weekday)) else days - (first - weekday) in
  let wd' := (weekday + year_days year) mod 7 in
  if (52 * 7 <=? n) && ((negb first_weekday && (wd' <? 4)) || (first_weekday && (Z.eqb (wd') (0))))
  then (year + 1) * 100 + 1
  else year * 100 + (n / 7 + 1).

(** [FORMAT_BYTES (n)], [FORMAT_PICO_TIME (n)] ([ObExprFormatBytes], [ObExprFormatPicoTime]): [n] is a double;
    below the first unit, [printf ("%4d %s")] of its integer part ([%3d] for picoseconds); otherwise the double
    quotient by the unit, [printf ("%4.2f %s")], or [printf ("%4.2e %s")] from 100000 *)
Definition fixed2 (q : Qc) : string :=
  let neg := Qnum q <? 0 in
  let a := Qabs.Qabs q in
  let c := IEEE.round_half_even (Qnum a * 100) (Zpos (Qden a)) in
  ((if neg && negb (Z.eqb (c) (0)) then "-" else "") ++ string_of_Z (c / 100) ++ "." ++ Temporal.pad 2 (c mod 100))%string.

Definition exp2 (q : Qc) : string :=
  let neg := Qnum q <? 0 in
  let a := Qabs.Qabs q in
  let k := IEEE.log10_q (Qnum a) (Zpos (Qden a)) in
  let scaled := if 0 <=? k then Qdiv a (inject_Z (10 ^ k)) else Qmult a (inject_Z (10 ^ (- k))) in
  let c := IEEE.round_half_even (Qnum scaled * 100) (Zpos (Qden scaled)) in
  let '(c, k) := if 1000 <=? c then (c / 10, k + 1) else (c, k) in
  ((if neg then "-" else "") ++ string_of_Z (c / 100) ++ "." ++ Temporal.pad 2 (c mod 100) ++ "e" ++
   (if Z.ltb k 0 then "-" else "+") ++ Temporal.pad 2 (Z.abs k))%string.

Definition left_pad (w : nat) (s : string) : string :=
  (string_of_list_ascii (List.repeat " "%char (w - String.length s)) ++ s)%string.

Definition qc_abs (q : Qc) : Qc := if Qc_lt_bool q (Qc_of_Z 0) then Qcopp q else q.

Definition ob_format_units (w : nat) (units : list (Z * string)) (last : string) (l : list value) : value :=
  match l with
  | v :: nil =>
    if is_null v then Value_string None else
    match lenient v with
    | Some n =>
      let x := snd (IEEE.round_q IEEE.binary64 (Qc_of_num n)) in
      let ax := qc_abs x in
      match find (fun u => Qc_le_bool (Qc_of_Z (fst u)) ax) units with
      | Some (dv, unit) =>
        let q := snd (IEEE.round_q IEEE.binary64 (Qdiv x (inject_Z dv))) in
        let t := if Qc_le_bool (Qc_of_Z 100000) (qc_abs q) then exp2 q else fixed2 q in
        Value_string (Some (left_pad 4 t ++ " " ++ unit))
      | None => Value_string (Some (left_pad w (string_of_Z (Qc_trunc x)) ++ " " ++ last))
      end
    | None => Value_string None
    end
  | _ => Value_Err "Incorrect parameter count"
  end.

Definition ob_format_bytes : list value -> value :=
  ob_format_units 4 ((2 ^ 60, "EiB") :: (2 ^ 50, "PiB") :: (2 ^ 40, "TiB") :: (2 ^ 30, "GiB") :: (2 ^ 20, "MiB")
                     :: (2 ^ 10, "KiB") :: nil)%string "bytes".

Definition ob_format_pico_time : list value -> value :=
  ob_format_units 3 ((86400 * 10 ^ 12, "d") :: (3600 * 10 ^ 12, "h") :: (60 * 10 ^ 12, "min") :: (10 ^ 12, "s")
                     :: (10 ^ 9, "ms") :: (10 ^ 6, "us") :: (10 ^ 3, "ns") :: nil)%string "ps".


(** ** [TO_CHAR] in the MySQL mode ([ob_expr_oracle_to_char.cpp], [ObExprToCharCommon::eval_to_char])

    [TO_CHAR (x)] is the text of [x] (a string is returned as it is); [TO_CHAR (x, fmt)] formats a number, or a
    string read as a number, with an Oracle number format model ([ob_number_format_models.cpp]), and a date or a
    time with an Oracle datetime format model ([ObTimeConverter::ob_time_to_str_by_dfm_elems]). A NULL argument
    gives NULL. *)

Local Open Scope list_scope.

(** *** Number format models

    The elements of [ObNFMElem::NFM_KEYWORDS], in the order of the search (the first which matches, ignoring the
    case), with the width each adds to the output. *)
Inductive nfm_kind : Set := NK_Comma | NK_Period | NK_Dollar | NK_Zero | NK_Nine | NK_B | NK_C | NK_D | NK_EEEE
  | NK_G | NK_L | NK_MI | NK_PR | NK_RN | NK_S | NK_TME | NK_TM9 | NK_TM | NK_U | NK_V | NK_X | NK_FM.

Definition nk_num (k : nfm_kind) : nat :=
  match k with NK_Comma => 0 | NK_Period => 1 | NK_Dollar => 2 | NK_Zero => 3 | NK_Nine => 4 | NK_B => 5
  | NK_C => 6 | NK_D => 7 | NK_EEEE => 8 | NK_G => 9 | NK_L => 10 | NK_MI => 11 | NK_PR => 12 | NK_RN => 13
  | NK_S => 14 | NK_TME => 15 | NK_TM9 => 16 | NK_TM => 17 | NK_U => 18 | NK_V => 19 | NK_X => 20 | NK_FM => 21 end.

Definition nk_eqb (a b : nfm_kind) : bool := Nat.eqb (nk_num a) (nk_num b).

Definition nk_in (k : nfm_kind) (l : list nfm_kind) : bool := existsb (nk_eqb k) l.

Definition kw (s : string) (k : nfm_kind) (w : Z) : string * nfm_kind * Z := (s, k, w).

Definition nfm_keywords : list (string * nfm_kind * Z) :=
  kw "," NK_Comma 1 :: kw "." NK_Period 1 :: kw "$" NK_Dollar 1 :: kw "0" NK_Zero 1 :: kw "9" NK_Nine 1
  :: kw "B" NK_B 0 :: kw "C" NK_C 7 :: kw "D" NK_D 1 :: kw "EEEE" NK_EEEE 5 :: kw "G" NK_G 1
  :: kw "L" NK_L 10 :: kw "MI" NK_MI 1 :: kw "PR" NK_PR 2 :: kw "RN" NK_RN 15 :: kw "S" NK_S 1
  :: kw "TME" NK_TME 64 :: kw "TM9" NK_TM9 64 :: kw "TM" NK_TM 64 :: kw "U" NK_U 10 :: kw "V" NK_V 0
  :: kw "X" NK_X 1 :: kw "FM" NK_FM 0 :: nil.

Definition nk_width (k : nfm_kind) : Z :=
  match find (fun kw => nk_eqb (snd (fst kw)) k) nfm_keywords with Some (_, _, w) => w | None => 0 end.

(** [p] is a prefix of [s], ignoring the case of [s] ([p] is in upper case) *)
Fixpoint ascii_prefix_ci (p s : list ascii) : bool :=
  match p, s with
  | nil, _ => true
  | a :: p', b :: s' => Ascii.eqb a (Temporal.upper_ascii b) && ascii_prefix_ci p' s'
  | _, _ => false
  end.

Definition is_upper_letter (c : ascii) : bool := let n := nat_of_ascii c in Nat.leb 65 n && Nat.leb n 90.

(** [ObNFMBase::parse_fmt]: the elements, each with the case of its first character ([None]: a character which
    starts no element) *)
Fixpoint nfm_parse (fuel : nat) (s : list ascii) : option (list (nfm_kind * bool)) :=
  match fuel with
  | O => Some nil
  | S fuel =>
    match s with
    | nil => Some nil
    | c :: _ =>
      match find (fun kw => ascii_prefix_ci (list_ascii_of_string (fst (fst kw))) s) nfm_keywords with
      | Some (w, k, _) =>
        match nfm_parse fuel (skipn (String.length w) s) with
        | Some r => Some ((k, is_upper_letter c) :: r)
        | None => None
        end
      | None => None
      end
    end
  end.

Definition nk_digit (k : nfm_kind) : bool := nk_eqb k NK_Zero || nk_eqb k NK_Nine.
Definition nk_currency (k : nfm_kind) : bool := nk_eqb k NK_C || nk_eqb k NK_L || nk_eqb k NK_U.
Definition nk_sign (k : nfm_kind) : bool := nk_eqb k NK_S || nk_eqb k NK_MI || nk_eqb k NK_PR.
(** the flag [NFM_TM_FLAG] is set by [TM] and [TM9], the group [TM_GROUP] is [TM], [TM9] and [TME] *)
Definition nk_tm_flag (k : nfm_kind) : bool := nk_eqb k NK_TM || nk_eqb k NK_TM9.
Definition nk_tm (k : nfm_kind) : bool := nk_tm_flag k || nk_eqb k NK_TME.

(** the place of a currency element ([C], [L], [U]) at [i]: 0 first (at the start, or after [FM] or [S]), 2 last
    (at the end, or before [MI], [PR] or [S]), 1 in the middle, where it is the decimal point *)
Definition nfm_cur_place (ks : list nfm_kind) (i : nat) : nat :=
  let prev := match i with O => None | S j => nth_error ks j end in
  let next := nth_error ks (S i) in
  if Nat.eqb i 0 || match prev with Some p => nk_eqb p NK_FM || nk_eqb p NK_S | None => false end then 0
  else match next with
       | None => 2
       | Some n => if nk_eqb n NK_MI || nk_eqb n NK_PR || nk_eqb n NK_S then 2 else 1
       end.

Definition nfm_is_dec (ks : list nfm_kind) (j : nat) : bool :=
  match nth_error ks j with
  | Some k => nk_eqb k NK_Period || nk_eqb k NK_D || (nk_currency k && Nat.eqb (nfm_cur_place ks j) 1)
  | None => false
  end.

(** [ObNFMDescPrepare::check_conflict_group] and the [check_elem_*_is_valid] functions: the element at [i] is
    valid after the elements before it *)
Definition nfm_valid_at (ks : list nfm_kind) (i : nat) : bool :=
  match nth_error ks i with
  | None => false
  | Some k =>
    let before := firstn i ks in
    let has f := nk_in f before in
    let rn := has NK_RN in
    let x := has NK_X in
    let tm := existsb nk_tm before in
    let grouping := has NK_Comma || has NK_Period in
    let iso := has NK_D || has NK_G in
    let currency := existsb nk_currency before in
    let sign := existsb nk_sign before in
    let digits := existsb nk_digit before in
    let dec := existsb (nfm_is_dec ks) (seq 0 i) in
    let last := Nat.eqb (S i) (List.length ks) in
    let prev := match i with O => None | S j => nth_error ks j end in
    let only (allowed : list nfm_kind) := forallb (fun b => nk_in b allowed) before in
    let middle_ok := negb (Nat.eqb (nfm_cur_place ks i) 1) || negb (dec || grouping || has NK_V) in
    match k with
    | NK_Zero | NK_Nine => negb (rn || tm) && negb (has NK_EEEE || x)
    | NK_Comma => negb (rn || iso || tm) && negb (negb digits || dec || has NK_EEEE || has NK_V)
    | NK_Period => negb (rn || iso || tm) && negb (dec || has NK_V || x)
    | NK_D => negb (rn || grouping || tm) && negb (dec || has NK_V || x)
    | NK_G => negb (rn || grouping || tm) && negb (negb digits || dec || has NK_V)
    | NK_Dollar => negb (has NK_Dollar || rn || x || currency || tm) && negb (has NK_EEEE)
    | NK_C => negb (rn || x || has NK_Dollar || currency || tm) && negb (has NK_EEEE) && middle_ok
    | NK_L => negb (rn || x || has NK_Dollar || currency || tm) && negb (has NK_C || has NK_EEEE) && middle_ok
    | NK_U => negb (rn || x || has NK_Dollar || currency || tm) && negb (has NK_U || has NK_EEEE) && middle_ok
    | NK_EEEE =>
      let digits_before_v := match find (fun j => match nth_error ks j with Some b => nk_eqb b NK_V | None => false end)
                                        (seq 0 i) with
                             | Some v => existsb nk_digit (firstn v ks)
                             | None => true
                             end in
      negb (has NK_EEEE || rn || x || tm) && negb (has NK_V && negb digits_before_v) && negb (has NK_Comma)
    | NK_RN => only (NK_FM :: nil)
    | NK_V => negb (has NK_V || rn || x || tm) && negb (dec || has NK_EEEE)
    | NK_X => only (NK_X :: NK_Zero :: NK_Nine :: NK_FM :: NK_Comma :: NK_G :: nil)
              && negb (match prev with Some p => nk_eqb p NK_Nine | None => false end)
    | NK_S => negb (rn || x || sign || tm)
              && (Nat.eqb i 0 || last || match prev with Some p => nk_eqb p NK_FM | None => false end)
    | NK_MI | NK_PR => negb (rn || x || sign || tm) && last
    | NK_B => negb (rn || x || tm) && negb (has NK_B || has NK_EEEE)
    | NK_TM | NK_TM9 | NK_TME => only (NK_FM :: nil)
    | NK_FM => Nat.eqb i 0
    end
  end.

(** [OBNFMDesc] *)
Record nfm_desc : Type := mk_nfm_desc {
  nd_kinds : list nfm_kind;
  nd_len : Z;             (* output_len_ *)
  nd_pre : Z;             (* pre_num_count_: the digits before the decimal point *)
  nd_post : Z;            (* post_num_count_ *)
  nd_dec : Z;             (* decimal_pos_ (a large number when there is none) *)
  nd_zstart : Z;          (* zero_start_ (-1 when there is no [0]) *)
  nd_zend : Z;            (* zero_end_ *)
  nd_multi : Z;           (* the digits after [V] *)
  nd_sign_last : bool;    (* [S] is the last element *)
  nd_cur_middle : bool;   (* the currency is the decimal point *)
  nd_xcount : Z;
  nd_up_x : bool;         (* the first [X] is in upper case *)
  nd_up_rn : bool
}.

Definition nfm_no_pos : Z := 2147483647.

Definition nfm_prepare (es : list (nfm_kind * bool)) : option nfm_desc :=
  let ks := map fst es in
  let n := List.length ks in
  if negb (forallb (nfm_valid_at ks) (seq 0 n)) then None else
  let idx := seq 0 n in
  let kind_at j := nth j ks NK_FM in
  let dec := match find (nfm_is_dec ks) idx with Some j => Z.of_nat j | None => nfm_no_pos end in
  let digit_idx := filter (fun j => nk_digit (kind_at j)) idx in
  let zero_idx := filter (fun j => nk_eqb (kind_at j) NK_Zero) idx in
  let pre := Z.of_nat (List.length (filter (fun j => Z.of_nat j <? dec) digit_idx)) in
  let post := Z.of_nat (List.length digit_idx) - pre in
  let multi := match find (fun j => nk_eqb (kind_at j) NK_V) idx with
               | Some v => Z.of_nat (List.length (filter (fun j => Nat.ltb v j) digit_idx))
               | None => 0 end in
  let width := fold_left (fun acc k => acc + nk_width k) ks 0 in
  let width := if nk_in NK_EEEE ks then width - pre + 1 else width in
  let width := if existsb nk_sign ks || nk_in NK_RN ks then width else width + 1 in
  let cur_middle := existsb (fun j => nk_currency (kind_at j) && Nat.eqb (nfm_cur_place ks j) 1) idx in
  Some (mk_nfm_desc ks width pre post dec
          (match zero_idx with j :: _ => Z.of_nat j | nil => -1 end)
          (match rev zero_idx with j :: _ => Z.of_nat j | nil => -1 end)
          multi
          (match rev ks with k :: _ => nk_eqb k NK_S | nil => false end)
          cur_middle
          (Z.of_nat (List.length (filter (fun k => nk_eqb k NK_X) ks)))
          (match find (fun e => nk_eqb (fst e) NK_X) es with Some (_, u) => u | None => false end)
          (match find (fun e => nk_eqb (fst e) NK_RN) es with Some (_, u) => u | None => false end)).

Definition nd_has (d : nfm_desc) (k : nfm_kind) : bool := nk_in k (nd_kinds d).

Definition ascii_is_digit (c : ascii) : bool := let n := nat_of_ascii c in Nat.leb 48 n && Nat.leb n 57.

(** [ObNFMBase::is_zero]: only [-], [.] and [0] *)
Definition nfm_is_zero (s : list ascii) : bool :=
  forallb (fun c => Ascii.eqb c "-"%char || Ascii.eqb c "."%char || Ascii.eqb c "0"%char) s.

(** [ObNFMBase::get_integer_part_len] *)
Fixpoint nfm_int_len (appear : bool) (s : list ascii) : Z :=
  match s with
  | nil => 0
  | c :: r => if ascii_is_digit c then 1 + nfm_int_len true r
              else if Ascii.eqb c "."%char || Ascii.eqb c "E"%char then 0
              else if appear && negb (Ascii.eqb c ","%char) then 0
              else nfm_int_len appear r
  end.

Definition chars (s : string) : list ascii := list_ascii_of_string s.

(** the text of [q] with exactly [s] decimals, rounded half away from zero ([ObNumber::format_v2],
    [wide::to_string] after [do_round_decimalint]) *)
Definition nfm_fixed (q : Qc) (s : Z) : list ascii := chars (dec_text q (Z.to_nat s)).

(** [ObNFMBase::cast_obj_to_num_str]: the value [q] with [s] decimals; a zero is written by the format ([-0.4]
    with ['0000'] is [-0000]); otherwise the leading zeros are removed ([0.5] is [.5]) *)
Definition nfm_num_str (d : nfm_desc) (q : Qc) (s : Z) : list ascii :=
  let t := nfm_fixed q s in
  if nfm_is_zero t then
    (if Qc_lt_bool q (Qc_of_Z 0) then chars "-" else nil)
    ++ (if negb (nd_pre d =? 0) && (nd_post d =? 0) then chars "0"
        else if nd_has d NK_FM && negb (nd_pre d =? 0) && negb (nd_post d =? 0) then chars "0" else nil)
    ++ chars "."
    ++ (if negb (nd_post d =? 0) && negb (nd_has d NK_FM && (nd_zend d <? nd_dec d)) then chars "0" else nil)
  else
    match t with
    | c :: r => if Ascii.eqb c "-"%char then c :: (match r with "0"%char :: r' => r' | _ => r end)
                else match t with "0"%char :: r' => r' | _ => t end
    | nil => nil
    end.

(** the decimal exponent of a positive rational: [10^e <= q < 10^(e+1)] *)
Definition qc_exp10 (q : Qc) : Z :=
  let n := Qnum q in
  let d := Zpos (Qden q) in
  let ndig (z : Z) := Z.of_nat (String.length (string_of_Z z)) in
  let e0 := ndig n - ndig d in
  if Z.leb (d * 10 ^ Z.max 0 e0) (n * 10 ^ Z.max 0 (- e0)) then e0 else e0 - 1.

(** [ObNFMBase::num_str_to_sci] (not [TM]): the mantissa has one digit before the point and [s] after, the
    next digit rounds it half up; the sign of the exponent is that before the rounding ([0.999] with
    ['9EEEE'] is [1E-00]); [z] is the text of a zero ([cast_obj_to_num_str]) *)
Definition nfm_sci (q : Qc) (s : Z) (z : list ascii) : list ascii :=
  if Qc_eq_bool q (Qc_of_Z 0) then z ++ chars "E+00" else
  let neg := Qc_lt_bool q (Qc_of_Z 0) in
  let a := qc_abs q in
  let e := qc_exp10 a in
  (* the digits of [a / 10^e * 10^s], rounded half up on the next digit *)
  let scaled := Qcmult a (Q2Qc (Qmake (10 ^ Z.max 0 (s - e)) (Z.to_pos (10 ^ Z.max 0 (e - s))))) in
  let m := Qc_round scaled in
  let carry := m >=? 10 ^ (s + 1) in
  let m := if carry then m / 10 else m in
  let e' := if Z.ltb e 0 then (if carry then - e - 1 else - e) else (if carry then e + 1 else e) in
  let ds := string_of_Z m in
  (if neg then chars "-" else nil)
  ++ chars (substring 0 1 ds) ++ (if s =? 0 then nil else chars "." ++ chars (substring 1 (Z.to_nat s) ds))
  ++ chars "E" ++ chars (if Z.ltb e 0 then "-" else "+") ++ chars (Temporal.pad 2 e').

(** [ObNFMToChar::process_output_fmt] *)
Fixpoint nfm_emit (d : nfm_desc) (cur : list ascii) (int_len : Z) (i : nat) (ks : list nfm_kind)
         (s : list ascii) (skip : Z) (appear : bool) (trav : Z) : option (list ascii) :=
  let eeee := nd_has d NK_EEEE in
  let zi := Z.of_nat i in
  let head_digit := match s with c :: _ => ascii_is_digit c | nil => false end in
  match ks with
  | nil => Some nil
  | k :: ks' =>
    let next := nfm_emit d cur int_len (S i) ks' in
    let sep (c : ascii) :=
      if (if eeee then negb appear || (trav >? int_len)
          else negb appear || ((skip >? 0) && ((nd_zstart d <? 0) || (nd_zstart d >? zi))))
      then next s skip appear trav
      else option_map (cons c) (next s skip appear trav) in
    let point (c : ascii) :=
      option_map (cons c) (next (match s with "."%char :: r => r | _ => s end) skip appear trav) in
    match k with
    | NK_Comma | NK_G => sep ","%char
    | NK_Period | NK_D => point "."%char
    | NK_Zero | NK_Nine =>
      if eeee then
        if trav >=? int_len then next s skip appear (trav + 1)
        else match s with
             | c :: r => if ascii_is_digit c then option_map (cons c) (next r skip true (trav + 1)) else None
             | nil => None
             end
      else if skip >? 0 then
        if nk_eqb k NK_Zero || ((0 <=? nd_zstart d) && (nd_zstart d <? zi))
        then option_map (cons "0"%char) (next s (skip - 1) true (trav + 1))
        else next s (skip - 1) appear (trav + 1)
      else if negb head_digit then
        if nk_eqb k NK_Zero || negb (nd_has d NK_FM) || ((0 <=? nd_zend d) && (nd_zend d >? zi))
        then option_map (cons "0"%char) (next s skip true (trav + 1))
        else next s skip appear (trav + 1)
      else match s with
           | c :: r => option_map (cons c) (next r skip true (trav + 1))
           | nil => None
           end
    | NK_C | NK_L | NK_U =>
      let s' := if nd_cur_middle d then match s with "."%char :: r => r | _ => s end else s in
      option_map (app cur) (next s' skip appear trav)
    | NK_EEEE => option_map (app s) (next nil skip appear trav)
    | _ => next s skip appear trav
    end
  end.

Definition spaces (n : Z) : list ascii := List.repeat " "%char (Z.to_nat n).

(** [ObNFMBase::process_fillmode]: right-justified in the width, unless [FM], [TM] or [TME] *)
Definition nfm_fill (d : nfm_desc) (out : list ascii) : list ascii :=
  if nd_has d NK_FM || existsb nk_tm (nd_kinds d) then out
  else spaces (nd_len d - Z.of_nat (List.length out)) ++ out.

Definition nfm_currency (d : nfm_desc) : list ascii :=
  if nd_has d NK_C then chars "USD" else if nd_has d NK_L || nd_has d NK_U then chars "$" else nil.

Definition nfm_output (d : nfm_desc) (str : list ascii) (int_len : Z) : option (list ascii) :=
  let neg := match str with "-"%char :: _ => true | _ => false end in
  let s := if neg then tl str else str in
  let signs := existsb nk_sign (nd_kinds d) in
  let lead := if signs then
                if nd_has d NK_S && negb (nd_sign_last d) then (if neg then chars "-" else chars "+")
                else if nd_has d NK_PR then (if neg then chars "<" else nil) else nil
              else if neg then chars "-" else nil in
  let lead := lead ++ (if nd_has d NK_Dollar then chars "$" else nil) in
  match nfm_emit d (nfm_currency d) int_len 0 (nd_kinds d) s (nd_pre d - int_len) false 0 with
  | None => None
  | Some body =>
    let trail := if signs then
                   if nd_has d NK_S && nd_sign_last d then (if neg then chars "-" else chars "+")
                   else if nd_has d NK_PR then (if neg then chars ">" else chars " ")
                   else if nd_has d NK_MI then (if neg then chars "-" else chars " ") else nil
                 else nil in
    let out := lead ++ body ++ trail in
    let out := if nd_has d NK_B && nfm_is_zero str
               then (if nd_has d NK_FM then nil else spaces (nd_len d)) else out in
    if Z.of_nat (List.length out) >? nd_len d then None else Some (nfm_fill d out)
  end.

Definition hashes (d : nfm_desc) : list ascii := List.repeat "#"%char (Z.to_nat (nd_len d)).

(** Roman numerals ([ObNFMBase::int_to_roman_str]) *)
Definition roman_digit (one five ten : string) (n : Z) : string :=
  match n with
  | 1 => one | 2 => one ++ one | 3 => one ++ one ++ one | 4 => one ++ five | 5 => five
  | 6 => five ++ one | 7 => five ++ one ++ one | 8 => five ++ one ++ one ++ one | 9 => one ++ ten
  | _ => "" end%string.

Definition roman (n : Z) : string :=
  (string_of_list_ascii (List.repeat "M"%char (Z.to_nat (n / 1000)))
   ++ roman_digit "C" "D" "M" (n / 100 mod 10) ++ roman_digit "X" "L" "C" (n / 10 mod 10)
   ++ roman_digit "I" "V" "X" (n mod 10))%string.

Fixpoint hex_digits (fuel : nat) (n : Z) (up : bool) : list ascii :=
  match fuel with
  | O => nil
  | S fuel =>
    let c := ascii_of_nat (let r := Z.to_nat (n mod 16) in
                           if Nat.ltb r 10 then 48 + r else (if up then 55 else 87) + r) in
    if n <? 16 then c :: nil else hex_digits fuel (n / 16) up ++ c :: nil
  end.

(** the text of a number for [TM] and [TME]: its shortest decimal ([ObNumber::format_v2] with no scale) *)
Definition nfm_tm_text (q : Qc) : list ascii := chars (dec_text q (qc_scale q)).

(** [num_str_to_sci] for [TM] and [TME]: every digit, the trailing zeros removed ([1200] is [1.2E+03]) *)
Fixpoint strip_trailing_zeros (fuel : nat) (m : Z) : Z :=
  match fuel with
  | O => m
  | S fuel => if (m mod 10 =? 0) && (m >? 0) then strip_trailing_zeros fuel (m / 10) else m
  end.

Definition nfm_sci_tm (q : Qc) : list ascii :=
  if Qc_eq_bool q (Qc_of_Z 0) then chars "0E+00" else
  let a := qc_abs q in
  let e := qc_exp10 a in
  let s := Z.of_nat (qc_scale a) + e in
  let m := Qc_round (Qcmult a (Q2Qc (Qmake (10 ^ Z.max 0 (s - e)) (Z.to_pos (10 ^ Z.max 0 (e - s)))))) in
  let ds := string_of_Z (strip_trailing_zeros 100 m) in
  (if Qc_lt_bool q (Qc_of_Z 0) then chars "-" else nil)
  ++ chars (substring 0 1 ds)
  ++ (if Nat.leb (String.length ds) 1 then nil else chars "." ++ chars (substring 1 (String.length ds) ds))
  ++ chars "E" ++ chars (if Z.ltb e 0 then "-" else "+") ++ chars (Temporal.pad 2 (Z.abs e)).

(** [ObNFMToChar::process_fmt_conv]: [q] the value ([dbl] when it is a double, whose integer rounding is then
    [rint]) *)
Definition nfm_to_char (fmt : string) (q : Qc) (dbl : bool) : value :=
  let err := Value_Err "invalid number format model" in
  let s := chars fmt in
  match nfm_parse (List.length s) s with
  | None => err
  | Some es =>
    match nfm_prepare es with
    | None => err
    | Some d =>
      let out (l : list ascii) := Value_string (Some (string_of_list_ascii l)) in
      let round0 (x : Qc) := if dbl then qc_half_even x else Qc_round x in
      if nd_has d NK_RN then
        let n := round0 q in
        if (n <? 1) || (n >? 3999) then out (hashes d) else
        let r := roman n in
        out (nfm_fill d (chars (if nd_up_rn d then r else string_map lower_ascii r)))
      else if nd_has d NK_X then
        let n := Qc_round q in
        if (n <? 0) then out (hashes d)
        else if negb (forallb (fun k => nk_in k (NK_X :: NK_Zero :: NK_Nine :: NK_FM :: nil)) (nd_kinds d)) then err
        else
          let h := hex_digits 64 n (nd_up_x d) in
          let valid := nd_xcount d + nd_pre d in
          if Z.of_nat (List.length h) >? valid then out (hashes d)
          else let h := if nd_has d NK_Zero then List.repeat "0"%char (Z.to_nat (valid - Z.of_nat (List.length h))) ++ h else h in
               out (nfm_fill d h)
      else if existsb nk_tm_flag (nd_kinds d) then
        let t := nfm_tm_text q in
        out (if Nat.leb (List.length t) 64 then t else nfm_sci_tm q)
      else if nd_has d NK_TME then out (nfm_sci_tm q)
      else
        let mul := Qc_of_Z (round0 (Qcmult q (Qc_of_Z (10 ^ nd_multi d)))) in
        if nd_has d NK_EEEE && (nd_pre d <? 1) then err else
        let str := if nd_has d NK_EEEE then
                     if nd_has d NK_V then nfm_sci mul (nd_post d) (chars "0")
                     else nfm_sci q (nd_post d) (nfm_num_str d (Qc_of_Z 0) 0)
                   else if nd_has d NK_V then chars (string_of_Z (Qc_round mul))
                   else nfm_num_str d q (nd_post d) in
        let il := nfm_int_len false str in
        if negb (nfm_is_zero str) && (il >? nd_pre d) then out (hashes d)
        else match nfm_output d str il with Some o => out o | None => err end
    end
  end.
(** *** Datetime format models ([ObDFMUtil::parse_datetime_format_string], [ob_time_to_str_by_dfm_elems])

    The elements of [ObDFMFlag::PATTERN]; an element is the longest which matches (ignoring the case), the
    first of the table among those of the same length. Between the elements, the characters which are neither
    letters nor digits (ASCII) are copied; a text in double quotes is copied without them. *)
Definition dfm_patterns : list string :=
  "AD" :: "A.D." :: "BC" :: "B.C." :: "CC" :: "SCC" :: "D" :: "DAY" :: "DD" :: "DDD" :: "DY" :: "FF1" :: "FF2"
  :: "FF3" :: "FF4" :: "FF5" :: "FF6" :: "FF7" :: "FF8" :: "FF9" :: "FF" :: "HH" :: "HH24" :: "HH12" :: "IW" :: "I"
  :: "IY" :: "IYY" :: "IYYY" :: "MI" :: "MM" :: "MONTH" :: "MON" :: "AM" :: "A.M." :: "PM" :: "P.M." :: "Q" :: "RR"
  :: "RRRR" :: "SS" :: "SSSSS" :: "WW" :: "W" :: "Y,YYY" :: "YEAR" :: "SYEAR" :: "YYYY" :: "SYYYY" :: "YYY" :: "YY"
  :: "Y" :: "DS" :: "DL" :: "TZH" :: "TZM" :: "TZD" :: "TZR" :: "X" :: "J" :: "FM" :: nil.

(** an element of a format: a pattern (in upper case) with the case of its first two characters, or a literal *)
Inductive dfm_elem : Type :=
| DE_Pat : string -> bool -> bool -> dfm_elem
| DE_Lit : list ascii -> dfm_elem
| DE_Sep : list ascii -> dfm_elem.

Definition dfm_is_sep (c : ascii) : bool :=
  let n := nat_of_ascii c in
  Nat.ltb n 128 && negb (Nat.eqb n 34) && negb (ascii_is_digit c)
  && negb (Nat.leb 65 n && Nat.leb n 90) && negb (Nat.leb 97 n && Nat.leb n 122).

Fixpoint dfm_take_while (f : ascii -> bool) (s : list ascii) : list ascii * list ascii :=
  match s with
  | c :: r => if f c then let (a, b) := dfm_take_while f r in (c :: a, b) else (nil, s)
  | nil => (nil, nil)
  end.

Fixpoint dfm_parse (fuel : nat) (s : list ascii) : option (list dfm_elem) :=
  match fuel with
  | O => Some nil
  | S fuel =>
    match s with
    | nil => Some nil
    | c :: r =>
      if dfm_is_sep c then
        let (sep, rest) := dfm_take_while dfm_is_sep s in
        option_map (cons (DE_Sep sep)) (dfm_parse fuel rest)
      else if Ascii.eqb c """"%char then
        let (lit, rest) := dfm_take_while (fun x => negb (Ascii.eqb x """"%char)) r in
        option_map (cons (DE_Lit lit)) (dfm_parse fuel (match rest with _ :: r' => r' | nil => nil end))
      else
        let best := fold_left (fun (acc : option string) p =>
                                 if ascii_prefix_ci (chars p) s
                                    && match acc with Some a => Nat.ltb (String.length a) (String.length p) | None => true end
                                 then Some p else acc) dfm_patterns None in
        match best with
        | Some p =>
          let up1 := is_upper_letter c in
          let up2 := match r with c2 :: _ => is_upper_letter c2 | nil => false end in
          option_map (cons (DE_Pat p up1 up2)) (dfm_parse fuel (skipn (String.length p) s))
        | None => None
        end
    end
  end.

(** the parts of the value ([ObTime]): year, month, day, day of the week (Monday 1 ... Sunday 7; 0 for a
    time), day of the year, days from 1970-01-01, hours, minutes, seconds, microseconds, fractional digits,
    whether it is a time (whose date is [0000-00-00]) *)
Record dfm_time : Type := mk_dfm_time {
  dt_year : Z; dt_mon : Z; dt_mday : Z; dt_wday : Z; dt_yday : Z; dt_date : Z;
  dt_hour : Z; dt_min : Z; dt_sec : Z; dt_usec : Z; dt_scale : Z; dt_is_time : bool }.

Definition dfm_of_value (v : value) : option dfm_time :=
  match temporal_parts v with
  | Some (0%nat, d, _) =>
    let '(y, m, dd) := civil_from_days d in
    Some (mk_dfm_time y m dd (iso_weekday d) (day_of_year d) d 0 0 0 0 0 false)
  | Some (2%nat, t, f) =>
    let d := ts_days t in
    let u := ts_usec t in
    let '(y, m, dd) := civil_from_days d in
    Some (mk_dfm_time y m dd (iso_weekday d) (day_of_year d) d (u / 3600000000) (u / 60000000 mod 60)
                      (u / 1000000 mod 60) (u mod 1000000) (Z.of_nat f) false)
  | Some (1%nat, u, f) =>
    let a := Z.abs u in
    Some (mk_dfm_time 0 0 0 0 0 0 (a / 3600000000) (a / 60000000 mod 60) (a / 1000000 mod 60) (a mod 1000000)
                      (Z.of_nat f) true)
  | _ => None
  end.

Definition wday_names : list string :=
  "null" :: "Monday" :: "Tuesday" :: "Wednesday" :: "Thursday" :: "Friday" :: "Saturday" :: "Sunday" :: nil.
Definition wday_abbr : list string := "null" :: "Mon" :: "Tue" :: "Wed" :: "Thu" :: "Fri" :: "Sat" :: "Sun" :: nil.
Definition mon_names : list string :=
  "null" :: "January" :: "February" :: "March" :: "April" :: "May" :: "June" :: "July" :: "August" :: "September"
  :: "October" :: "November" :: "December" :: nil.
Definition mon_abbr : list string :=
  "null" :: "Jan" :: "Feb" :: "Mar" :: "Apr" :: "May" :: "Jun" :: "Jul" :: "Aug" :: "Sep" :: "Oct" :: "Nov" :: "Dec" :: nil.

(** [ObDFMUtil::special_mode_sprintf]: the case of the element (both first characters in upper case: all; the
    first: only the first letter; otherwise none), padded with spaces to [pad] (a name longer fails) *)
Definition dfm_cased (all first : bool) (s : string) (pad : Z) : option (list ascii) :=
  let l := chars s in
  let cased := if all then map Temporal.upper_ascii l
               else if first then match map lower_ascii l with c :: r => Temporal.upper_ascii c :: r | nil => nil end
               else map lower_ascii l in
  if (0 <? pad) && (pad <? Z.of_nat (List.length l)) then None
  else Some (cased ++ spaces (pad - Z.of_nat (List.length l))).

(** [data_fmt_nd]: [n] digits with leading zeros (none with [FM]); more digits fail *)
Definition dfm_nd (n : Z) (x : Z) (fm : bool) : option (list ascii) :=
  let t := chars (string_of_Z x) in
  if Z.of_nat (List.length t) >? n then None
  else Some (if fm then t else List.repeat "0"%char (Z.to_nat (n - Z.of_nat (List.length t))) ++ t).

Definition dfm_d (x : Z) : option (list ascii) := Some (chars (string_of_Z x)).

Definition opt_app (a b : option (list ascii)) : option (list ascii) :=
  match a, b with Some x, Some y => Some (x ++ y) | _, _ => None end.

(** one element; [Err] for the elements which fail: [None] is an invalid format ([OB_INVALID_DATE_FORMAT],
    [OB_INVALID_ARGUMENT]), [Some m] another error *)
Inductive dfm_res : Type := DR_Ok : list ascii -> dfm_res | DR_Err : string -> dfm_res.

Definition dfm_one (t : dfm_time) (fm : bool) (p : string) (all first : bool) : dfm_res :=
  let y := dt_year t in
  let of (o : option (list ascii)) := match o with Some l => DR_Ok l | None => DR_Err "Invalid argument" end in
  let iso := if dt_is_time t then (0, 1) else iso_week_year (dt_date t) in
  let iy := fst iso in
  let name (tbl : list string) (i : Z) (pad : Z) := of (dfm_cased all first (nth (Z.to_nat i) tbl "null") pad) in
  let h12 := let h := dt_hour t mod 12 in if Z.eqb h 0 then 12 else h in
  let ff (n : Z) := dfm_nd n (dt_usec t / 10 ^ (6 - n)) false in
  match p with
  | "AD" | "BC" => of (dfm_cased all first (if Z.ltb 0 y then "AD" else "BC") (-1))
  | "A.D." | "B.C." => of (dfm_cased first first (if Z.ltb 0 y then "A.D." else "B.C.") (-1))
  | "CC" => of (dfm_nd 2 ((Z.abs y + 99) / 100) fm)
  | "SCC" => of (opt_app (Some (chars (if Z.ltb 0 y then " " else "-"))) (dfm_nd 2 ((Z.abs y + 99) / 100) fm))
  | "D" => of (dfm_d (dt_wday t mod 7 + 1))
  | "DAY" => name wday_names (dt_wday t) (if fm then -1 else 9)
  | "DD" => of (dfm_nd 2 (dt_mday t) fm)
  | "DDD" => of (dfm_nd 3 (dt_yday t) fm)
  | "DY" => name wday_abbr (dt_wday t) (if fm then -1 else 3)
  | "DS" => of (opt_app (dfm_nd 2 (dt_mon t) (negb fm)) (opt_app (Some (chars "/"))
               (opt_app (dfm_nd 2 (dt_mday t) (negb fm)) (opt_app (Some (chars "/")) (dfm_nd 4 y (negb fm))))))
  | "DL" => of (opt_app (Some (chars (nth (Z.to_nat (dt_wday t)) wday_names "null" ++ ", "
                                      ++ nth (Z.to_nat (dt_mon t)) mon_names "null" ++ " ")%string))
               (opt_app (dfm_nd 2 (dt_mday t) (negb fm)) (opt_app (Some (chars ", ")) (dfm_nd 4 y (negb fm)))))
  | "FF" => if Z.eqb (dt_scale t) 0 then DR_Ok nil else of (dfm_nd (dt_scale t) (dt_usec t / 10 ^ (6 - dt_scale t)) fm)
  | "FF1" => of (ff 1) | "FF2" => of (ff 2) | "FF3" => of (ff 3) | "FF4" => of (ff 4) | "FF5" => of (ff 5)
  | "FF6" => of (ff 6)
  | "HH" | "HH12" => of (dfm_nd 2 h12 fm)
  | "HH24" => of (dfm_nd 2 (dt_hour t) fm)
  | "IW" => of (dfm_nd 2 (snd iso) fm)
  | "J" => if Z.ltb (dt_date t) (-62091) then DR_Err "Not supported feature or function"
           else of (dfm_nd 7 (2378497 + dt_date t + 62091) fm)
  | "MI" => of (dfm_nd 2 (dt_min t) fm)
  | "MM" => of (dfm_nd 2 (dt_mon t) fm)
  | "MONTH" => name mon_names (dt_mon t) (if fm then -1 else 9)
  | "MON" => name mon_abbr (dt_mon t) (if fm then -1 else 3)
  | "AM" | "PM" => of (dfm_cased all first (if Z.leb 12 (dt_hour t) then "PM" else "AM") (-1))
  | "A.M." | "P.M." => of (dfm_cased first first (if Z.leb 12 (dt_hour t) then "P.M." else "A.M.") (-1))
  | "Q" => of (dfm_d ((dt_mon t + 2) / 3))
  | "RR" => of (dfm_nd 2 (Z.rem y 100) fm)
  | "RRRR" => of (dfm_nd 4 y fm)
  | "SS" => of (dfm_nd 2 (dt_sec t) fm)
  | "SSSSS" => of (dfm_nd 5 (dt_hour t * 3600 + dt_min t * 60 + dt_sec t) fm)
  | "WW" => of (dfm_nd 2 (Z.quot (dt_yday t - 1) 7 + 1) fm)
  | "W" => of (dfm_d (Z.quot (dt_mday t - 1) 7 + 1))
  | "Y,YYY" => of (opt_app (dfm_d (Z.abs y / 1000)) (opt_app (Some (chars ",")) (dfm_nd 3 (Z.abs y mod 1000) fm)))
  | "YEAR" | "SYEAR" => DR_Err "Not supported feature or function"
  | "SYYYY" => of (opt_app (Some (chars (if Z.ltb y 0 then "-" else " "))) (dfm_nd 4 (Z.abs y) fm))
  | "YYYY" => of (dfm_nd 4 (Z.abs y) fm)
  | "YYY" => of (dfm_nd 3 (Z.abs (Z.rem y 1000)) fm)
  | "YY" => of (dfm_nd 2 (Z.abs (Z.rem y 100)) fm)
  | "Y" => of (dfm_nd 1 (Z.abs (Z.rem y 10)) fm)
  | "IYYY" => of (dfm_nd 4 (Z.abs iy) fm)
  | "IYY" => of (dfm_nd 3 (Z.abs (Z.rem iy 1000)) fm)
  | "IY" => of (dfm_nd 2 (Z.abs (Z.rem iy 100)) fm)
  | "I" => of (dfm_nd 1 (Z.abs (Z.rem iy 10)) fm)
  | "X" => DR_Ok (if Z.ltb 0 (dt_scale t) then chars "." else nil)
  | _ => DR_Err "Incorrect value"
  end%string.

Fixpoint dfm_print (t : dfm_time) (fm : bool) (es : list dfm_elem) : dfm_res :=
  match es with
  | nil => DR_Ok nil
  | DE_Sep l :: r | DE_Lit l :: r =>
    match dfm_print t fm r with DR_Ok o => DR_Ok (l ++ o) | e => e end
  | DE_Pat p u1 u2 :: r =>
    if String.eqb p "FM" then dfm_print t true r else
    match dfm_one t fm p (u1 && u2) u1 with
    | DR_Ok o => match dfm_print t fm r with DR_Ok o' => DR_Ok (o ++ o') | e => e end
    | e => e
    end
  end.

(** a format of more than 78 characters, or a result of more than 100, fails *)
Definition dfm_to_char (fmt : string) (t : dfm_time) : value :=
  let s := chars fmt in
  if Nat.ltb 78 (List.length s) then Value_Err "date format is too long for internal buffer" else
  match dfm_parse (List.length s) s with
  | None => Value_Err "Incorrect value"
  | Some es =>
    match dfm_print t false es with
    | DR_Ok o => if Nat.ltb 100 (List.length o) then Value_Err "date format is too long for internal buffer"
                 else Value_string (Some (string_of_list_ascii o))
    | DR_Err m => Value_Err m
    end
  end.

(** [TO_CHAR]: [concat] gives the text of a value (the one-argument form) *)
Definition ob_to_char (concat : list value -> value) (l : list value) : value :=
  let num_of (v : value) : option (Qc * bool) :=
    match v with
    | Value_F (Some (q, k)) =>
      if Nat.leb (Nat.div (Nat.modulo k 10) 2) 1 then
        (* a double is first written with its shortest digits ([ob_gcvt_strict]) *)
        let (dd, e) := IEEE.shortest (if Nat.odd k then IEEE.binary32 else IEEE.binary64) q in
        let a := Q2Qc (if Z.leb 0 e then Qmake (dd * 10 ^ e) 1 else Qmake dd (Z.to_pos (10 ^ (- e)))) in
        Some (if Qc_lt_bool q (Qc_of_Z 0) then Qcopp a else a, true)
      else None
    | _ => match lenient v with Some n => Some (Qc_of_num n, false) | None => None end
    end in
  match l with
  | v :: nil => if is_null v then Value_string None
                else match v with Value_string _ => v | _ => concat (v :: nil) end
  | v :: f :: nil =>
    if is_null v || is_null f then Value_string None else
    match text_of f with
    | None => Value_string None
    | Some fmt =>
      match dfm_of_value v with
      | Some t => if String.eqb fmt "" then concat (v :: nil) else dfm_to_char fmt t
      | None => if String.eqb fmt "" then Value_Err "Invalid argument" else
                match num_of v with
                | Some (q, d) => nfm_to_char fmt q d
                | None => Value_Err "invalid number format model"
                end
      end
    end
  | _ => Value_Err "wrong number of arguments"
  end.


(** ** [JSON_VALUE] and [JSON_QUERY] of the MySQL mode ([ob_expr_json_value.cpp], [ob_expr_json_query.cpp])

    The translator gives the clauses as arguments: [JSON_VALUE (doc, path, returning, on_empty, empty_default,
    on_error, error_default)] and [JSON_QUERY (doc, path, returning, on_empty, _, on_error, _, wrapper, flags)],
    where a clause is [""] when it is absent. An invalid document, several values without a wrapper, and a
    value which does not convert to the returned type are errors which [ON ERROR] handles (NULL by default); an
    invalid path is always an error, and so is [ERROR ON EMPTY] when nothing is found. *)

(** a string of digits with an optional sign *)
Definition ob_int_text (s : string) : option Z :=
  let l := chars s in
  let '(neg, ds) := match l with "-"%char :: r => (true, r) | "+"%char :: r => (false, r) | _ => (false, l) end in
  if negb (forallb ascii_is_digit ds) || Nat.eqb (List.length ds) 0 then None else
  let z := fold_left (fun acc c => acc * 10 + (Z.of_nat (nat_of_ascii c) - 48)) ds 0 in
  Some (if neg then - z else z).

(** a decimal number with an optional sign and point, without exponent *)
Definition ob_dec_text (s : string) : option Qc :=
  let l := chars s in
  let body := match l with "-"%char :: r | "+"%char :: r => r | _ => l end in
  if negb (forallb (fun c => ascii_is_digit c || Ascii.eqb c "."%char) body)
     || Nat.ltb 1 (List.length (filter (fun c => Ascii.eqb c "."%char) body))
     || negb (existsb ascii_is_digit body) then None
  else let (n, ok) := parse_number s in if ok then Some (Qc_of_num n) else None.

(** the value of a JSON number *)
Definition jnum_q (t : string) : option Qc :=
  let (n, ok) := parse_number t in if ok then Some (Qc_of_num n) else None.

(** [p] and [s] of [DECIMAL(p,s)], [DECIMAL(p)], [DECIMAL] *)
Definition ob_dec_spec (t : string) : option (Z * Z) :=
  let inner := substring 8 (String.length t - 9) t in
  if String.eqb t "DECIMAL" then Some (10, 0) else
  match index 0 "," inner with
  | Some i => match ob_int_text (substring 0 i inner), ob_int_text (substring (S i) (String.length inner - S i) inner) with
              | Some p, Some s => Some (p, s) | _, _ => None end
  | None => match ob_int_text inner with Some p => Some (p, 0) | None => None end
  end.

(** the text of the double nearest to a JSON number *)
Definition ob_jdbl (t : string) : string :=
  let (n, _) := parse_number t in
  match text_of (my_double (value_of_num n)) with
  | Some u => if existsb (fun c => Ascii.eqb c "."%char || Ascii.eqb c "e"%char) (chars u) then u else u ++ ".0"
  | None => t
  end%string.

(** the numbers of a document as the server keeps them ([ob_json_parse.cpp], [print_double] of
    [ob_json_base.cpp]): an integer in the range of [BIGINT] or [BIGINT UNSIGNED] as it is, any other number as a
    double, printed as the server prints a double, with [".0"] when it has neither a point nor an exponent
    ([1.50] is [1.5], [1e2] is [100.0], [1e15] is [1e15]) *)
Definition ob_jnum (t : string) : json :=
  match ob_int_text t with
  | Some z => if (z <? -9223372036854775808) || (z >? 18446744073709551615) then JNum (ob_jdbl t) else JNum t
  | None => JNum (ob_jdbl t)
  end.

Fixpoint ob_jnorm (j : json) : json :=
  match j with
  | JNum t => ob_jnum t
  | JArr l => JArr (map ob_jnorm l)
  | JObj l => JObj (map (fun kv => (fst kv, ob_jnorm (snd kv))) l)
  | _ => j
  end.

(** the conversion of the value found to the returned type; [None] is an error, [Some None] a type which is not
    modelled *)
Definition ob_json_cast (ret : string) (j : json) : option value :=
  let text := my_json_unquote (VJ 0 (ob_jnorm j)) in
  let num := match j with
             | JNum t => jnum_q t
             | JBool b => Some (Qc_of_Z (if b then 1 else 0))
             | _ => None end in
  let int_of (unsigned : bool) :=
      let z := match j with
               | JStr s => ob_int_text s
               | JNum t => match ob_int_text t, num with
                           | Some z, _ => Some z
                           | None, Some q => Some (qc_half_even (dbl (this q)))
                           | None, None => None end
               | _ => match num with Some q => Some (Qc_round q) | None => None end end in
      match z with
      | Some z => if (if unsigned then (z <? 0) || (z >? 18446744073709551615)
                      else (z <? -9223372036854775808) || (z >? 9223372036854775807)) then None
                  else Some (Value_Z (Some z))
      | None => None end in
  if String.eqb ret "" || String.eqb ret "CHAR" then Some text
  else if String.eqb ret "JSON" then Some (VJ 0 (ob_jnorm j))
  else if String.eqb ret "SIGNED" then int_of false
  else if String.eqb ret "UNSIGNED" then int_of true
  else if String.eqb ret "DOUBLE" then
    match j with
    | JStr s => let (n, ok) := parse_number s in if ok then Some (my_double (value_of_num n)) else None
    | _ => match num with Some q => Some (my_double (Value_Q (Some q))) | None => None end
    end
  else if String.prefix "DECIMAL" ret then
    match ob_dec_spec ret with
    | Some (p, s) =>
      let q := match j with JStr t => ob_dec_text t | _ => num end in
      match q with
      | Some q => let r := dec_round q (Z.to_nat s) in
                  if negb (Qc_lt_bool (qc_abs r) (Qc_of_Z (10 ^ (p - s)))) then None
                  else Some (VDec r (Z.to_nat p) (Z.to_nat s))
      | None => None
      end
    | None => None
    end
  else if String.prefix "CHAR(" ret then
    match ob_int_text (substring 5 (String.length ret - 6) ret), text with
    | Some n, Value_string (Some t) => if Z.of_nat (String.length t) >? n then None else Some text
    | _, _ => None
    end
  else Some (Value_Err "JSON_VALUE: this returned type is not modelled").

Definition ob_json_value (l : list value) : value :=
  match l with
  | doc :: path :: rt :: em :: ed :: erm :: erd :: nil =>
    let ret := match text_of rt with Some t => t | None => "" end in
    let mode (v : value) := match text_of v with Some t => t | None => "" end in
    let conv (d : value) := if is_null d then Value_string None else
                            match ob_json_cast ret (my_json_of_value d) with Some v => v | None => Value_Err "Incorrect value" end in
    let on_error (msg : string) :=
        if String.eqb (mode erm) "ERROR" then Value_Err msg
        else if String.eqb (mode erm) "DEFAULT" then conv erd else Value_string None in
    if is_null path then Value_string None else
    match my_json_doc doc with
    | None => on_error "Invalid JSON text in argument."
    | Some None => Value_string None
    | Some (Some d) =>
      match text_of path with
      | None => Value_string None
      | Some p =>
        match my_seek d p with
        | None => Value_Err "Invalid JSON path expression."
        | Some (_, nil) =>
          if String.eqb (mode em) "ERROR" then Value_Err "No value was found by 'json_value' on the specified path."
          else if String.eqb (mode em) "DEFAULT" then conv ed else Value_string None
        | Some (_, JNull :: nil) => Value_string None
        | Some (_, j :: nil) =>
          match ob_json_cast ret j with Some v => v | None => on_error "Incorrect value" end
        | Some (_, _) => on_error "More than one value was found by 'json_value' on the specified path."
        end
      end
    end
  | _ => Value_Err "wrong number of arguments"
  end.

Definition ob_json_query (l : list value) : value :=
  match l with
  | doc :: path :: rt :: em :: _ :: erm :: _ :: wr :: fl :: nil =>
    let mode (v : value) := match text_of v with Some t => t | None => "" end in
    let behave (m : string) (msg : string) :=
        if String.eqb m "ERROR" then Value_Err msg
        else if String.eqb m "EMPTY" || String.eqb m "EMPTY ARRAY" then VJ 0 (JArr nil)
        else if String.eqb m "EMPTY OBJECT" then VJ 0 (JObj nil)
        else Value_J None in
    if negb (String.eqb (mode rt) "JSON") then Value_Err "invalid data type for return value" else
    if negb (String.eqb (mode fl) "") then Value_Err "ASCII or PRETTY not supported for non-textual return data type" else
    if is_null path then Value_J None else
    match my_json_doc doc with
    | None => behave (mode erm) "Invalid JSON text in argument."
    | Some None => Value_J None
    | Some (Some d) =>
      match text_of path with
      | None => Value_J None
      | Some p =>
        match my_seek d p with
        | None => Value_Err "Invalid JSON path expression."
        | Some (_, nil) => behave (mode em) "JSON_VALUE evaluated to no value"
        | Some (_, hits) =>
          let w := mode wr in
          if String.eqb w "WITH" then VJ 0 (JArr (map ob_jnorm hits))
          else match hits with
               | JNull :: nil => Value_J None
               | j :: nil => VJ 0 (ob_jnorm j)
               | _ => if String.eqb w "CONDITIONAL" then VJ 0 (JArr (map ob_jnorm hits))
                      else behave (mode erm) "result cannot be returned without array wrapper"
               end
        end
      end
    end
  | _ => Value_Err "wrong number of arguments"
  end.


(** ** [JSON_SCHEMA_VALID] and [JSON_SCHEMA_VALIDATION_REPORT] ([ob_json_schema.cpp])

    The schema is read as the server builds its schema tree: a keyword whose value has the wrong type is ignored
    ([maxLength] needs a non-negative integer, [minimum] a number, [required] an array, ...), [type] which names no
    type fails every document, a [$ref] which is a local pointer replaces the other keywords of its schema (a
    pointer which finds no object is ignored; [#] at the root of the document holds), and a [$ref] which is not
    local is an error. The keywords are checked in the order of the server: [$ref], [type], [enum], then those of
    the type of the document ([maximum], [minimum], [multipleOf] in doubles; [maxLength], [minLength] in bytes,
    [pattern]; [maxProperties], [minProperties], [required], [dependencies], [additionalProperties], which allows
    the keys of [properties], [required] and [dependencies] and those of [patternProperties]; [maxItems],
    [minItems], [additionalItems], [uniqueItems], where an integer and a double differ), then the members or the
    elements (keys in the order of the stored object) with the schemas which apply to them, then [dependencies]
    with a schema, [allOf], [anyOf], [oneOf] and [not] (a composition of empty schemas only is ignored, but [not] of an empty schema fails). *)

Definition js_get (k : string) (j : json) : option json :=
  match j with
  | JObj l => match find (fun m => String.eqb (fst m) k) l with Some m => Some (snd m) | None => None end
  | _ => None
  end.

Definition js_has (k : string) (j : json) : bool := match js_get k j with Some _ => true | None => false end.

Definition js_full (j : option json) : option json :=
  match j with Some (JObj (_ :: _)) => j | _ => None end.

Definition js_is_obj (j : json) : bool := match j with JObj _ => true | _ => false end.

Definition js_int (t : string) : bool :=
  match ob_int_text t with
  | Some z => negb ((z <? -9223372036854775808) || (z >? 18446744073709551615))
  | None => false
  end.

(** an integer of [BIGINT] ([J_INT]), the type of [maxLength] and the like *)
Definition js_sint (j : option json) : option Z :=
  match j with
  | Some (JNum t) => match ob_int_text t with
                     | Some z => if (z <? 0) || (z >? 9223372036854775807) then None else Some z
                     | None => None end
  | _ => None
  end.

(** the value of a number: an integer exactly, any other number as a double *)
Definition js_num (t : string) : Qc :=
  match ob_int_text t with
  | Some z => if js_int t then Qc_of_Z z else dbl (inject_Z z)
  | None => match jnum_q t with Some q => dbl (this q) | None => Qc_of_Z 0 end
  end.

Definition js_kinds (d : json) : list string :=
  match d with
  | JNull => "null" :: nil
  | JBool _ => "boolean" :: nil
  | JStr _ => "string" :: nil
  | JNum t => if js_int t then "integer" :: "number" :: nil else "number" :: nil
  | JObj _ => "object" :: nil
  | JArr _ => "array" :: nil
  end.

Definition js_type_names : list string :=
  "string" :: "number" :: "integer" :: "boolean" :: "null" :: "object" :: "array" :: nil.

Definition js_types (t : json) : list string :=
  let one (e : json) := match e with
                        | JStr s => if existsb (String.eqb s) js_type_names then s :: nil else nil
                        | _ => nil end in
  match t with JArr l => flat_map one l | _ => one t end.

(** equality of [enum] and of the values of [uniqueItems] which are containers: numbers by their value *)
Fixpoint js_eq (a b : json) : bool :=
  match a, b with
  | JNum x, JNum y => Qc_eq_bool (js_num x) (js_num y)
  | JStr x, JStr y => String.eqb x y
  | JBool x, JBool y => Bool.eqb x y
  | JNull, JNull => true
  | JArr l, JArr m =>
    (fix go (l m : list json) := match l, m with
                                 | nil, nil => true
                                 | x :: l', y :: m' => js_eq x y && go l' m'
                                 | _, _ => false end) l m
  | JObj l, JObj m =>
    (fix go (l m : list (string * json)) := match l, m with
                                            | nil, nil => true
                                            | (k, x) :: l', (k', y) :: m' => String.eqb k k' && js_eq x y && go l' m'
                                            | _, _ => false end) l m
  | _, _ => false
  end.

(** [uniqueItems]: an integer and a double are different elements *)
Definition js_same_item (a b : json) : bool :=
  match a, b with
  | JNum x, JNum y => Bool.eqb (js_int x) (js_int y) && js_eq a b
  | _, _ => js_eq a b
  end.

Fixpoint js_has_dup (l : list json) : bool :=
  match l with nil => false | x :: r => existsb (js_same_item x) r || js_has_dup r end.

(** [multipleOf] in doubles: [|x| - floor (|x| / |m|) * |m| > 0] fails (a zero [m] gives NaN, which holds) *)
Definition js_multiple (x m : Qc) : bool :=
  let ax := dbl (Qabs.Qabs (this (dbl (this x)))) in
  let am := dbl (Qabs.Qabs (this (dbl (this m)))) in
  if Qc_eq_bool am (Qc_of_Z 0) then true else
  let q := this (dbl (Qdiv (this ax) (this am))) in
  let f := Z.div (Qnum q) (Zpos (Qden q)) in
  let r := dbl (Qminus (this ax) (this (dbl (Qmult (inject_Z f) (this am))))) in
  negb (Qc_lt_bool (Qc_of_Z 0) r).

(** [pattern] ([std::regex_search]); [None] for a pattern which is not valid *)
Definition js_match (p s : string) : option bool :=
  match rx_like (my_rx_coll ob_my_default_session Coll_Binary) false (Value_string (Some s) :: Value_string (Some p) :: nil) with
  | true3 => Some true
  | false3 => Some false
  | _ => None
  end.

Definition js_legal_name (k : string) : bool :=
  String.eqb k "#" ||
  match chars k with
  | nil => true
  | c :: r => let letter (c : ascii) := let n := nat_of_ascii c in
                                       ((65 <=? n) && (n <=? 90)) || ((97 <=? n) && (n <=? 122)) ||
                                       Ascii.eqb c "-"%char || Ascii.eqb c "_"%char in
              letter c && forallb (fun c => letter c || ascii_is_digit c) r
  end%nat.

Fixpoint js_split (l : list ascii) (cur : string) : list string :=
  match l with
  | nil => cur :: nil
  | c :: r => if Ascii.eqb c "/"%char then cur :: js_split r "" else js_split r (cur ++ String c EmptyString)
  end.

(** the local pointer of a [$ref] which the server takes, split at its [/] *)
Definition js_ref (s : json) : option (list string) :=
  match js_get "$ref" s with
  | Some (JStr r) => let ks := js_split (chars r) "" in
                     match ks with
                     | k :: _ => if String.eqb k "#" && forallb js_legal_name ks then Some ks else None
                     | nil => None end
  | _ => None
  end.

Fixpoint js_walk (root : json) (cur : option json) (ks : list string) : option json :=
  match ks with
  | nil => cur
  | k :: r => if String.eqb k "" then None
              else if String.eqb k "#" then js_walk root (Some root) r
              else match cur with Some c => js_walk root (js_get k c) r | None => None end
  end.

Definition js_lt (d v : json) : option comparison :=
  match d, v with JNum x, JNum y => Some (Qccompare (js_num x) (js_num y)) | _, _ => None end.

(** the keywords of the type of the document; the failed keyword *)
Definition js_specific (s d : json) : option string :=
  let bound (k : string) := match js_get k s with Some (JNum _ as v) => Some v | _ => None end in
  let excl (k : string) := match js_get k s with Some (JBool true) => true | _ => false end in
  let first (l : list (bool * string)) := match find fst l with Some (_, k) => Some k | None => None end in
  match d with
  | JNum t =>
    let cmp (k : string) := match bound k with Some v => js_lt d v | None => None end in
    let mx := cmp "maximum" in
    let mn := cmp "minimum" in
    first ((match mx with Some Gt => negb (excl "exclusiveMaximum") | _ => false end, "maximum")
           :: (match mn with Some Lt => negb (excl "exclusiveMinimum") | _ => false end, "minimum")
           :: (match mx with Some Lt | None => false | _ => excl "exclusiveMaximum" end, "maximum")
           :: (match mn with Some Gt | None => false | _ => excl "exclusiveMinimum" end, "minimum")
           :: (match js_get "multipleOf" s with
               | Some (JNum m) => let mq := js_num m in
                                  if Qc_lt_bool mq (Qc_of_Z 0) then false else negb (js_multiple (js_num t) mq)
               | _ => false end, "multipleOf") :: nil)
  | JStr x =>
    let n := Z.of_nat (String.length x) in
    first ((match js_sint (js_get "maxLength" s) with Some m => n >? m | None => false end, "maxLength")
           :: (match js_sint (js_get "minLength" s) with Some m => n <? m | None => false end, "minLength")
           :: (match js_get "pattern" s with
               | Some (JStr p) => match js_match p x with Some false => true | _ => false end
               | _ => false end, "pattern") :: nil)
  | JObj l =>
    let n := Z.of_nat (List.length l) in
    let keys := map fst l in
    let present (k : string) := existsb (String.eqb k) keys in
    let strs (a : list json) := flat_map (fun e => match e with JStr k => k :: nil | _ => nil end) a in
    let props := match js_get "properties" s with Some (JObj ((_ :: _) as p)) => map fst p | _ => nil end in
    let req := match js_get "required" s with Some (JArr a) => strs a | _ => nil end in
    let deps := match js_get "dependencies" s with Some (JObj p) => p | _ => nil end in
    let pats := match js_get "patternProperties" s with Some (JObj p) => map fst p | _ => nil end in
    let allowed (k : string) := existsb (String.eqb k) (props ++ req ++ map fst deps)
                                || existsb (fun p => match js_match p k with Some true => true | _ => false end) pats in
    first ((match js_sint (js_get "maxProperties" s) with Some m => n >? m | None => false end, "maxProperties")
           :: (match js_sint (js_get "minProperties" s) with Some m => n <? m | None => false end, "minProperties")
           :: (negb (forallb present req), "required")
           :: (existsb (fun m => match snd m with
                                 | JArr ((_ :: _) as a) => present (fst m) && negb (forallb present (strs a))
                                 | _ => false end) deps, "dependencies")
           :: (match js_get "additionalProperties" s with
               | Some (JBool false) => negb (forallb allowed keys)
               | _ => false end, "additionalProperties") :: nil)
  | JArr l =>
    let n := Z.of_nat (List.length l) in
    let tuple := match js_get "items" s with Some (JArr ((_ :: _) as a)) => Some (List.length a) | _ => None end in
    first ((match js_sint (js_get "maxItems" s) with Some m => n >? m | None => false end, "maxItems")
           :: (match js_sint (js_get "minItems" s) with Some m => n <? m | None => false end, "minItems")
           :: (match tuple, js_get "additionalItems" s with
               | Some t, Some (JBool false) => n >? Z.of_nat t
               | _, _ => false end, "additionalItems")
           :: (match js_get "uniqueItems" s with Some (JBool true) => js_has_dup l | _ => false end, "uniqueItems")
           :: nil)
  | _ => None
  end.

(** the schemas of the member [k] *)
Definition js_member_schemas (s : json) (k : string) : list json :=
  let props := match js_get "properties" s with Some p => js_full (js_get k p) | None => None end in
  let pats := match js_get "patternProperties" s with
              | Some (JObj p) => flat_map (fun m => match js_match (fst m) k, js_full (Some (snd m)) with
                                                    | Some true, Some v => v :: nil
                                                    | _, _ => nil end) p
              | _ => nil end in
  match props, pats with
  | None, nil => match js_full (js_get "additionalProperties" s) with Some v => v :: nil | None => nil end
  | _, _ => match props with Some v => v :: pats | None => pats end
  end.

(** the schemas of the element [i] *)
Definition js_item_schemas (s : json) (i : nat) : list json :=
  match js_get "items" s with
  | Some (JObj (_ :: _) as v) => v :: nil
  | Some (JArr ((_ :: _) as a)) =>
    match nth_error a i with
    | Some v => match js_full (Some v) with Some v => v :: nil | None => nil end
    | None => match js_full (js_get "additionalItems" s) with Some v => v :: nil | None => nil end
    end
  | _ => nil
  end.

(** the subschemas of a composition which the server keeps: an array of objects, not all empty *)
Definition js_comp (s : json) (k : string) : option (list json) :=
  match js_get k s with
  | Some (JArr ((_ :: _) as a)) => if existsb (fun e => match e with JObj (_ :: _) => true | _ => false end) a
                                 then Some a else None
  | _ => None
  end.

(** [None] when the fuel runs out; [Some None] when the document is valid; otherwise the failed keyword, the
    location in the document and the location in the schema *)
Fixpoint js_valid (fuel : nat) (root : json) (atroot : bool) (ss : list json) (d : json) (dp sp : string)
  : option (option (string * string * string)) :=
  match fuel with
  | O => None
  | S f =>
    let fail (k : string) := Some (Some (k, dp, sp)) in
    (* a subschema checked against this value: [None] when the fuel runs out *)
    let holds (sub : json) : option bool :=
        match js_valid f root atroot (sub :: nil) d dp sp with Some None => Some true | Some (Some _) => Some false | None => None end in
    let fix run (l : list (unit -> option (option (string * string * string)))) :=
        match l with nil => Some None | c :: r => match c tt with Some None => run r | x => x end end in
    let plain := flat_map (fun s => match js_ref s with Some _ => nil | None => s :: nil end) ss in
    (* [$ref], [type], [enum] *)
    let public (s : json) (_ : unit) :=
        match js_ref s with
        | Some ks =>
          let target := if Nat.eqb (List.length ks) 1 then Some root else js_walk root None ks in
          if Nat.eqb (List.length ks) 1 && atroot then Some None else
          match target with
          | Some (JObj _ as t) => match js_valid f root true (t :: nil) d "#" "#" with
                                  | Some None => Some None | Some (Some _) => fail "$ref" | None => None end
          | _ => Some None
          end
        | None =>
          let ty := match js_get "type" s with
                    | Some t => existsb (fun k => existsb (String.eqb k) (js_types t)) (js_kinds d)
                    | None => true end in
          if negb ty then fail "type" else
          match js_get "enum" s with
          | Some (JArr ((_ :: _) as a)) => if existsb (js_eq d) a then Some None else fail "enum"
          | _ => Some None
          end
        end in
    let specific (s : json) (_ : unit) := match js_specific s d with Some k => fail k | None => Some None end in
    let children (_ : unit) :=
        match d with
        | JObj l => run (map (fun m => fun (_ : unit) =>
                                match flat_map (fun s => js_member_schemas s (fst m)) plain with
                                | nil => Some None
                                | cs => js_valid f root false cs (snd m) (dp ++ "/" ++ fst m) (sp ++ "/properties/" ++ fst m)
                                end) l)
        | JArr l => run (map (fun im => fun (_ : unit) =>
                                 let i := string_of_Z (Z.of_nat (fst im)) in
                                 match flat_map (fun s => js_item_schemas s (fst im)) plain with
                                 | nil => Some None
                                 | cs => js_valid f root false cs (snd im) (dp ++ "/" ++ i) (sp ++ "/items/" ++ i)
                                 end) (combine (seq 0 (List.length l)) l))
        | _ => Some None
        end in
    let compositions (s : json) (_ : unit) :=
        let check (k : string) (ok : list bool -> bool) :=
            fun (_ : unit) =>
              match js_comp s k with
              | Some subs => let fix all (l : list json) : option (list bool) :=
                                 match l with nil => Some nil
                                 | x :: r => match holds x, all r with Some b, Some bs => Some (b :: bs) | _, _ => None end end in
                             match all subs with Some bs => if ok bs then Some None else fail k | None => None end
              | None => Some None
              end in
        run ((fun (_ : unit) =>
                match js_get "dependencies" s, d with
                | Some (JObj p), JObj l =>
                  let fix go (p : list (string * json)) :=
                      match p with
                      | nil => Some None
                      | (k, (JObj (_ :: _) as sub)) :: r =>
                        if existsb (fun m => String.eqb (fst m) k) l then
                          match holds sub with Some true => go r | Some false => fail "dependencies" | None => None end
                        else go r
                      | _ :: r => go r
                      end in go p
                | _, _ => Some None
                end)
             :: check "allOf" (forallb (fun b => b))
             :: check "anyOf" (existsb (fun b => b))
             :: check "oneOf" (fun bs => Nat.eqb (List.length (filter (fun b => b) bs)) 1)
             :: (fun (_ : unit) => match js_get "not" s with
                                   | Some (JObj _ as sub) => match holds sub with Some true => fail "not" | Some false => Some None | None => None end
                                   | _ => Some None end)
             :: nil) in
    run (map public ss ++ map specific plain ++ children :: map compositions plain)
  end.

(** a [$ref] anywhere in the schema which is not a local pointer: the server does not support it *)
Fixpoint js_ext_ref (fuel : nat) (j : json) : bool :=
  match fuel with
  | O => false
  | S f => match j with
           | JObj l => existsb (fun m => (String.eqb (fst m) "$ref"
                                          && match snd m with JStr r => negb (String.prefix "#" r) | _ => false end)
                                         || js_ext_ref f (snd m)) l
           | JArr l => existsb (js_ext_ref f) l
           | _ => false
           end
  end.

(** a composition or a tuple of [items] with an element which is not an object, in a subschema which the server
    builds (an error, [OB_ERR_TYPE_OF_JSON_SCHEMA]) *)
Fixpoint js_bad (fuel : nat) (s : json) : bool :=
  match fuel with
  | O => false
  | S f =>
    let ty := match js_get "type" s with Some t => Some (js_types t) | None => None end in
    let allow (g : string) := match ty with
                              | None => true
                              | Some l => existsb (String.eqb g) l || (String.eqb g "number" && existsb (String.eqb "integer") l)
                              end in
    let sub (j : json) := match j with JObj _ => js_bad f j | _ => false end in
    let members (o : option json) := match o with Some (JObj p) => existsb (fun m => sub (snd m)) p | _ => false end in
    let one (o : option json) := match o with Some j => sub j | None => false end in
    let arr (k : string) := match js_get k s with
                            | Some (JArr ((_ :: _) as a)) => if forallb js_is_obj a then existsb sub a else true
                            | _ => false end in
    match js_ref s, ty with
    | Some _, _ | None, Some nil => false
    | None, _ =>
      (allow "object" && (members (js_get "properties" s) || members (js_get "patternProperties" s)
                          || one (js_get "additionalProperties" s) || members (js_get "dependencies" s)))
      || (allow "array" && (arr "items" || match js_get "items" s with
                                           | Some (JObj _ as a) => sub a
                                           | Some (JArr (_ :: _)) => one (js_get "additionalItems" s)
                                           | _ => false end))
      || arr "allOf" || arr "anyOf" || arr "oneOf" || one (js_get "not" s)
    end
  end.

(** a member of the report *)
Definition js_member (k : string) (v : json) : string * json := (k, v).

Definition ob_json_schema (report : bool) (l : list value) : value :=
  match l with
  | sv :: dv :: nil =>
    match my_json_doc sv, my_json_doc dv with
    | None, _ | _, None => Value_Err "Invalid JSON text in argument."
    | Some None, _ | _, Some None => if report then Value_J None else Value_Z None
    | Some (Some s0), Some (Some d0) =>
      let s := normalize s0 in
      let d := normalize d0 in
      if negb (js_is_obj s) then Value_Err "Invalid JSON type in argument, should be object."
      else if js_ext_ref 1000 s then Value_Err "This version doesn't yet support 'references in JSON Schema."
      else if js_bad 1000 s then Value_Err "Invalid JSON type in argument, should be object."
      else match js_valid 200 s true (s :: nil) d "#" "#" with
           | None => Value_Err "JSON_SCHEMA_VALID: a schema nested this deep is not modelled"
           | Some None => if report then VJ 0 (JObj (js_member "valid" (JBool true) :: nil)) else Value_Z (Some 1)
           | Some (Some (k, dp, sp)) =>
             if report then
               VJ 0 (JObj (js_member "valid" (JBool false)
                           :: js_member "reason" (JStr ("The JSON document location '" ++ dp ++ "' failed requirement '" ++ k
                                               ++ "' at JSON Schema location '" ++ sp))
                           :: js_member "schema-location" (JStr sp) :: js_member "document-location" (JStr dp)
                           :: js_member "schema-failed-keyword" (JStr k) :: nil))
             else Value_Z (Some 0)
           end
    end
  | _ => Value_Err "wrong number of arguments"
  end.

Local Open Scope string_scope.
Local Open Scope Z_scope.

(** two JSON values are the same element ([MEMBER OF]): numbers by their value, the rest by its normalized
    text *)
Definition json_same (a b : json) : bool :=
  match a, b with
  | JNum x, JNum y => match json_num_qc x, json_num_qc y with
                      | Some p, Some q => Qc_eq_bool p q
                      | _, _ => String.eqb x y end
  | _, _ => String.eqb (text_compact (normalize a)) (text_compact (normalize b))
  end.

(** [v MEMBER OF (a)], [JSON_MEMBER_OF (v, a)] ([ObExprJsonMemberOf]): [v] (a string is a JSON string) is an
    element of the array [a], or is [a] when [a] is not an array *)
Definition ob_member_of (l : list value) : value :=
  match l with
  | v :: a :: nil =>
    if is_null v || is_null a then Value_Z None else
    match my_json_doc a with
    | Some (Some d) =>
      let x := my_json_of_value v in
      Value_Z (Some (if match d with JArr es => existsb (json_same x) es | _ => json_same x d end then 1 else 0))
    | Some None => Value_Z None
    | None => Value_Err "Invalid JSON text in argument 2 to function member of"
    end
  | _ => Value_Err "Incorrect parameter count"
  end.

(** the functions which the MySQL mode adds to those of MySQL, or where it differs; [base] is the table of the
    record of MySQL ([mysql_vs]) *)
Definition ob_my_funs (eq3 : value -> value -> bool3) (base : string -> option (list value -> value))
  : list (string * (list value -> value)) :=
  let b (n : string) : list value -> value := match base n with Some f => f | None => fun _ => Value_Err "unknown function" end in
  let shift_unix (v : value) : value :=
      match v with
      | Value_Z (Some z) => Value_Z (Some (z - ob_tz / 1000000))
      | Value_D (Some (q, f, s)) => VDec (Qcminus q (Qc_of_Z (ob_tz / 1000000))) f s
      | _ => v
      end in
  let plus_unix (v : value) : value :=
      match v with
      | Value_Z (Some z) => Value_Z (Some (z + ob_tz / 1000000))
      | Value_I (Some (z, _)) => Value_Z (Some (z + ob_tz / 1000000))
      | Value_D (Some (q, f, s)) => VDec (Qcplus q (Qc_of_Z (ob_tz / 1000000))) f s
      | _ => match lenient v with Some n => value_of_num (num_plus n (Num_Z (ob_tz / 1000000))) | None => v end
      end in
     ("round", ob_round false (b "round"))
  :: ("truncate", ob_round true (b "truncate"))
  :: ("nvl", b "ifnull")
  :: ("to_char", ob_to_char (b "concat"))
  :: ("json_value", ob_json_value) :: ("json_query", ob_json_query)
  :: ("json_schema_valid", ob_json_schema false) :: ("json_schema_validation_report", ob_json_schema true)
  :: ("lnnvl", fun l => match l with
                        | v :: nil => Value_Z (Some (match my_truth v with true3 => 0 | _ => 1 end))
                        | _ => Value_Err "Incorrect parameter count in the call to native function 'lnnvl'" end)
  :: ("ora_decode", ob_decode eq3)
  :: ("ora_trunc", ob_ora_trunc)
  :: ("pad", ob_pad (b "rpad"))
  :: ("split_part", ob_split_part)
  :: ("int2ip", ob_int2ip) :: ("ip2int", ob_ip2int)
  :: ("url_encode", ob_url false) :: ("url_decode", ob_url true)
  :: ("get_format", ob_get_format)
  :: ("timestampadd", ob_timestampadd)
  :: ("to_seconds", fun l => match l with
                             | v :: nil => match my_ts_of v with
                                           | Some (t, _) => Value_Z (Some ((ts_days t + 719528) * 86400 + ts_usec t / 1000000))
                                           | None => Value_Z None end
                             | _ => Value_Err "Incorrect parameter count" end)
  :: ("yearweek", fun l => match l with
                           | v :: rest =>
                             match my_ts_of v, match rest with nil => Some (Some 0) | m :: nil => Some (if is_null m then Some 0 else z_arg m) | _ => None end with
                             | Some (t, _), Some (Some m) => Value_Z (Some (calc_yearweek (ts_days t) m))
                             | _, Some _ => Value_Z None
                             | _, None => Value_Err "Incorrect parameter count" end
                           | nil => Value_Err "Incorrect parameter count" end)
  (* [TIME_TO_USEC (d)]: the microseconds of the instant from the epoch; a string which is not a datetime is the
     zero datetime, [-9223372022400000000]; a number is an error ([ObExprTimeToUsec]) *)
  :: ("time_to_usec", fun l => match l with
                               | v :: nil =>
                                 if is_null v then Value_Z None else
                                 match v with
                                 | Value_string (Some _) => match my_ts_of v with
                                                            | Some (t, _) => Value_Z (Some (t - ob_tz))
                                                            | None => Value_Z (Some (-9223372022400000000)) end
                                 | Value_T (Some _) => match ob_temporal_arg v with Some (t, _) => Value_Z (Some (t - ob_tz)) | None => Value_Z None end
                                 | _ => Value_Err "Invalid argument for time_to_usec()"
                                 end
                               | _ => Value_Err "Incorrect parameter count" end)
  (* [USEC_TO_TIME (n)]: the instant [n] microseconds from the epoch, a [TIMESTAMP(6)] *)
  :: ("usec_to_time", fun l => match l with
                               | v :: nil => match ob_int_arg v with
                                             | Some n => let t := n + ob_tz in
                                                         let '(y, _, _) := civil_from_days (ts_days t) in
                                                         if 9999 <? y then Value_Err "Datetime overflow" else VTs t 6
                                             | None => Value_T None end
                               | _ => Value_Err "Incorrect parameter count" end)
  :: ("format_bytes", ob_format_bytes) :: ("format_pico_time", ob_format_pico_time)
  :: ("json_append", b "json_array_append")
  :: ("json_member_of", ob_member_of)
  (* the session is at [+08:00] *)
  (* [UNIX_TIMESTAMP (d)]: a decimal when [d] has a fraction of a second, with the digits of its fraction (those
     written in a string) *)
  :: ("unix_timestamp", fun l => match l with
                                 | nil => Value_Z (Some ((statement_time - ob_tz) / 1000000))
                                 | v :: nil =>
                                   let digits := match v with
                                                 | Value_string (Some t) =>
                                                   match index 0 "." t with
                                                   | Some i => Nat.min 6 (List.length (filter c_isdigit (list_ascii_of_string (substring (S i) (String.length t) t))))
                                                   | None => 0%nat end
                                                 | _ => match temporal_parts v with Some (_, _, f) => f | None => 0%nat end
                                                 end in
                                   match ob_temporal_arg v with
                                   | Some (t, _) =>
                                     if Nat.eqb digits 0 then Value_Z (Some ((t - ob_tz) / 1000000))
                                     else VDec (Qcdiv (Qc_of_Z (t - ob_tz)) (Qc_of_Z 1000000)) 65 digits
                                   | None => shift_unix (b "unix_timestamp" l)
                                   end
                                 | _ => shift_unix (b "unix_timestamp" l) end)
  :: ("from_unixtime", fun l => match l with
                                | v :: rest => match lenient v with
                                               | Some n => if Qc_lt_bool (Qc_of_num n) (Qc_of_Z 0) then Value_T None
                                                           else b "from_unixtime" (plus_unix v :: rest)
                                               | None => b "from_unixtime" l end
                                | nil => b "from_unixtime" l end)
  :: ("utc_timestamp", fun l => match l with nil => VTs (statement_time - ob_tz) 0 | _ => b "utc_timestamp" l end)
  :: ("utc_date", fun l => match l with nil => VDate (ts_days (statement_time - ob_tz)) | _ => b "utc_date" l end)
  :: ("utc_time", fun l => match l with nil => VTime (ts_usec (statement_time - ob_tz)) 0 | _ => b "utc_time" l end)
  :: nil.

(** the record of the MySQL mode: that of MySQL with the session of OceanBase ([ob_my_default_session]), whose
    table of functions is completed and corrected by [ob_my_funs]; every other field is that of [d] *)
(** the functions on the collections ([ObCollections.v]), by group; the [base] of a group is the tables of
    the later groups, then that of the dialect, so that an entry which completes an existing name ([+] on
    arrays, on vectors) hands the other values on *)
Definition table_then (t : list (string * (list value -> value))) (base : string -> option (list value -> value))
  (s : string) : option (list value -> value) :=
  match string_assoc _ s t with Some f => Some f | None => base s end.

Definition ob_coll_funs (base : string -> option (list value -> value)) : list (string * (list value -> value)) :=
  let t5 := ob_vector_funs base in
  let b4 := table_then t5 base in
  let t4 := ob_coll_lambda_funs b4 in
  let b3 := table_then t4 b4 in
  let t3 := ob_coll_map_funs b3 in
  let b2 := table_then t3 b3 in
  let t2 := ob_coll_set_funs b2 in
  let b1 := table_then t2 b2 in
  (ob_coll_build_funs b1 ++ t2 ++ t3 ++ t4 ++ t5)%list.

(** [=], [<>] and [!=] on a collection ([coll_eq3], [vec_eq3] for a vector), and [IN] with one element; the other
    predicates are those of [d] *)
Definition ob_coll_pred (d : vsem) (p : string) : option (list value -> bool3) :=
  let neg := negb (String.eqb p "=") in
  if existsb (String.eqb p) ("=" :: "<>" :: "!=" :: nil) then
    match vs_pred d p with
    | Some f => Some (fun l => match l with
                               | a :: b :: nil => if (is_vec_value a || is_vec_value b)%bool then vec_eq3 neg a b
                                                  else if (is_coll a || is_coll b)%bool then coll_eq3 neg a b else f l
                               | _ => f l
                               end)
    | None => None
    end
  else if existsb (String.eqb p) ("in" :: "not in" :: nil) then
    match vs_pred d p with
    | Some f => Some (fun l => match l with
                               | a :: b :: nil => if (is_vec_value a || is_vec_value b)%bool then vec_eq3 (String.eqb p "not in") a b
                                                  else if (is_coll a || is_coll b)%bool then coll_eq3 (String.eqb p "not in") a b
                                                  else f l
                               | _ => f l
                               end)
    | None => None
    end
  else vs_pred d p.

Definition ob_my_vs (d : vsem) : vsem :=
  let funs := (ob_coll_funs (vs_symb d) ++ ob_my_funs (vs_eq3 d) (vs_symb d))%list in
  {| vs_name := vs_name d; vs_pred := ob_coll_pred d;
     vs_symb := fun s => match string_assoc _ s funs with Some f => Some f | None => vs_symb d s end;
     vs_agg := ob_coll_agg (fun s => match ob_coll_set_agg s with Some f => Some f | None => vs_agg d s end);
     vs_is_null := vs_is_null d; vs_truth := vs_truth d; vs_of_truth := vs_of_truth d; vs_eq3 := vs_eq3 d;
     vs_order := vs_order d;
     vs_canon := (fun v => if is_coll v && negb (is_null v) then ob_coll_canon v else vs_canon d v);
     vs_nulls_smallest := vs_nulls_smallest d;
     vs_supports := vs_supports d;
     vs_scalar_first := vs_scalar_first d;
     vs_pred_error := (fun p l => vs_pred_error d p l
                                 || (if existsb is_vec_value l then vec_cmp_error p l else coll_cmp_error p l));
     vs_const := vs_const d;
     vs_truth_error := vs_truth_error d; vs_cmp_coerce := vs_cmp_coerce d; vs_unify := (fun l => vs_unify d (ob_coll_unify l));
     vs_window_arg := vs_window_arg d; vs_window_result := vs_window_result d;
     vs_tmp_store := vs_tmp_store d; vs_merge_subquery_items := vs_merge_subquery_items d;
     vs_tmp_dedup := vs_tmp_dedup d;
     (* the tuples of the elements to which a lambda is applied ([E_Lambda], [ObCollLambda.v]) *)
     vs_table_fun := (fun s => if String.eqb s lambda_rows then Some ob_lambda_rows
                               else match ob_coll_set_table_fun s with Some f => Some f | None => vs_table_fun d s end);
     vs_of_rat := vs_of_rat d;
     (* a [FLOAT] is written with 6 significant digits ([ob_flt_text]): [CAST(16777217 AS FLOAT)] is [16777200] *)
     vs_client := fun v => match ob_flt_text v with Some t => Cell_Number t | None => vs_client d v end;
     vs_key_error := ob_sort_key_error |}.

Definition OceanBaseMySQL : vsem := ob_my_vs (mysql_vs ob_my_default_session "OceanBase (MySQL mode)" ob_my_supports).

(** * Oracle mode

    - the empty string is NULL ([ObObj::is_null_oracle]: NULL, or a character value of length 0): a string function whose result is empty returns NULL, 
      [length('')] is NULL, and ['' = ''] is UNKNOWN;
    - there is no boolean type: a condition is not a value;
    - strings are compared byte by byte; a string compared with a number is converted to
      a number, and the comparison is UNKNOWN when it is not one (Oracle signals an
      error);
    - NULLs are the largest values of [ORDER BY]; [NULLS FIRST/LAST] is available
      (assumed from Oracle, to be verified);
    - [/] is the exact division, a division by zero fails ([ORA-01476: divisor is equal to zero]);
      an arithmetic operation or a comparison on a string which is not a number fails
      ([ORA-01722: invalid number]);
      [MOD(x, 0)] is [x];
    - [||] and [CONCAT] treat a NULL operand as the empty string: [NULL || 'a'] is ['a'];
    - [GREATEST] and [LEAST] are NULL as soon as one argument is NULL ([ObExprLeastGreatest::calc_oracle]);
    - [SUBSTR] with a start of 0 starts at 1 ([ObExprSubstr]), and returns NULL for a length below 1;
    - [LIKE] is case sensitive and has no default escape character;
    - [VARIANCE] is the variance of the sample; [LISTAGG] ignores the NULLs.
    [MINUS] is [EXCEPT]. *)

Definition ora_isnull (v : value) : bool :=
  match v with
  | Value_string (Some EmptyString) => true
  | _ => is_null v
  end.

Definition ora_compare (v1 v2 : value) : option comparison :=
  if (ora_isnull v1 || ora_isnull v2)%bool then None
  else match v1, v2 with
       | Value_string (Some a), Value_string (Some b) => Some (string_compare a b)
       | _, _ => match strict_conv v1, strict_conv v2 with
                 | Some a, Some b => Some (num_cmp a b)
                 | _, _ => None
                 end
       end.

(** [ORA-01722]: a string which is not the text of a number, where a number is expected *)
Definition ora_bad_number (v : value) : bool :=
  match v with
  | Value_string (Some s) => negb (ora_isnull v) && match strict_conv v with Some _ => false | None => true end
  | _ => false
  end.

Definition is_number_value (v : value) : bool :=
  match v with Value_Z (Some _) | Value_Q (Some _) => true | _ => false end.

Definition ora_comparisons : list string := 
  ("=" :: "<>" :: "!=" :: "<" :: "<=" :: ">" :: ">=" :: "between" :: "not between" :: "in" :: "not in" :: nil)%string.

Definition ora_pred_error (p : string) (l : list value) : bool :=
  existsb (String.eqb p) ora_comparisons && existsb is_number_value l && existsb ora_bad_number l.

(** arithmetic: NULL on a NULL operand, [ORA-01722] on a string which is not a number *)
Definition ora_fun2 (f : num -> num -> value) (l : list value) : value :=
  match l with
  | v1 :: v2 :: nil =>
    if (ora_bad_number v1 || ora_bad_number v2)%bool then Value_Err "ORA-01722: invalid number"
    else match strict_conv v1, strict_conv v2 with
         | Some a, Some b => f a b
         | _, _ => Value_Z None
         end
  | _ => Value_Z None
  end.

Definition ora_order (a b : value) : comparison :=
  match ora_compare a b with Some c => c | None => value_compare a b end.

Definition ora_truth (v : value) : bool3 :=
  match v with
  | Value_bool (Some true) => true3
  | Value_bool (Some false) => false3
  | _ => unknown3
  end.

Definition ora_eq3 (a b : value) : bool3 := cmp_pred ora_compare is_Eq (a :: b :: nil).

Definition ora_like (v p : value) : bool3 :=
  if (ora_isnull v || ora_isnull p)%bool then unknown3
  else match text_of v, text_of p with
       | Some s, Some p => bool3_of_bool (like_gen None p s)
       | _, _ => unknown3
       end.

Definition ora_pred_table : list (string * (list value -> bool3)) :=
  comparison_table ora_compare ++
  ("is null", unary3 (fun v => bool3_of_bool (ora_isnull v)))
  :: ("is not null", unary3 (fun v => bool3_of_bool (negb (ora_isnull v))))
  :: ("like", binary3 ora_like)
  :: ("not like", binary3 (fun v p => negb3 (ora_like v p)))
  :: nil.

Definition ora_str1 (f : string -> value) (l : list value) : value :=
  match l with
  | v :: nil => if ora_isnull v then Value_string None 
                else match text_of v with Some s => f s | None => Value_string None end
  | _ => Value_string None
  end.

(** the string functions: [''] is NULL, and a result [''] is NULL *)
Definition ora_skit : skit :=
  mk_skit (fun v => if ora_isnull v then None else text_of v)
          (fun v => match lenient v with Some (Num_Z z) => Some z | Some (Num_Q q) => Some (Qc_trunc q) | None => None end)
          (fun s => match s with EmptyString => Value_string None | _ => Value_string (Some s) end)
          (Value_string None).

(** the regular expressions of Oracle: POSIX syntax with the Perl escapes, case-sensitive by default,
    [.] does not match a line break unless the flag [n], groups [\n] in a replacement *)
Definition ora_rx : rx_env := mk_rx_env ora_skit fl_ora false false false false "ORA-12733: regular expression too long or invalid".

Definition ora_str_fun1 (f : string -> string) := ora_str1 (fun s => Value_string (Some (f s))).

(** [NULL || x] is [x]; the result is NULL when both are. *)
Definition ora_concat (l : list value) : value :=
  if forallb ora_isnull l then Value_string None
  else Value_string (Some (fold_left (fun acc v => if ora_isnull v then acc 
                                                   else match text_of v with Some s => acc ++ s | None => acc end) 
                                     l EmptyString)).

(** The numeric arguments of [SUBSTR] are truncated: [SUBSTR('OceanBase', -3, 2.1)] has 2 characters
    (documentation; [ObExprUtil::get_trunc_int64] in the source). *)
Definition ora_z_arg (v : value) : option Z :=
  match strict_conv v with
  | Some (Num_Z z) => Some z
  | Some (Num_Q q) => Some (Qc_trunc q)
  | None => None
  end.

Definition ora_substr (l : list value) : value :=
  match l with
  | s :: p :: rest =>
    if ora_isnull s then Value_string None
    else match text_of s, ora_z_arg p, rest with
         | Some s, Some p, nil => 
           let p' := if Z.eqb p 0 then 1 else if Z.ltb p 0 then (Z.of_nat (char_length s) + p + 1) else p in
           Value_string (Some (sql_substring s p' None))
         | Some s, Some p, n :: nil =>
           match ora_z_arg n with
           | Some n => 
             if Z.ltb n 1 then Value_string None
             else let p' := if Z.eqb p 0 then 1 else if Z.ltb p 0 then (Z.of_nat (char_length s) + p + 1) else p in
                  Value_string (Some (sql_substring s p' (Some n)))
           | None => Value_string None
           end
         | _, _, _ => Value_string None
         end
  | _ => Value_string None
  end.

Definition ora_mod (a b : num) : option num :=
  if num_is_zero b then Some a else num_rem a b.

(** * Dates in Oracle mode

    A [DATE] has a date and a time, to the second ([Value_T] of kind 2 without fractional digits); a
    [TIMESTAMP] has fractional seconds. [date + n] and [date - n] add [n] days, a number which may have a
    fraction; [date - date] is the number of days between them, with a fraction. Converted to a text, a date
    follows [NLS_DATE_FORMAT], ['DD-MON-RR'] by default ([ob_system_variable_init.json]). [TO_DATE] reads the
    patterns [YYYY YY MM MON DD HH24 HH MI SS] and copies the other characters. *)
Definition ora_date_text (t : Z) : string := pg_format 20 t "DD-MON-YY".

Fixpoint ora_parse_date (fuel : nat) (fmt s : string) (acc : Z * Z * Z * Z * Z * Z) : option (Z * Z * Z * Z * Z * Z) :=
  match fuel with
  | O => None
  | S f =>
    let '(y, mo, d, h, mi, se) := acc in
    let num (k : nat) (p : string) (set : Z -> Z * Z * Z * Z * Z * Z) :=
        let len := String.length p in
        (* a field of at most [k] digits *)
        let digits := (fix take (n : nat) (x : string) : string :=
                         match n, x with
                         | S n', String c r => if (Nat.leb 48 (nat_of_ascii c) && Nat.leb (nat_of_ascii c) 57)%bool then String c (take n' r) else EmptyString
                         | _, _ => EmptyString end) k s in
        match Temporal.digits_of digits with
        | Some v => ora_parse_date f (substring len (String.length fmt - len) fmt) (substring (String.length digits) (String.length s - String.length digits) s) (set v)
        | None => None
        end in
    if String.prefix "YYYY" fmt then num 4%nat "YYYY" (fun v => (v, mo, d, h, mi, se))
    else if String.prefix "HH24" fmt then num 2%nat "HH24" (fun v => (y, mo, d, v, mi, se))
    else if String.prefix "MON" fmt then
      let m3 := Temporal.upper_string (substring 0 3 s) in
      match find (fun i => String.eqb (Temporal.upper_string (substring 0 3 (month_name (Z.of_nat i)))) m3) (seq 1 12) with
      | Some i => ora_parse_date f (substring 3 (String.length fmt - 3) fmt) (substring 3 (String.length s - 3) s) (y, Z.of_nat i, d, h, mi, se)
      | None => None end
    else if String.prefix "YY" fmt then num 2%nat "YY" (fun v => (2000 + v, mo, d, h, mi, se))
    else if String.prefix "MM" fmt then num 2%nat "MM" (fun v => (y, v, d, h, mi, se))
    else if String.prefix "DD" fmt then num 2%nat "DD" (fun v => (y, mo, v, h, mi, se))
    else if String.prefix "HH" fmt then num 2%nat "HH" (fun v => (y, mo, d, v, mi, se))
    else if String.prefix "MI" fmt then num 2%nat "MI" (fun v => (y, mo, d, h, v, se))
    else if String.prefix "SS" fmt then num 2%nat "SS" (fun v => (y, mo, d, h, mi, v))
    else match fmt, s with
         | EmptyString, EmptyString => Some acc
         | String _ fr, String _ sr => ora_parse_date f fr sr acc
         | _, _ => None
         end
  end.

Definition ora_to_date (s fmt : string) : value :=
  match ora_parse_date (S (String.length fmt + String.length s)) (Temporal.upper_string fmt) s (1, 1, 1, 0, 0, 0) with
  | Some (y, mo, d, h, mi, se) =>
    if valid_date y mo d && (h <? 24) && (mi <? 60) && (se <? 60)
    then VTs (ts_of (days_from_civil y mo d) (((h * 60 + mi) * 60 + se) * 1000000)) 0
    else Value_Err "ORA-01847: day of month must be between 1 and last day of month"
  | None => Value_Err "ORA-01861: literal does not match format string"
  end%Z.

(** [ADD_MONTHS(d, n)]: the last day of a month gives the last day of the result month *)
Definition ora_add_months (t n : Z) : Z :=
  let days := ts_days t in
  let '(y, m, d) := civil_from_days days in
  let r := add_months days n in
  let r := if Z.eqb d (days_in_month y m) 
           then let '(y', m', _) := civil_from_days r in days_from_civil y' m' (days_in_month y' m') else r in
  ts_of r (ts_usec t).

(** [MONTHS_BETWEEN(a, b)]: whole months when the days are equal or both the last of their month,
    otherwise the difference of the days counts as a fraction of 31 *)
Definition ora_months_between (a b : Z) : Qc :=
  let '(ya, ma, da) := civil_from_days (ts_days a) in
  let '(yb, mb, db) := civil_from_days (ts_days b) in
  let m := (ya * 12 + ma) - (yb * 12 + mb) in
  if Z.eqb da db || (Z.eqb da (days_in_month ya ma) && Z.eqb db (days_in_month yb mb))
  then Qc_of_Z m
  else Qcplus (Qc_of_Z m) (Qcdiv (Qcplus (Qc_of_Z (da - db)) (Qcdiv (Qc_of_Z (ts_usec a - ts_usec b)) (Qc_of_Z usec_per_day))) (Qc_of_Z 31)).

Definition ora_date_arith (minus : bool) (old : list value -> value) (l : list value) : value :=
  match l with
  | v1 :: v2 :: nil =>
    match to_ts v1, to_ts v2 with
    | Some a, Some b => if minus then value_of_num (Num_Q (Qcdiv (Qc_of_Z (a - b)) (Qc_of_Z usec_per_day))) else Value_Err "ORA-00975: date + date not allowed"
    | Some a, None => match strict_conv v2 with
                      | Some n => VTs (a + (if minus then - 1 else 1) * Qc_round (Qcmult (Qc_of_num n) (Qc_of_Z usec_per_day))) 0
                      | None => if is_null v2 then Value_T None else Value_Err "ORA-00932: inconsistent datatypes" end
    | None, Some b => match strict_conv v1, minus with
                      | Some n, false => VTs (b + Qc_round (Qcmult (Qc_of_num n) (Qc_of_Z usec_per_day))) 0
                      | _, _ => if is_null v1 then Value_T None else Value_Err "ORA-00932: inconsistent datatypes" end
    | None, None => old l
    end
  | _ => old l
  end.

Definition ora_symbol_table : list (string * (list value -> value)) :=
  let conv := strict_conv in
  let plus := ora_date_arith false (ora_fun2 (fun a b => value_of_num (num_plus a b))) in
  let minus := ora_date_arith true (ora_fun2 (fun a b => value_of_num (num_minus a b))) in
  let mult := ora_fun2 (fun a b => value_of_num (num_mult a b)) in
  let opp := num_fun1 conv num_opp in
  let div := ora_fun2 (fun a b => match num_div_exact a b with 
                                  | Some n => value_of_num n 
                                  | None => Value_Err "ORA-01476: divisor is equal to zero" end) in
     ("plus", plus) :: ("+", plus)
  :: ("minus", minus) :: ("-", minus)
  :: ("mult", mult) :: ("*", mult)
  :: ("opp", opp) :: ("neg", opp)
  :: ("/", div)
  :: ("mod", ora_fun2 (fun a b => match ora_mod a b with Some n => value_of_num n | None => Value_Z None end))
  :: ("abs", num_fun1 conv num_abs)
  :: ("sign", num_fun1 conv num_sign)
  :: ("floor", num_fun1 conv num_floor)
  :: ("ceil", num_fun1 conv num_ceil)
  :: ("round", fun l => match l with
                        | (Value_T (Some _) as v) :: rest =>
                          match to_ts v, match rest with nil => Some "DD"%string | f :: nil => text_of f | _ => None end with
                          | Some t, Some f => match ora_trunc_round true t f with
                                              | Some r => VTs r 0 | None => Value_Err "ORA-01898: too many precision specifiers" end
                          | _, _ => Value_T None end
                        | v :: nil => num_fun1 conv (fun a => num_round a 0) l
                        | v :: d :: nil => match conv v, z_arg d with
                                           | Some a, Some d => value_of_num (num_round a d) 
                                           | _, _ => Value_Z None end
                        | _ => Value_Z None end)
  (* [NEXT_DAY], [TRUNC] and [ROUND] of a date ([DD] by default) *)
  :: ("next_day", fun l => match l with
                           | v :: n :: nil => match to_ts v, text_of n with
                                              | Some t, Some n => match next_day t n with
                                                                  | Some r => VTs r 0
                                                                  | None => Value_Err "ORA-01846: not a valid day of the week" end
                                              | _, _ => Value_T None end
                           | _ => Value_T None end)
  :: ("trunc", fun l => match l with
                        | (Value_T (Some _) as v) :: rest =>
                          match to_ts v, match rest with nil => Some "DD"%string | f :: nil => text_of f | _ => None end with
                          | Some t, Some f => match ora_trunc_round false t f with
                                              | Some r => VTs r 0 | None => Value_Err "ORA-01898: too many precision specifiers" end
                          | _, _ => Value_T None end
                        | v :: nil => num_fun1 conv (fun a => num_trunc a 0) l
                        | v :: d :: nil => match conv v, z_arg d with
                                           | Some a, Some d => value_of_num (num_trunc a d) 
                                           | _, _ => Value_Z None end
                        | _ => Value_Z None end)
  :: ("power", num_fun2 conv num_power)
  :: ("regexp_count", rx_count ora_rx) :: ("regexp_instr", rx_instr ora_rx)
  :: ("regexp_substr", rx_substr ora_rx) :: ("regexp_replace", rx_replace ora_rx)
  (* [DECODE (e, s1, r1, ..., [default])]: the first [ri] whose [si] equals [e], two NULLs being equal *)
  :: ("decode", fun l => match l with
                         | e :: rest =>
                           let fix go (r : list value) :=
                               match r with
                               | s1 :: r1 :: r' => if (ora_isnull e && ora_isnull s1) ||
                                                      (negb (ora_isnull e) && negb (ora_isnull s1) &&
                                                       match ora_compare e s1 with Some Eq => true | _ => false end)
                                                   then r1 else go r'
                               | d :: nil => d
                               | nil => Value_string None
                               end in
                           go rest
                         | nil => Value_Err "ORA-00938: not enough arguments for function" end)
  :: ("greatest", extremum_strict ora_isnull ora_order is_Gt)
  :: ("least", extremum_strict ora_isnull ora_order is_Lt)
  (* conditional expressions *)
  :: ("coalesce", fun l => match filter (fun v => negb (ora_isnull v)) l with 
                           | v :: _ => v 
                           | nil => Value_Z None end)
  :: ("nvl", fun l => match l with 
                      | a :: b :: nil => if ora_isnull a then b else a 
                      | _ => Value_Z None end)
  :: ("nvl2", fun l => match l with 
                       | a :: b :: c :: nil => if ora_isnull a then c else b
                       | _ => Value_Z None end)
  :: ("nullif", fun l => match l with
                         | v1 :: v2 :: nil => match ora_eq3 v1 v2 with
                                              | true3 => default_value (type_of_value v1)
                                              | _ => v1 end
                         | _ => Value_Z None end)
  :: ("case", case_by ora_truth)
  (* strings *)
  :: ("||", fun l => ora_concat (map (fun v => match to_ts v with Some t => Value_string (Some (ora_date_text t)) | None => v end) l))
  :: ("concat", fun l => ora_concat (map (fun v => match to_ts v with Some t => Value_string (Some (ora_date_text t)) | None => v end) l))
  (* dates *)
  :: ("to_date", fun l => match l with
                          | v :: f :: nil => match text_of v, text_of f with Some s, Some fmt => ora_to_date s fmt | _, _ => Value_T None end
                          | v :: nil => match text_of v with Some s => ora_to_date s "DD-MON-RR" | None => Value_T None end
                          | _ => Value_T None end)
  :: ("cast_date", fun l => match l with 
                            | Value_string (Some s) :: nil => match parse_timestamp s with Some t => VTs t 0 | None => Value_Err "ORA-01861: literal does not match format string" end
                            | v :: nil => match to_ts v with Some t => VTs t 0 | None => Value_T None end
                            | _ => Value_T None end)
  :: ("to_char", fun l => match l with
                          | v :: f :: nil => match to_ts v, text_of f with 
                                             | Some t, Some fmt => Value_string (Some (pg_format (S (String.length fmt)) t fmt))
                                             | None, _ => Value_string (text_of v)
                                             | _, _ => Value_string None end
                          | v :: nil => match to_ts v with Some t => Value_string (Some (ora_date_text t)) | None => Value_string (text_of v) end
                          | _ => Value_string None end)
  :: ("to_number", fun l =>
        let conv v := if ora_isnull v then Value_D None
                      else match strict_conv v with Some n => value_of_num n
                           | None => Value_Err "ORA-01722: invalid number" end in
        match l with
        | v :: nil => conv v
        (* a format model: its group separators and currency signs ([,] [G] [$] [L]) are not part of the
           number; the digits [9] [0] and the point [.] [D] only bound the digits (documentation) *)
        | v :: f :: nil => if ora_isnull f then Value_D None
                           else match text_of v with
                                | Some s => conv (Value_string (Some (string_of_list_ascii
                                              (filter (fun c => negb (existsb (Ascii.eqb c) (list_ascii_of_string ",$")))
                                                      (list_ascii_of_string s)))))
                                | None => conv v end
        | _ => Value_Err "wrong number of arguments" end)
  :: ("sysdate", fun _ => VTs statement_time 0)
  :: ("systimestamp", fun _ => VTsTz statement_time 6)
  :: ("add_months", fun l => match l with
                             | v :: n :: nil => match to_ts v, strict_conv n with
                                                | Some t, Some k => VTs (ora_add_months t (Qc_trunc (Qc_of_num k))) 0
                                                | _, _ => Value_T None end
                             | _ => Value_T None end)
  :: ("last_day", fun l => match l with
                           | v :: nil => match to_ts v with
                                         | Some t => let '(y, m, _) := civil_from_days (ts_days t) in VTs (ts_of (days_from_civil y m (days_in_month y m)) (ts_usec t)) 0
                                         | None => Value_T None end
                           | _ => Value_T None end)
  :: ("months_between", fun l => match l with
                                 | a :: b :: nil => match to_ts a, to_ts b with
                                                    | Some x, Some y => Value_Q (Some (ora_months_between x y))
                                                    | _, _ => Value_Q None end
                                 | _ => Value_Q None end)
  :: ("extract", fun l => match l with
                          | Value_string (Some fld) :: v :: nil => 
                            match to_ts v with
                            | Some t => let '(y, m, d) := civil_from_days (ts_days t) in
                                        match string_map upper_ascii fld with
                                        | "YEAR" => Value_Z (Some y) | "MONTH" => Value_Z (Some m) | "DAY" => Value_Z (Some d)
                                        | "HOUR" => Value_Z (Some (ts_usec t / 3600000000)) 
                                        | "MINUTE" => Value_Z (Some ((ts_usec t / 60000000) mod 60))
                                        | "SECOND" => Value_Z (Some ((ts_usec t / 1000000) mod 60))
                                        | _ => Value_Err "ORA-30076: invalid extract field for extract source" end
                            | None => Value_Z None end
                          | _ => Value_Z None end)
  :: ("length", ora_str1 (fun s => Value_Z (Some (Z.of_nat (char_length s)))))
  :: ("upper", ora_str_fun1 upper_s) :: ("lower", ora_str_fun1 lower_s)
  :: ("trim", ora_str_fun1 (fun s => string_rtrim (string_ltrim s)))
  (* [LTRIM (s, set)], [RTRIM (s, set)]: a set of characters; [TRIM (c FROM s)] *)
  :: ("ltrim", f_trim_set ora_skit 1) :: ("rtrim", f_trim_set ora_skit 2)
  :: ("trim_both", f_trim_set ora_skit 0) :: ("trim_leading", f_trim_set ora_skit 1) :: ("trim_trailing", f_trim_set ora_skit 2)
  (* [LPAD], [RPAD] (a space by default), [TRANSLATE], [INITCAP], [ASCII], [CHR]; [''] is NULL *)
  :: ("lpad", f_pad ora_skit true false) :: ("rpad", f_pad ora_skit false false)
  :: ("translate", f_translate ora_skit)
  :: ("initcap", f_text1 ora_skit initcap_cp)
  :: ("ascii", fun l => match texts ora_skit l with
                        | Some (s :: nil) => Value_Z (Some (ord_of s))
                        | _ => Value_Z None end)
  :: ("chr", fun l => match l with
                      | v :: nil => match sk_int ora_skit v with
                                    | Some n => Value_string (Some (string_of_bytes (my_char_bytes n)))
                                    | None => Value_string None end
                      | _ => Value_Err "ORA-00909: invalid number of arguments" end)
  :: ("substr", ora_substr)
  :: ("replace", fun l => match l with
                          | s :: f :: nil => match text_of s, text_of f with
                                             | Some s, Some f => Value_string (Some (string_replace s f EmptyString))
                                             | _, _ => Value_string None end
                          | s :: f :: t :: nil => match text_of s, text_of f, (if ora_isnull t then Some EmptyString else text_of t) with
                                                  | Some s, Some f, Some t => Value_string (Some (string_replace s f t))
                                                  | _, _, _ => Value_string None end
                          | _ => Value_string None end)
  :: ("instr", fun l => match l with
                        | s :: sub :: nil => match text_of s, text_of sub with
                                             (* the position in characters *)
                                             | Some s, Some sub => let i := string_index sub s in
                                                                   Value_Z (Some (if (0 <? i)%Z then Z.of_nat (char_length (String.substring 0 (Z.to_nat i - 1) s)) + 1 else i))
                                             | _, _ => Value_Z None end
                        | _ => Value_Z None end)
  (* conversions *)
  :: ("cast_string", fun l => match l with v :: nil => Value_string (text_of v) | _ => Value_string None end)
  :: ("cast_numeric", fun l => match l with
                               | v :: nil => match conv v with Some n => value_of_num n | None => Value_Z None end
                               | _ => Value_Z None end)
  :: ("cast_int", fun l => match l with
                           | v :: nil => match conv v with 
                                         | Some n => value_of_num (num_round n 0)
                                         | None => Value_Z None end
                           | _ => Value_Z None end)
  :: nil.

Definition ora_aggregate_table : list (string * (list value -> value)) :=
     ("count", agg_count_by ora_isnull)
  :: ("count(*)", fun l => Value_Z (Some (Z.of_nat (List.length l))))
  :: ("sum", agg_sum_by ora_isnull strict_conv)
  :: ("avg", agg_avg_by ora_isnull strict_conv)
  :: ("min", agg_extremum_by ora_isnull ora_order is_Lt)
  :: ("max", agg_extremum_by ora_isnull ora_order is_Gt)
  :: ("listagg", agg_concat_by ora_isnull "")
  :: ("listagg_sep", agg_concat_sep_by ora_isnull "")
  :: ("variance", agg_var_by ora_isnull strict_conv true)
  :: ("var_samp", agg_var_by ora_isnull strict_conv true)
  :: ("var_pop", agg_var_by ora_isnull strict_conv false)
  (* [PERCENTILE_CONT], [PERCENTILE_DISC], [MEDIAN] (exact [NUMBER]), the hypothetical ranks *)
  :: ordered_set_table true ora_isnull strict_conv ora_order.

(** The constructs of OceanBase in Oracle mode, from its documentation (the repository
    [oceanbase-doc], pages of the SQL reference of the Oracle mode): [UNION [ALL]], [INTERSECT]
    and [MINUS] (no [ALL] for the last two, and no [EXCEPT]); [FULL], [LEFT] and [RIGHT]
    [OUTER JOIN]; [LATERAL] derived tables (since V4.3.1); [ROWS] and [RANGE] window frames
    (no [GROUPS]); [ORDER BY ... NULLS FIRST/LAST]; [OFFSET ... FETCH FIRST ... ROWS]. There is no
    [FILTER] clause on aggregates, and no boolean type. The source of OceanBase does not contain
    the parser of the Oracle mode: what is established by the source (the engine is shared)
    is stated with the corresponding functions above. *)
Definition ora_supports (f : feature) : bool :=
  match f with
  | F_Intersect_All | F_Except_All | F_Frame_Groups | F_Filter_Agg | F_Cond_Value | F_Frame_Exclusion | F_Rec_Aggregate => false
  (* ORA-00934: group function is not allowed here; ORA-01791: not a SELECTed expression *)
  | F_Group_Aggregate | F_Order_Not_Selected | F_Frame_Bounds | F_Ntile_Zero | F_Lambda_Invalid | F_Range_Offset_Keys => false
  (* ORA-00979: not a GROUP BY expression *)
  | F_Bare_Column => false
  | _ => true
  end.

Definition canon_ora (v : value) : value :=
  if ora_isnull v then Value_Z None else canon_numeric v.

Definition OceanBaseOracle : vsem :=
  mk_vsem "OceanBase (Oracle mode)"
          (table_of_list (like_table ora_skit false (fun c => c) (fun c => c) None
                          ++ ("regexp_like", rx_like ora_rx false) :: ("not regexp_like", fun l => negb3 (rx_like ora_rx false l))
                          :: ora_pred_table))
          (table_of_list (sys_table default_env "OceanBase (Oracle mode)" ++ ora_symbol_table))
          (table_of_list ora_aggregate_table)
          ora_isnull
          ora_truth
          (fun b => match b with true3 => Value_Z (Some 1) | false3 => Value_Z (Some 0) | unknown3 => Value_Z None end)
          ora_eq3
          ora_order
          canon_ora
          false
          ora_supports
          false
          (fun p l => ora_pred_error p l || bad_escape ora_skit p l || rx_bad ora_rx ("regexp_like" :: "not regexp_like" :: nil)%string p l)
          (* a [NUMBER] has no display scale: [1.50] is [1.5] *)
          (fun v => match v with Value_D (Some (q, _, _)) => Value_Q (Some q) | _ => v end)
          (fun _ => false)
          (fun _ _ l => l)
          (fun l => l)
          (fun v => v) (fun v => v)
          (fun v => v) false false
          (fun _ => None)
          NullValues.value_of_rat
          Cell_Value
          (fun _ => false).
