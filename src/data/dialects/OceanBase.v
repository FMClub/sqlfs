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
  | F_Frame_Exclusion | F_Rec_Aggregate | F_Group_Aggregate | F_Frame_Bounds | F_Ntile_Zero | F_Range_Offset_Keys => false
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
Definition ob_my_vs (d : vsem) : vsem :=
  let funs := ob_my_funs (vs_eq3 d) (vs_symb d) in
  {| vs_name := vs_name d; vs_pred := vs_pred d;
     vs_symb := fun s => match string_assoc _ s funs with Some f => Some f | None => vs_symb d s end;
     vs_agg := vs_agg d;
     vs_is_null := vs_is_null d; vs_truth := vs_truth d; vs_of_truth := vs_of_truth d; vs_eq3 := vs_eq3 d;
     vs_order := vs_order d; vs_canon := vs_canon d; vs_nulls_smallest := vs_nulls_smallest d;
     vs_supports := vs_supports d;
     vs_scalar_first := vs_scalar_first d; vs_pred_error := vs_pred_error d; vs_const := vs_const d;
     vs_truth_error := vs_truth_error d; vs_cmp_coerce := vs_cmp_coerce d; vs_unify := vs_unify d;
     vs_window_arg := vs_window_arg d; vs_window_result := vs_window_result d;
     vs_tmp_store := vs_tmp_store d; vs_merge_subquery_items := vs_merge_subquery_items d;
     vs_tmp_dedup := vs_tmp_dedup d;
     vs_table_fun := vs_table_fun d; vs_of_rat := vs_of_rat d; vs_client := vs_client d |}.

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
  | F_Group_Aggregate | F_Order_Not_Selected | F_Frame_Bounds | F_Ntile_Zero | F_Range_Offset_Keys => false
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
          Cell_Value.
