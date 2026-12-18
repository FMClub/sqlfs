# To-do list for a complete formal semantics of SQL queries

This is the work plan; `docs/CHECKLIST.md` says what is done. Each item says **what** to do, **where**
(files), **how** (design), **sources** (where the truth is established), **done when** (acceptance, checked by the
build), and **depends on**. Items are in the order in which they should be done. Every item ends with: update
`docs/CHECKLIST.md` and `docs/OPEN_ISSUES.md` I9, one pull request, a comment on PR #1.

Rules for all items (from the project's standing instructions):
- Do not guess a dialect's behaviour: read its source (`MariaDB/server`, `pingcap/tidb`, `oceanbase/oceanbase`, `postgres/postgres`,
  `mysql/mysql-server`, `sqlite/sqlite`, Percona and PolarDB documentation) and cite the file or page in the Coq comment and in `docs/DIALECTS.md`.
- A behaviour which cannot be established is recorded as an open question in a pull request, marked unresolved, never approximated silently.
- Repository artefacts are in English.
- Direction problems go to `docs/OPEN_ISSUES.md`; detail problems are fixed directly.

---------------------------------------------------------------------------------------------------------

## Phase 1. Foundations of the value model

These change the type of values or of results, so they come first: every function of Phase 2 depends on them.

### 1.1 Results with errors (I3, ledger 14) — DONE
- **What**: a query may fail (division by zero in PostgreSQL, `CAST('a' AS INT)` in strict modes, integer overflow, a scalar
  subquery which returns two rows, `cte_max_recursion_depth` exceeded). Today these are NULL.
- **How**: add to the `dialect` record an error value, `error : error_kind -> value`, and `is_error : value -> bool`; make `E_Fun`, `E_Agg`, `E_Case`, `E_Cond`,
  `C_Pred` propagate an error value strictly (an error argument gives an error, except where the engine short-circuits: `CASE`, `AND`/`OR`, `COALESCE`
  evaluate lazily in PostgreSQL and MySQL; record per construct whether evaluation is lazy). Add `eval_query_result : ... -> result` where
  `result = Rows (list tuple) | Error error_kind`. Conditions: extend `bool3` handling with an error flag or evaluate conditions to `option bool3`.
  Make the choice per dialect through a flag `errors_on_div_zero` etc., so MySQL (NULL plus warning in `SELECT`) and PostgreSQL (error) differ.
- **Sources**: PostgreSQL `src/backend/utils/adt/*.c` (`ereport(ERROR, ...)`); MySQL `sql_mode` documentation (`ERROR_FOR_DIVISION_BY_ZERO`, strict mode only affects DML);
  MariaDB/TiDB/OceanBase source for `division by zero`, `Truncated incorrect ... value`; SQLite never raises on arithmetic.
- **Files**: `SqlFull.v` (`dialect`, `eval_*`), `Dialects.v`, all dialect files, `SqlFullFacts.v` (lemmas change), tests.
- **Done when**: tests show `SELECT 1/0` is an error in PostgreSQL and Oracle mode, NULL in MySQL, MariaDB, TiDB (default), SQLite; an error in an unused `CASE` branch does not
  surface; a query with an error in a `WHERE` row that is filtered out earlier by another condition follows the dialect's evaluation order (documented as unspecified where it is).
- **Depends on**: nothing; do first because all later items return errors.

### 1.2 Numeric tower
Split `value` into exact decimal with scale, binary floating point, and fixed-width integers, per dialect.
- **1.2.1 Decimal scale and precision. — DONE** (`Value_D (q, f, s)`: exact value, digits held, scale;
  PostgreSQL `numeric` rules with `select_div_scale`; MySQL-family `decimal.c` rules, 9-digit units, quotient truncated and
  displayed with the dividend's scale plus `div_precision_increment`; literals keep their scale, are `REAL` in SQLite and
  scale-less `NUMBER` in Oracle mode; `DECIMAL(p,s)` columns store values rounded to `s`; tests `Test_Decimal.v`;
  OceanBase cases `length(0.00)` and `4/3 = 1.333333333` now pass. Not covered: the caps of precision (65 digits in MySQL,
  1000 in PostgreSQL) and overflow, which come with 1.2.3.)
  Original plan: Add `Value_D : option (Z * nat)` (unscaled value and scale) or equivalent; reprove the ordered-type instance `OVal`
  (`value_compare`, equality is by numeric value, scale is not part of identity for `GROUP BY`/`DISTINCT` but is for display and `length`). Rules: `+`, `-` scale = max; `*` scale = sum;
  `/` scale per dialect (MySQL/MariaDB/TiDB/Percona/PolarDB: scale of dividend + `div_precision_increment`; OceanBase: see source `ob_number`/`ObNumber` internal precision, which explains `4/3 = 1.333333333`;
  PostgreSQL: `numeric` division scale rule `select_div_scale`; Oracle mode: 38 significant digits); `ROUND`, `TRUNCATE`, `CAST(.. AS DECIMAL(p,s))` with overflow and rounding rule; `SUM`/`AVG` scale rules.
  *Done when*: the 6 remaining OceanBase conformance cases pass (`length(0.00)` is 4; `4/3 = 1.333333333`), `SELECT 1.0 = 1.00` is true, `SELECT 1.50 || ''` is `1.50` in PostgreSQL.
- **1.2.2 Floating point. — DONE** (`IEEE.v`: rounding of a rational to binary64/binary32, ties to even,
  overflow, subnormals; the shortest round-trip text of PostgreSQL (`d2s.c`) and of the MySQL family (`my_gcvt`), SQLite's
  `%!.15g`; `Value_F`; PostgreSQL `float8`/`float4` arithmetic with its errors, NaN and infinities, `rint`, casts to and
  from `numeric`; MySQL doubles, strings converted to doubles, sums rounded at each addition, binary32 `FLOAT`; SQLite
  `REAL`; tests `Test_Float.v`. Open: Oracle `BINARY_DOUBLE`, `extra_float_digits` values other than the default,
  `REAL_AS_FLOAT`, trigonometric and logarithmic functions (with Phase 2.1).)
  Original plan: Add `Value_F` with IEEE 754 binary64/binary32 semantics (round to nearest even, `NaN`, `±Infinity`, `-0`); implement it over `Z` mantissa/exponent
  (a verified soft-float, or use the Flocq library if it is acceptable as a dependency; decide and record). Rules per dialect: PostgreSQL `float4`/`float8` text output (shortest round-trip, `extra_float_digits`),
  `NaN` sorts greatest and equals itself; MySQL `DOUBLE`, `FLOAT`, `REAL` (`REAL_AS_FLOAT` mode), no `NaN` stored; SQLite `REAL` (no `NaN`, becomes NULL); Oracle `BINARY_DOUBLE` vs `NUMBER`.
  *Done when*: `0.1+0.2` is `0.30000000000000004` where the engine gives it; sqllogictest `R` columns match without the `%.3f` rounding being relied on for non-trivial cases.
- **1.2.3 Integer types and overflow. — DONE** (`Value_I (z, w)`: PostgreSQL `smallint`/`integer` and MySQL
  `BIGINT UNSIGNED`; `Value_Z` is the 64-bit `bigint`. PostgreSQL: the result has the wider type, overflow is an error,
  literals are `integer`, `bigint` or `numeric` by size, `CAST` to each width; MySQL: `BIGINT` arithmetic, unsigned when
  an operand is unsigned, overflow is an error, literals above 2^63 - 1 are unsigned and above 2^64 - 1 decimal,
  `CAST(... AS UNSIGNED)` modulo 2^64; SQLite: an overflow gives a `REAL`, `sum` fails with `integer overflow`;
  translator: PostgreSQL integer columns and MySQL unsigned columns; tests `Test_Integer.v`. Open:
  `NO_UNSIGNED_SUBTRACTION`, `TINYINT`/`MEDIUMINT` column ranges on insertion (DML), Oracle `NUMBER` precision.)
  Original plan: Types `TINYINT`..`BIGINT`, `UNSIGNED`, PostgreSQL `int2/int4/int8`, SQLite 64-bit with float promotion on overflow, Oracle `NUMBER`.
  Rules: arithmetic overflow is an error (MySQL: `BIGINT value is out of range`), `BIGINT UNSIGNED` minus gives error unless `NO_UNSIGNED_SUBTRACTION`, `abs(INT_MIN)`, literal typing (smallest type that fits).
  *Done when*: `SELECT 9223372036854775807 + 1` is an error in PostgreSQL/MySQL and a float in SQLite.
- **1.2.4 Numeric text. — DONE with 1.2.1 and 1.2.2** (decimals print their scale, floats the text of each engine,
  integers their digits; open: the Oracle-mode text of a `NUMBER` below 1 (`.5` in Oracle Database), which the
  OceanBase formatter (`ObNumber::format`, no trailing zeros in Oracle mode) does not establish either way.)
  Original plan: Output of numbers as text for `CAST(.. AS CHAR)` and concatenation per dialect (`1e+20`, `1.0E10`, trailing zeros).
- **Depends on**: 1.1.

### 1.3 Strings: collations, charsets, padding — DONE (see the status below)

Status: `Collation.v` with weights generated by `tools/collation/gen_collations.py` from the engines' own
tables (`utf8mb4_general_ci`, `utf8mb4_0900_ai_ci` (UCA 9.0.0), `utf8mb4_unicode_520_ci`, `utf8mb4_unicode_ci`,
`utf8mb4_bin`, SQLite `BINARY`/`NOCASE`/`RTRIM`, PostgreSQL `C`), UTF-8 decoding, expansions (`ß` = `ss`),
`PAD SPACE`/`NO PAD`, `LIKE`/`LOCATE`/`INSTR` by characters and collation, `COLLATE` (`Value_C`) with the
precedence of an explicit collation and `Illegal mix of collations`, `CHAR(n)` columns of MySQL without their
trailing spaces; tests `Test_Collation.v`. Open (recorded in `docs/OPEN_ISSUES.md`): MariaDB's
`utf8mb4_uca1400_ai_ci` is approximated by UCA 9.0.0 (its tables are generated at build time and are not in the
source); weights above U+02FF use the code point (UCA implicit weights); column-level collations and the
coercibility of columns vs. literals; PostgreSQL ICU and libc collations; PostgreSQL `char(n)`; charsets other
than UTF-8; `BINARY` strings and `bytea`.

- **What**: model a collation as a record: comparison function, sort key function, `PAD SPACE`/`NO PAD`, case and accent sensitivity, and the charset's validity rules.
  Today: byte-wise, case-insensitive with optional `PAD SPACE` (`mysql_vs`).
- **How**: `collation := { coll_name; coll_cmp : string -> string -> comparison; coll_key : string -> string; coll_pad : bool }`; instances: `binary`, `utf8mb4_bin`, `utf8mb4_general_ci`,
  `utf8mb4_0900_ai_ci`, `utf8mb4_0900_as_cs`, `utf8mb4_unicode_ci`, `utf8mb4_uca1400_ai_ci` (MariaDB), `latin1_swedish_ci`, SQLite `BINARY`/`NOCASE`/`RTRIM`, PostgreSQL `C`/`en_US.utf8` (glibc, ICU: document that
  these depend on the OS and cannot be fully specified; choose `C` and ICU root collation as the two models). Implement accent folding via a table generated from the engine's collation data
  (`strings/ctype-uca*.c`, `ctype-utf8.c` in MariaDB; MySQL `strings/ctype-uca.cc`; TiDB `pkg/util/collate/*`; OceanBase `deps/oblib/src/lib/charset/*`).
  Add `COLLATE` as an expression and the collation precedence rules (coercibility: explicit > column > literal; "illegal mix of collations" error).
  Strings become `list` of code points or bytes with an explicit charset; `LENGTH` (bytes) vs `CHAR_LENGTH` (characters); `UPPER`/`LOWER` per charset.
- **Done when**: `'a' = 'A'`, `'a' = 'á'`, `'a' = 'a '` give the engine's answers for each default collation (matrix in `docs/DIALECTS.md` verified against the engine source), `ORDER BY` of a mixed string set
  matches `utf8mb4_0900_ai_ci` weights for Latin and common scripts.
- **Depends on**: 1.1 (illegal mix is an error).

### 1.4 Booleans and truth values per dialect — DONE (dialect field `truth_error`: PostgreSQL accepts only a boolean
or a boolean literal string as a condition, other values are type errors; MySQL and SQLite read the numeric
prefix; Oracle mode has no condition values (`F_Cond_Value`); tests `Test_Truth.v`. Open: PostgreSQL's untyped
`NULL` vs a typed NULL is not distinguished, so every NULL is accepted as a condition.)
- **What**: PostgreSQL `boolean` type, `IS TRUE`; MySQL/MariaDB/TiDB: `TRUE` is `1`, comparisons yield 0/1/NULL; SQLite same; Oracle mode: no boolean type in SQL, conditions cannot be selected.
- **How**: finish `truth_of_value`/`value_of_truth` for every dialect (strings and numbers as conditions: MySQL `WHERE 'abc'` is false with a warning, `WHERE '1abc'` true; PostgreSQL error;
  SQLite numeric prefix rules); `F_Cond_Value` per dialect.
- **Done when**: a table of `WHERE <non-boolean>` behaviours matches each engine.

### 1.5 Dates, times, intervals — DONE (see the status below)

Status: `Temporal.v` (proleptic Gregorian calendar, ISO weeks, texts, parsing, `DATE_FORMAT`/`to_char`
patterns, the time of the statement as a parameter), `Value_T`/`Value_V`; PostgreSQL date/timestamp/interval
arithmetic, `EXTRACT`/`date_part`/`date_trunc`/`to_char`/`make_date`/casts with errors; MySQL family dates as numbers
(`YYYYMMDD`), `+ INTERVAL`, `DATE_ADD`/`DATEDIFF`/`TIMESTAMPDIFF`/`YEAR`..`MICROSECOND`/`WEEK` (mode 0)/`DATE_FORMAT`/
`LAST_DAY`/`TO_DAYS`/`UNIX_TIMESTAMP`/casts (NULL on invalid); SQLite `date`/`time`/`datetime`/`julianday`/`unixepoch`/
`strftime` with modifiers (no clamping of months); Oracle mode `DATE` with time, `date +/- n`, `date - date`, `TO_DATE`
(any separator), `TO_CHAR`, `NLS_DATE_FORMAT` `DD-MON-RR`, `ADD_MONTHS`, `LAST_DAY`, `MONTHS_BETWEEN`, `EXTRACT`; the
translator reads temporal literals, `INTERVAL n unit` and temporal columns; tests `Test_Date.v`. Open: time zones
other than UTC and `AT TIME ZONE`, `WEEK` modes other than 0, `STR_TO_DATE`, PostgreSQL `age` and `justify_*`, zero
dates of MySQL (`NO_ZERO_DATE` concerns insertion), leap seconds, years outside 1..9999 for MySQL, the `RR` year rule.

- **What**: types `DATE`, `TIME`, `DATETIME`/`TIMESTAMP` (with and without time zone), `YEAR`, `INTERVAL`; calendar (proleptic Gregorian), leap years, ranges per dialect
  (MySQL `1000-01-01`..`9999-12-31` for `DATETIME`, `1970`..`2038` for `TIMESTAMP`; PostgreSQL 4713 BC..294276 AD), fractional seconds precision (0..6), zero dates and `NO_ZERO_DATE`.
- **How**: `Value_Date`, `Value_Time`, `Value_Timestamp` over `Z` (days or microseconds); parsing of literals and implicit string conversion; arithmetic (`date + interval`, month-end rules: `Jan 31 + 1 month`);
  `EXTRACT`, `DATE_TRUNC`/`DATE_FORMAT`/`TO_CHAR`/`STR_TO_DATE`/`strftime` (SQLite: dates are strings/numbers: implement the SQLite date functions on text and Julian day numbers); time zone as a parameter (`time_zone`, `TimeZone`),
  `CURRENT_*` and `NOW()` as a query-level constant (statement start) given in the environment.
- **Sources**: PostgreSQL `src/backend/utils/adt/datetime.c`, `timestamp.c`; MySQL/MariaDB `sql/sql_time.cc`, `sql/item_timefunc.cc`; TiDB `pkg/types/time.go`; SQLite `src/date.c`; OceanBase `deps/oblib/src/lib/timezone`.
- **Done when**: the `date`/`time` families of sqllogictest `test/evidence` and the OceanBase `mysql_test` date files run; every date function of Phase 2.7 has a value-level spec.
- **Depends on**: 1.1, 1.2.

### 1.6 JSON — DONE (see the status below)

Status: `Json.v` (values, RFC 8259 parsing, normalization of objects as MySQL and `jsonb` do it, texts, the
path language of MySQL and SQLite with negative indices, containment); `Value_J`; PostgreSQL `json` (text kept) and
`jsonb`, `->`, `->>`, `#>`, `#>>`, `@>`, `<@`, `?`, `jsonb_typeof`, `jsonb_array_length`, `jsonb_build_object/array`,
`to_jsonb`; MySQL `JSON_EXTRACT`, `->`, `->>`, `JSON_UNQUOTE`, `JSON_OBJECT`, `JSON_ARRAY`, `JSON_QUOTE`, `JSON_VALID`,
`JSON_TYPE`, `JSON_LENGTH`, `JSON_KEYS`, `JSON_CONTAINS`, comparison of JSON scalars with SQL values; SQLite `json`,
`json_extract`, `->`, `->>`, `json_array`, `json_object`, `json_type`, `json_valid`, `json_array_length`; tests
`Test_Json.v`. Open: wildcards in paths, `JSON_SET`/`INSERT`/`REPLACE`/`REMOVE`, the JSON aggregates, `JSON_TABLE` and
`json_each` (Phase 3.4), SQL/JSON path of PostgreSQL (`jsonb_path_query`), SQLite's JSON subtype, the JSON functions
of Oracle mode (`JSON_VALUE`, `JSON_QUERY`), the order of JSON values of different types.

- **What**: a JSON value type (`Value_Json`), with the three semantics: MySQL/MariaDB/TiDB/OceanBase (binary JSON, ordering across types, `JSON_*` functions, paths `$.a[1]`), PostgreSQL (`json` text and `jsonb`, operators `->`, `->>`, `#>`, `@>`, `?`, SQL/JSON path
  `jsonb_path_query`), SQLite (`json1`: JSON as text, `json_extract`, `->`, `->>`, `json_each`, `json_tree`).
- **How**: an abstract syntax of JSON, parsing and printing per dialect (key order, duplicate keys, number formatting), path language interpreters (MySQL path, SQL/JSON path, SQLite path), comparison and ordering rules,
  `JSON_TABLE`/`json_each`/`jsonb_array_elements` as table functions (Phase 3.4).
- **Sources**: MySQL `sql/json_dom.cc`, `json_path.cc`; PostgreSQL `src/backend/utils/adt/json*.c`, `jsonpath*.c`; SQLite `ext/misc/json1`/`src/json.c`; MariaDB `sql/item_jsonfunc.cc`; TiDB `pkg/types/json_binary.go`.
- **Depends on**: 1.2, 1.3.

### 1.7 Other types — DECIDED (decision record below; the exclusions are proposals for the user to accept)

| Type | Decision | Reason |
|---|---|---|
| PostgreSQL arrays (`ARRAY[...]`, `unnest`, `ANY(array)`, `array_agg`) | to model with Phase 3.4 (table functions) and 2.5 (aggregates) | used by queries (`ANY`, `unnest`) |
| Composite / row types | modelled as row values (Phase 3.7) | |
| MySQL `ENUM` and `SET` | to model with Phase 4.2: an `ENUM` sorts by its index, compares as its text | changes `ORDER BY` results |
| `BINARY`/`VARBINARY`/`BLOB`, `bytea`, `BIT` | to model with the charsets (1.3 follow-up): byte strings, `binary` collation | changes comparisons |
| PostgreSQL ranges and multiranges | proposed out of scope | PostgreSQL only, no counterpart in the other engines |
| `uuid`, `inet`/`cidr`, `macaddr` | proposed out of scope | PostgreSQL only; text-like semantics |
| Geometric and spatial types (OGC functions) | proposed out of scope | a separate standard (SQL/MM); large |
| Full-text search (`MATCH ... AGAINST`, `tsvector`) | proposed out of scope | relevance ranking is implementation defined |
| XML | proposed out of scope | rarely used in the target engines |

Original plan:
- **Arrays** (PostgreSQL: any type, 1-based, `ARRAY[..]`, `unnest`, `array_agg`, `ANY(array)`, slicing), composite/row types, **ranges and multiranges**, `enum`, `uuid`, `inet/cidr`, `bit`, `bytea`, MySQL `ENUM`/`SET`/`BIT`/`BINARY`/`BLOB`,
  geometric and spatial types (OGC functions: decide scope), full-text (`MATCH .. AGAINST`, `tsvector`/`tsquery`): decide per type whether a full model or an explicit exclusion note in `docs/DIALECTS.md` (with the reason) is right;
  exclusions must be listed in the checklist as "out of scope", not left implicit.
- **Depends on**: 1.2, 1.3.

### 1.8 SQLite dynamic typing — DONE for comparisons (core hook `cmp_coerce` with the affinity of the column
expressions (`attr_affinity`): NUMERIC affinity applied to a TEXT or untyped operand, TEXT affinity to an untyped one;
REAL results and integer overflow with 1.2; `typeof`). Open: affinity of `CAST` expressions and of subquery columns in
`IN`, `BLOB`.
- **What**: five storage classes, column affinity (`INTEGER`, `TEXT`, `BLOB`, `REAL`, `NUMERIC`) applied on comparison and on `CAST`, `typeof`, `||` and arithmetic on all classes, integer overflow to real, `GROUP BY` and
  `DISTINCT` identity of `1` and `1.0`, expression affinity (a column's affinity propagates through `+`? no: only through the column reference and `CAST`).
- **Sources**: `https://www.sqlite.org/datatype3.html`, `src/expr.c` (`sqlite3ExprAffinity`, `sqlite3CompareAffinity`), `src/vdbe.c`.
- **Done when**: the type-affinity tables of the SQLite documentation reproduce, and the `evidence` sqllogictest files for SQLite pass for all queries (today 128).

### 1.9 Implicit conversion matrix and `CAST` — PARTLY DONE

Done (value level): casts per dialect to integer of each width, unsigned, numeric/decimal(p,s), float4/float8/double,
string, boolean, date/time/timestamp/interval, JSON; the conversions of comparisons (MySQL strings to numbers, dates
from strings and numbers, SQLite affinity, PostgreSQL literals read as booleans/dates, Oracle `ORA-01722`). Still to
do, with the static typing of TODO 6.2 on which it depends: the result type of `UNION`, `CASE`, `COALESCE`,
`GREATEST` (PostgreSQL `UNION types ... cannot be matched`, MySQL aggregation of types), and the typing of `NULL` and
of unknown-type literals of PostgreSQL. The common types of the branches of `UNION`, `CASE`, `COALESCE` are in `src/data/dialects/Typing.v` (with 6.2).

Original plan:
- **What**: for each ordered pair of types and each dialect: implicit conversion allowed? result type? error or warning? (e.g. MySQL string to number prefix parse; PostgreSQL no implicit text-to-number but `unknown` literals resolved from context;
  Oracle mode string/number conversion with `NLS` settings; SQLite affinity). `CAST` to each type: parsing rules and failure behaviour. Type resolution for `UNION`, `CASE`, `COALESCE`, `GREATEST`.
- **How**: a type lattice per dialect `common_type : type -> type -> option type`; literal typing; resolved types used by `SELECT`, `UNION`, `VALUES`. Introduce `typeof_sexpr` (static type inference) since conversions depend on static types (ties to 6.2).
- **Sources**: PostgreSQL `src/backend/parser/parse_coerce.c`, `parse_oper.c`; MySQL `sql/item_cmpfunc.cc` (`Arg_comparator`), `sql/field.cc`; TiDB `pkg/expression/builtin_cast.go`, `pkg/types/etc.go`.
- **Depends on**: 1.2–1.8.

### 1.10 `sql_mode` and session variables as parameters — DONE for the MySQL family

Done: `my_session` (`MySQL.v`) with the default collation (padding, case), `div_precision_increment`,
`PIPES_AS_CONCAT`, `ONLY_FULL_GROUP_BY`, `group_concat_max_len`; default sessions of MySQL, MariaDB,
TiDB, OceanBase MySQL mode, Percona, PolarDB from their sources (`Test_Session.v`). The variables which
only change parsing (`ANSI_QUOTES`, `NO_BACKSLASH_ESCAPES`, `HIGH_NOT_PRECEDENCE`) have no counterpart in
the abstract syntax. Still to come with the items they concern: `time_zone`, `DateStyle` (1.5),
`extra_float_digits` (1.2.2), `REAL_AS_FLOAT` (1.2.2), `NO_UNSIGNED_SUBTRACTION` (1.2.3), MariaDB
`sql_mode=ORACLE` (4.3), `tidb_*` and `ob_*` variables that change results (4.4, 4.8).

- **What**: a record `session` with the variables that change query results: `sql_mode` flags (`ANSI_QUOTES`, `PIPES_AS_CONCAT`, `ONLY_FULL_GROUP_BY`, `STRICT_TRANS_TABLES`, `NO_BACKSLASH_ESCAPES`, `PAD_CHAR_TO_FULL_LENGTH`,
  `REAL_AS_FLOAT`, `ERROR_FOR_DIVISION_BY_ZERO`, `ORACLE` in MariaDB, `NO_UNSIGNED_SUBTRACTION`), `div_precision_increment`, `group_concat_max_len`, `time_zone`, `default_collation`, `sql_auto_is_null`,
  PostgreSQL `standard_conforming_strings`, `DateStyle`, `extra_float_digits`, `search_path`, TiDB `tidb_*` that change results, OceanBase `ob_*`.
- **How**: make `vsem` a function of `session` (`vs_of d : session -> vsem`) with the dialect's defaults as `default_session d`; move hard-coded constants (`div_precision_increment`, `pad`, `ci`) into it.
- **Done when**: changing `sql_mode` in a test changes `||`, group-by acceptance, strings escapes as the engine does.

---------------------------------------------------------------------------------------------------------

## Phase 2. Functions, predicates, aggregates: the full lists per dialect

For each family below: (a) extract the engine's own list from its source (MySQL `sql/item_create.cc`; MariaDB `sql/item_create.cc`; PostgreSQL `src/include/catalog/pg_proc.dat` + `pg_operator.dat`; SQLite `src/func.c`, `date.c`, `json.c`,
`window.c` and the documentation of built-in functions; TiDB `pkg/expression/builtin.go` (the `funcs` map) and `pkg/parser/ast/functions.go`; OceanBase `src/sql/engine/expr/*` and `src/objit` function table; Percona/PolarDB: documentation diff against MySQL);
(b) generate a table `docs/functions/<dialect>.md` listing every function, its arity, its families and its status in the model (modelled / excluded with reason / not yet);
(c) model the functions with a source citation, with NULL, empty, error and type-conversion behaviour for each; (d) add acceptance (name, arity, argument types) per dialect; (e) one test file per family with cases from the engine's own test suite or manual.
Targets: every function of the table is either modelled or has an explicit exclusion reason.

- **2.1 Arithmetic and mathematics**: `mod`/`%`/`div`, `sqrt`, `cbrt`, `exp`, `ln`, `log`/`log2`/`log10`, trigonometry, `pi`, `degrees`/`radians`, `ceiling`, `sign`, `width_bucket`, `gcd`/`lcm`, `factorial`, `rand`/`random` (as a nondeterministic function: the set of results),
  bit operators `& | ^ ~ << >>` (MySQL 64-bit unsigned semantics), `bit_count`. Needs 1.2.
  **Status: DONE** — table and sources in `docs/functions/math.md`, tests in `src/testing/Test_Math.v`. The
  transcendental functions are computed exactly in fixed point and rounded once (`IEEE.v`), the `numeric`
  versions of PostgreSQL have the scales of `numeric.c`, the C compositions of each engine are kept
  (MySQL `LOG2`, `COT`, `DEGREES`). Exclusions: `rand()`/`random()` without seed (nondeterministic), `setseed`;
  `RAND(N)` gives the first number of its sequence on every row; OceanBase Oracle mode `NUMBER` math in Phase 4.
- **2.2 Strings**: `lower`, `lpad`/`rpad`, `substring_index`, `translate`, `initcap`, `ascii`/`chr`/`ord`/`char`, `split_part`, `format`, `overlay`, `position`/`strpos`/`locate`/`instr`, `repeat`, `reverse`, `trim` variants (`LEADING`/`TRAILING`/`BOTH`, character sets),
  `concat_ws`, `quote_ident`/`quote_literal`, `md5`/`sha1`/`sha2`, `hex`/`unhex`/`to_base64`, `soundex`, `space`, `insert`, `elt`/`field`/`find_in_set`, `like ... escape`, `ilike`, `similar to`, `regexp_*`. Needs 1.3.
  **Status: DONE** (except `similar to` and `regexp_*`, which are TODO 2.4). The table and the sources are in
  `docs/functions/strings.md`, and the tests in `src/testing/Test_String.v`. Algorithms on code points are in
  `StringFuns.v`, and the digests are in `Hash.v` (MD5, SHA-1, SHA-2, checked on the FIPS/RFC vectors).
  The translator reads `TRIM(... FROM ...)`, `POSITION(a IN b)`, `SUBSTRING(s FROM n FOR m)`,
  `OVERLAY(... PLACING ...)`, `LIKE ... ESCAPE` and `ILIKE`. Exclusions:
  - Unicode case folding: only ASCII is folded (open issue I9, row 24).
  - SQLite `printf`/`format`.
  - PostgreSQL `sha*` of `bytea`.
- **2.3 Comparison and conditional**: `in (list)` and `not in` NULL cases per dialect, `between symmetric`, `<=>`, `is distinct from`, `greatest`/`least` type rules, `decode` (Oracle), `nvl2`, `if`/`iif`/`ifnull`, `coalesce` type resolution, `nullif`.
  **Status: DONE**: the table is in `docs/functions/conditional.md`, the tests in `src/testing/Test_Cond.v`.
  Added in this item:
  - `BETWEEN SYMMETRIC`
  - Oracle `DECODE`
  - SQLite scalar `max`/`min` (the translator tells them from the aggregates by their arity)
  - MySQL `ISNULL()` and `INTERVAL()`
  - PostgreSQL `num_nulls`/`num_nonnulls`
  - SQLite `likely`/`unlikely`

  The result type of `COALESCE`/`CASE`/`GREATEST` is left to static typing (1.9 / 6.2): the value is
  printed the same either way.
- **2.4 Regular expressions**: three engines: PostgreSQL ARE (`~`, `~*`, `regexp_match`, `regexp_replace`, `regexp_split_to_table`), MySQL/MariaDB (ICU in MySQL 8, PCRE in MariaDB 10.0.5+, `REGEXP`, `REGEXP_LIKE/INSTR/REPLACE/SUBSTR`, flags `c i m n u`),
  TiDB (Go RE2 syntax), OceanBase (MySQL mode ICU; Oracle mode POSIX with Oracle flags), SQLite (extension, not built in: `REGEXP` operator calls a user function: record as "absent"). Model: a regex AST, parse per syntax, a matching semantics
  (leftmost-first for Perl-style, leftmost-longest for POSIX), flags, `NULL` handling. Verify the matcher with the engines' regex test files. Needs 1.3.
  **Status: DONE**. The model and its limits are described in `docs/functions/regex.md`.
  - `Regex.v` holds the syntax, the parser per flavour, the backtracking matcher, and the two match
    policies: leftmost-first, and PostgreSQL's greediness-based longest/shortest.
  - `RegexFuns.v` defines the functions of each dialect.
  - `Test_Regex.v` takes its cases from PostgreSQL's `regex.out` and from the manuals.
  - The translator reads `REGEXP`/`RLIKE`, `~`/`~*`/`!~`, `SIMILAR TO` and `substring(... from 'pattern')`.

  Excluded:
  - array-returning functions (`regexp_match`, `regexp_matches`, `regexp_split_*`);
  - the `x` flag and `\p{}` classes;
  - Unicode case folding.
- **2.5 Aggregates**: the list per dialect (`any_value`, `bit_xor`, `std`/`stddev*`, `variance`, `array_agg`, `json_agg`/`json_arrayagg`/`json_objectagg`, `count(distinct a, b)`, `corr`/`covar_*`/`regr_*`, `approx_count_distinct`, `bool_*`, `every`, `string_agg`/`group_concat`/`listagg` with every option,
  `first`/`last` (Oracle `KEEP`), `median`), empty-group results, `DISTINCT` + `FILTER` + `ORDER BY` combinations, overflow of `sum`, type of `sum`/`avg` results per dialect (MySQL `sum` of int is decimal; PostgreSQL `sum(int)` is `bigint`, `sum(bigint)` is `numeric`; SQLite integer overflow error).
  **Status: DONE** — table in `docs/functions/aggregates.md`, tests in `src/testing/Test_Aggregates.v`
  (`Aggregates.v`). Done in this item:
  - variance and standard deviation with each dialect's result type (PostgreSQL `numeric` scales of
    `numeric_stddev_internal`, MySQL `DOUBLE`);
  - the two-variable statistics (`covar_*`, `corr`, `regr_*`);
  - `bit_xor`, and the MySQL unsigned results of `BIT_AND`/`BIT_OR` on the empty group;
  - `any_value`;
  - the JSON aggregates of MySQL and PostgreSQL;
  - `count(distinct a, b)`.

  The translator reads aggregates of two arguments. Excluded:
  - `array_agg` (arrays, 2.8);
  - `approx_count_distinct` (not specified exactly);
  - Oracle `KEEP` (syntax, Phase 3);
  - ordered-set aggregates (2.6).
- **2.6 Ordered-set and hypothetical-set aggregates**: `percentile_cont`, `percentile_disc`, `mode`, `rank/dense_rank/percent_rank/cume_dist(args) WITHIN GROUP`, `MEDIAN` (Oracle, MariaDB window); new syntax `E_AggWithin` carrying the direct arguments and the `WITHIN GROUP (ORDER BY ..)`.
  **Status: DONE**. Documentation is in `docs/functions/aggregates.md` (second part) and tests in
  `src/testing/Test_OrderedSet.v`. No new core node was needed: `E_AggX` carries the direct argument in its
  second slot and the `WITHIN GROUP` ordering as its `ORDER BY`. The translator reads
  `WITHIN GROUP (ORDER BY e [ASC|DESC])`.

  Not modelled:
  - several sort keys or several direct arguments;
  - arrays of fractions;
  - MariaDB's window `MEDIAN` (windows: Phase 3).
- **2.7 Date and time functions**: per family (see 1.5): `extract`, `date_trunc`, `date_add/sub`, `adddate`, `datediff`, `timestampdiff`, `date_format`, `to_char`/`to_date`/`to_timestamp`, `str_to_date`, `strftime`, `julianday`, `now`/`current_*`, `age`, `make_date`, `interval` arithmetic, `last_day`, `add_months`, `months_between`.
  **Status: DONE**. The table is in `docs/functions/datetime.md`, the code in `TemporalFuns.v`, and the tests in `src/testing/Test_DateTime.v`. The functions added by this item:
  - MySQL: `STR_TO_DATE`, `MAKEDATE`/`MAKETIME`, `SEC_TO_TIME`/`TIME_TO_SEC`, `FROM_DAYS`, `FROM_UNIXTIME`, `DAYNAME`/`MONTHNAME`, `PERIOD_*`, `TIMEDIFF`/`ADDTIME`/`SUBTIME`, `TIME_FORMAT`, `UTC_*`, and `EXTRACT` with composite units.
  - PostgreSQL: `age`, `to_date`/`to_timestamp`, `make_time`/`make_timestamp`/`make_interval`, `justify_*`, `date_bin`, `isfinite`, and `clock_timestamp` and its kin.
  - Oracle: `NEXT_DAY`, and `TRUNC`/`ROUND` of dates.

  The translator reads `EXTRACT(unit FROM e)`.

  Not modelled:
  - Zero dates.
  - `justify_interval` sign normalization.
  - `timeofday()`, which is nondeterministic.
- **2.8 JSON and array functions**: see 1.6/1.7: `json_extract`, `json_set`, `json_array`, `json_object`, `json_contains`, `json_length`, `jsonb_*`, `array_*`, `unnest`, `ANY(array)`.
  **Status: DONE** (except the table functions `unnest`, `json_each` and the SQL/JSON path language). The
  table is in `docs/functions/json_arrays.md`, and the tests in `src/testing/Test_JsonFuns.v`.
  - The JSON update functions of each dialect are in `JsonFuns.v`.
  - PostgreSQL arrays are a `Value_J` of kind 2. They print with `array_out`'s rules and compare element by
    element. The array functions, `ANY`/`ALL` over arrays, `@>`, `<@` and `&&` are modelled.
  - The translator reads `ARRAY[...]`, `a[i]`, `a[i:j]` and `op ANY (array)`.
- **2.9 System and information functions**: `version`, `current_user`, `database`, `current_schema`, `connection_id`, `found_rows`, `last_insert_id`, `row_count`: environment-supplied constants.
  **Status: DONE**. The functions read the record `sys_env` of `SystemFuns.v`, whose value `default_env` describes a
  fresh `root` session on database `test`. The table is in `docs/functions/system.md` and the tests in
  `src/testing/Test_System.v`. The translator reads the niladic forms without parentheses (`current_user` …).
  Excluded: nondeterministic or side-effecting functions (`uuid`, `sleep`, `benchmark`) and the catalog functions.
- **2.10 Arity and type checking**: acceptance checks argument counts and (after 1.9) argument types per dialect, with the engine's error; unknown functions are errors, not NULL (today `vs_symb` gives NULL for unknown names).
  **Status: DONE for arity and unknown functions; argument types are part of the static typing of 1.9 / 6.2.**
  - `U_Symbol` carries the number of arguments of a call. `known_symbol` of a dialect checks it against
    the dialect's ranges in `Arity.v`, which are taken from the manuals. Some families differ: MySQL
    `LPAD` takes 3 arguments, MariaDB 2 or 3; SQLite `coalesce` needs 2 arguments; MySQL `GREATEST` needs 2.
  - A call of the wrong arity is rejected by `accepted_by`, and its evaluation is an error.
  - An unknown function is an error at evaluation (`vs_interp_symbol`), not NULL.
  - Tests are in `src/testing/Test_Arity.v`.
- **2.11 Provenance table**: every entry of every table has a `source` field (file/page) kept in a generated markdown (`docs/functions/*.md`); a script checks that no entry lacks one.
  **Status: DONE**. Every entry of the function, predicate and aggregate tables is documented, with its sources, in one of the
  tables of `docs/functions/` (`math`, `strings`, `conditional`, `regex`, `aggregates`, `datetime`,
  `json_arrays`, `system`, and `core` for the operators, casts, Phase 1 functions and internal names).
  - `tools/functions/check_provenance.py` extracts the names from the Coq sources and checks that each one
    is documented.
  - With `--write`, it regenerates `docs/functions/INDEX.md`: every name, the files which define it and the
    document which describes it. The table has 421 names and none is missing.
  - The check runs in CI (`.github/workflows/build.yml`).
  - The source is a row of a document, not a field of the Coq tables: the tables stay plain lists of
    functions.

---------------------------------------------------------------------------------------------------------

## Phase 3. Remaining constructs of the query language (`SqlFull.v`)

- **3.1 Window functions, completion**: frame exclusion `EXCLUDE CURRENT ROW | GROUP | TIES | NO OTHERS`; `RANGE` with decimal, float, date and `INTERVAL` offsets (needs 1.2, 1.5); `IGNORE NULLS`/`RESPECT NULLS` and `FROM FIRST/LAST` for `nth_value`/`lag`/`lead`/`first_value`;
  named windows (`WINDOW w AS (..)`, inheritance `OVER (w ORDER BY ..)`); window functions inside `ORDER BY` and in expressions with `DISTINCT`; the default frame rule when `ORDER BY` is present or absent; `lag`/`lead` with negative or zero offsets and defaults of other types; `ntile` with NULL.
  *Done when* the PostgreSQL `window.sql` regression file and MySQL `window_functions*.test` translate and pass.
  **Status: DONE in the core**. Tests are in `src/testing/Test_Window2.v`. Added:
  - frame exclusion: `Frame_Excl` with `EXCLUDE CURRENT ROW | GROUP | TIES | NO OTHERS`;
  - rational `RANGE` offsets (`Preceding_Q`/`Following_Q`): decimals and doubles, and intervals over
    `DATE` keys (in days) or `TIMESTAMP` keys (in microseconds), as `rat_of_value` maps temporal keys to
    those units;
  - `IGNORE NULLS` and `FROM LAST` (`W_Opts`) for `first_value`, `last_value`, `nth_value`, `lag`, `lead`;
  - the features `F_Frame_Exclusion` (PostgreSQL, SQLite), and `F_Null_Treatment` and `F_From_Last`
    (Oracle mode only), checked by acceptance.

  Other notes:
  - Named windows (`WINDOW w AS (...)`, `OVER (w ORDER BY ...)`) are a derived form: the translator
    expands them.
  - The default frame was already modelled (`default_frame`).
  - Offsets of `lag`/`lead` are natural numbers: a negative offset is an error in the engines.
  - Not modelled: `RANGE` offsets in months, `INTERVAL` offsets over `TIME` with wrap-around.
  - Replaying PostgreSQL's `window.sql` needs the PostgreSQL regression harness of Phase 5.2.
- **3.2 Joins**: `USING` (merged column, order of columns in `SELECT *`, `NATURAL` over several columns with the engine's column ordering), `JOIN ... ON` with outer joins and `WHERE` pushdown independence (semantic equivalence lemmas), comma joins precedence vs `JOIN` (MySQL: `JOIN` binds tighter than comma),
  `STRAIGHT_JOIN`, semi/anti joins (`LEFT SEMI`, not SQL), `CROSS APPLY`/`OUTER APPLY` (Oracle mode: `LATERAL` forms), `(+)` Oracle outer-join operator, full join `ON` with non-equi conditions.
  **Status: DONE**. Tests are in `src/testing/Test_Joins.v`, and OceanBase's `join_using1` (12 queries) passes.

  The translator handles the join syntax:
  - `USING` and `NATURAL`: the join is on the equality of the common columns, and an unqualified
    reference to a merged column is the left column (the right one for `RIGHT JOIN`, their `COALESCE`
    for `FULL JOIN`).
  - `SELECT *` lists the merged columns first. The other columns follow, the right operand's first for
    `RIGHT JOIN`, as MySQL does.
  - A comma binds less than `JOIN`: `a, b JOIN c ON ...` is `a, (b JOIN c ON ...)`.
  - `STRAIGHT_JOIN` is read.

  The core and the derived forms:
  - Pushing a condition down into an inner join's `ON` is proved: `inner_join_where` in `SqlFullFacts.v`.
  - For an outer join, a test shows that `ON` and `WHERE` differ.
  - New derived forms: `straight_join` (an inner join), and `cross_apply`/`outer_apply` (lateral inner and
    left joins). The Oracle `(+)` operator is written as the corresponding outer join, as documented in
    `SqlFullSyntax.v`.
  - Full joins with a non-equality `ON` condition are covered by the general join, and tested.

  Not modelled: semi- and anti-joins, which are not SQL syntax.
- **3.3 Set operations**: precedence (`INTERSECT` before `UNION`/`EXCEPT`; MySQL 8.0.31+ same), parenthesised operands with their own `ORDER BY`/`LIMIT`, column naming and type unification (`UNION` of int and decimal), `MINUS` (Oracle), `EXCEPT ALL`/`INTERSECT ALL` multiplicity laws, `CORRESPONDING` (not in these engines: exclusion note), and NULL-equality in set operations per collation.
  **Status: DONE**. Tests are in `src/testing/Test_SetOps.v`.
  - Precedence (translator): `INTERSECT` binds tighter than `UNION`/`EXCEPT` for PostgreSQL and MySQL. SQLite and Oracle give them the same precedence, from left to right.
  - Parenthesized operands keep their own `ORDER BY`/`LIMIT` (`order_limit` inside `SQ_Set`).
  - Type unification: the new dialect field `unify_column` (`vs_unify`) converts the values of each
    column of a set operation to the column's type. MySQL gives a `DECIMAL` column the largest scale
    (`SELECT 1 UNION SELECT 2.5` gives `1.0`, `2.5`); PostgreSQL and SQLite leave the values.
    `union_all_spec` now states its hypothesis that the dialect leaves the values.
  - The column names of a set operation are those of the first operand (translator).
  - `MINUS` is `EXCEPT` (`Diff`), in the dialects whose server accepts it: OceanBase (both modes) and PolarDB-X
    (`MINUS_DIALECTS` of `tools/spec/sql2coq.py`, since 2026-12-18; MySQL, Percona, MariaDB outside
    `sql_mode=ORACLE` and TiDB reject it with error 1064, and read `MINUS` as an identifier).
  - The multiplicities of `EXCEPT ALL`/`INTERSECT ALL` are tested (`max(m - n, 0)` and `min(m, n)`).
  - NULLs are not distinct from each other in set operations, and equality follows the dialect's collation.
  - `CORRESPONDING` is in none of the engines and is excluded.
- **3.4 Table functions and sources**: `generate_series`, `unnest ... WITH ORDINALITY`, `json_table`/`JSON_TABLE`, `json_each`/`json_tree`, `jsonb_array_elements`, `string_to_table`, `regexp_split_to_table`, `XMLTABLE` (decide scope), `(VALUES ...) AS t(a, b)`, `TABLE t`, `SELECT` without `FROM`, `DUAL`, SQLite virtual tables and `pragma_*` table-valued functions, `INFORMATION_SCHEMA` as ordinary tables with engine-specific contents.
  **Status: DONE**, tested in `src/testing/Test_TableFuns.v`. The scope decisions are below.
  - New core source `Fr_Fun name args ordinality atts`. A new dialect field `table_fun` gives the rows of
    a call, and acceptance rejects an unknown table function (`U_Table_Fun`). In a lateral join, the
    arguments read the rows on the left; a table function after a comma is lateral, as in PostgreSQL.
  - PostgreSQL:
    - `generate_series` over integers, `numeric` and timestamps with an interval step (a zero step is an error);
    - `unnest` of several arrays, with NULL padding;
    - `json(b)_array_elements(_text)`, `json(b)_each(_text)`, `json(b)_object_keys`;
    - `string_to_table`, `regexp_split_to_table`;
    - `WITH ORDINALITY`.
  - MySQL: `JSON_TABLE` with `PATH` columns. The column types, `FOR ORDINALITY` and `ON EMPTY/ERROR` are
    not modelled.
  - SQLite: `json_each`, with its eight visible columns. `id` numbers the rows; SQLite gives a node offset.
  - Sources that already existed: `(VALUES ...) AS t(a, b)` (`values_` + `from_as`) and `SELECT` without
    `FROM`.
  - Translator: reads `FROM DUAL`, table functions in `FROM` (PostgreSQL, SQLite) and MySQL `JSON_TABLE`.
  - `TABLE t` is `SELECT * FROM t` (a derived form).
  - Excluded:
    - `json_tree` and `XMLTABLE` (XML is not modelled);
    - SQLite `pragma_*` and other virtual tables, and `INFORMATION_SCHEMA`: they read the catalog,
      which the model does not have;
    - `generate_series` in SQLite (an extension, not in the core library).
- **3.5 `GROUP BY` / `ORDER BY` forms**: ordinals (`GROUP BY 1`), output aliases (MySQL/SQLite allow in `GROUP BY`/`HAVING`/`ORDER BY`; PostgreSQL only in `ORDER BY` and `GROUP BY`), expressions over aliases; `GROUP BY ... WITH ROLLUP` ordering details (MySQL `GROUPING()`, sort of result); `ORDER BY` with `COLLATE`; the ordering of NULLs per type; `ORDER BY` inside views and subqueries (ignored unless `LIMIT`); stable vs unspecified sort of ties (set-valued result: `results : set of lists`).
  **Status: DONE**. Ordinals and aliases are name resolution, which the translator does before the
  core sees a query. The core works on the resolved expressions.
  - `GROUP BY`/`ORDER BY` ordinals: done.
  - Aliases:
    - in `GROUP BY`, the tables come first and then the aliases (MySQL, SQLite);
    - a bare alias in `ORDER BY` comes first;
    - aliases inside `ORDER BY` expressions (MySQL, SQLite);
    - aliases in `HAVING`: MySQL looks at the aliases first, SQLite only for names that are not columns,
      and PostgreSQL rejects them (an unknown column).
  - `WITH ROLLUP` is `G_Rollup`. Its rows are a bag; the engines do not specify their order without
    `ORDER BY`.
  - `ORDER BY ... COLLATE` is an ordering key with `collate`.
  - NULLs in ordering: `nulls_smallest` per dialect and `NULLS FIRST/LAST` (1.4).
  - An `ORDER BY` inside a subquery is kept as a list, which the enclosing block reads as a bag; it
    matters with `LIMIT`/`FETCH`.
  - The order of ties is not specified. The conformance runner accepts any order of rows with equal
    keys only for the unordered comparison; making results a set of possible lists is item 3.10.
- **3.6 Recursion**: multiple CTEs referencing each other, mutual recursion (`WITH RECURSIVE a ..., b ...`), `SEARCH DEPTH/BREADTH FIRST`, `CYCLE` (PostgreSQL, Oracle), recursive CTE restrictions per engine (no aggregates in the recursive term in MySQL, `UNION` vs `UNION ALL`, `LIMIT` in recursive term, data type of the anchor decides column types and truncation in MySQL), per-engine recursion limits (`cte_max_recursion_depth` = 1000 in MySQL/MariaDB/TiDB errors instead of returning the first 1000 steps, which today's `rec_fuel` does: change to an error after 1.1).
  **Status: DONE** (tests in `src/testing/Test_Recursive.v` and `Test_Recursive2.v`).
  - Recursion limit: a recursion with no fixpoint within `rec_fuel` = 1000 steps is a failed row. MySQL,
    MariaDB and TiDB fail there (`cte_max_recursion_depth`). PostgreSQL and SQLite do not terminate,
    which is a failure of the evaluation too.
  - CTEs that refer to the CTEs before them are nested `SQ_With`.
  - Mutual recursion is in none of the engines (PostgreSQL: "mutual recursion between WITH items is not
    implemented") and is excluded.
  - `SEARCH`/`CYCLE` are written as PostgreSQL's manual defines them (7.8.2.2): a depth column, or a path
    array with `= ANY(path)`. The arrays of 2.8 make the `CYCLE` rewriting run; it is tested on a cyclic
    graph.
  - An aggregate or a `GROUP BY` in the recursive term is rejected by acceptance in every dialect: new
    feature `F_Rec_Aggregate`, computed by `rec_term_groups`.
  - `UNION` and `UNION ALL` are both modelled.
  - Not modelled: the MySQL rule that the anchor's types decide the column types (and truncation
    errors), which needs static typing (1.9 / 6.2); `LIMIT` in the recursive term.
- **3.7 Row values**: `(a, b) < (c, d)`, `(a, b) = (SELECT ..)`, `ROW(..)`, row `IN` with NULLs, `OVERLAPS`, `(a,b) IS NULL`; per-dialect restrictions.
  **Status: DONE**, tested in `src/testing/Test_Rows.v`.
  - Row comparisons `row< row<= row> row>=`: the first pair that is not equal decides, and a NULL before
    the decision makes the result UNKNOWN. They join the existing `row=`/`row<>`.
  - `(a, b) IS [NOT] NULL` (`row is null`, `row is not null`) for every dialect.
  - PostgreSQL `OVERLAPS`: an end may be an interval from its start, and the ends are swapped when
    reversed. The manual's examples are tested.
  - Row `IN` with NULLs is `C_In`, already modelled.
  - `ROW(...)` and the parenthesized row are the same syntax (translator).
  - `(a, b) = (SELECT ...)` with a one-row subquery is written `(a, b) IN (SELECT ...)`. With several
    rows, the engines raise an error; the model gives the `IN` result instead (a documented difference).
- **3.8 Scalar subquery and `EXISTS` details**: more than one row is an error (needs 1.1) except in `LIMIT 1` forms; zero rows gives NULL; `ANY`/`ALL` with empty sets; `IN` with `UNION` subqueries; correlated references in `ORDER BY`/`GROUP BY`/`HAVING`; `LATERAL` references to window-function outputs.
  **Status: DONE**, tested in `src/testing/Test_Subqueries.v`.
  - A scalar subquery with two rows is an error in PostgreSQL and MySQL, and the first row in SQLite
    (`scalar_first_row`). With no row, it is NULL.
  - `ALL` of an empty set is true and `ANY` of it is false; with a NULL, `ALL` and `ANY` are three-valued.
  - `IN` over a `UNION` and `NOT EXISTS` are tested.
  - A correlated subquery in `HAVING` reads the group's column.
  - A `LATERAL` reference to a window output is a lateral join over `SQ_Window`, which needs nothing new.
- **3.9 Output naming and column identity**: the names of output columns for unnamed expressions (`?column?`, `count(*)`), duplicate names in derived tables (error in PostgreSQL/MySQL `Duplicate column name` when referenced, allowed in outputs), positional semantics (I4), `SELECT *` over joins and `USING`, qualified names `t.*`, ambiguous column errors.
  **Status: DONE** (`src/data/proof_of_concept/Naming.v`, `src/testing/Test_Naming.v`).
  - `pg_colname` is PostgreSQL's `FigureColname`: a column gives its name, a function or an aggregate
    its name (`count(*)` gives `count`), a cast the type name, `CASE` gives `case`, and anything else
    `?column?`.
  - MySQL and SQLite name such a column by the text of the expression; the translator keeps the text.
  - Name resolution (the translator) handles the rest:
    - duplicate names are allowed in a result, and a derived table with duplicate names is not
      translated (the engines raise an error when it is referred to by name);
    - `SELECT *` over joins and `USING` (3.2);
    - an ambiguous or unknown column is the engine's error, and the query is not translated;
    - `t.*` is still skipped by the translator.
  - The positional semantics (I4) is unchanged: the outputs are the attributes `c0, c1, ...`.
- **3.10 Non-determinism and environment**: model the choice of rows as a set of allowed results: `LIMIT` without `ORDER BY`, ties, bare columns, `RANDOM`, `NOW`, `UUID()`; a semantic function `eval_query_set : ... -> list tuple -> Prop` (is this multiset a possible result) alongside the executable one; use it in the conformance harness instead of skipping those queries.
  **Status: DONE for ties and `LIMIT` without `ORDER BY`.**
  - In the core (`SqlFull.v`):
    - `order_groups` gives the groups of peers of an ordered query, with its `LIMIT`.
    - `allowed_ordered` is a `Prop`: a result is allowed if it orders the rows of each group in any way
      (`Forall2 Permutation`) and, at the `LIMIT`, keeps any of the boundary peers.
    - `allowed_ordered_refl` proves that the evaluation's own order is allowed.
  - In the runner (`SpecRunner.v`):
    - `ties_ok` is the executable test of `allowed_ordered`;
    - `mk_case_limit` checks that a `LIMIT n` without `ORDER BY` gives any `n` rows of the result
      (`sub_bag`).
    - The two former OceanBase tie failures (`expr_floor:56/57`) now pass, and the queries with a
      `LIMIT` but no `ORDER BY` are translated.
  - The other sources of nondeterminism:
    - `NOW` is the fixed statement time.
    - `RANDOM`/`UUID` are excluded (2.1, 2.9).
    - The value of a bare column (any row of its group) is not modelled: those queries are still not
      translated.
- **3.11 Statements accepted and ignored**: `FOR UPDATE`, `FOR SHARE`, `LOCK IN SHARE MODE`, `SKIP LOCKED`, optimizer hints, `SELECT ... INTO`, `EXPLAIN` (no result semantics): parsed and accepted with no effect, recorded per dialect.
  **Status: DONE** (translator).
  - `FOR UPDATE [OF t] [NOWAIT | SKIP LOCKED | WAIT n]`, `FOR SHARE` and `LOCK IN SHARE MODE` are read
    and have no effect on the rows of the query.
  - Optimizer hints (`/*+ ... */`) are comments.
  - `SELECT ... INTO` (variables, files) and `EXPLAIN` return no rows of the query: they are not
    queries of the model, and the translator skips them.

---------------------------------------------------------------------------------------------------------

## Phase 4. Dialect closeouts

For each dialect, a closeout is: the engine's SQL reference read end to end for the `SELECT` statement and its expression language, every construct and function either modelled or excluded with a reason, a `docs/DIALECTS.md` section, and the validation of Phase 5.

- **4.1 PostgreSQL** (target 17; also 12–16 flags): types (1.2–1.7), full operator and function catalogue (`pg_proc.dat`, `pg_operator.dat`), `search_path`/`pg_catalog`, `INSERT ... RETURNING`-free; `TABLESAMPLE` (random: set-valued), `FETCH`, `GROUPING SETS`, `LATERAL`, `jsonb`, arrays, ranges, `DISTINCT ON`, `WITH ... MATERIALIZED`, `SEARCH/CYCLE`, `ORDER BY ... USING op`, collations, `interval` styles, `ROWS FROM`, `GENERATED`-column-free.
  **Status: DONE** (`docs/closeouts/PostgreSQL.md`, generated by `tools/functions/closeout.sh`; constructs in `docs/DIALECTS.md` "Closeouts"; added `scale`, `min_scale`, `trim_scale`, `to_bin`, `to_oct`, `array_reverse`, `trim_array` and the internal synonyms).
- **4.2 MySQL** (8.0, 8.4, and 5.7 flags): `sql_mode` matrix, `HAVING` on aliases, `GROUP BY ... WITH ROLLUP`, JSON, `MATCH AGAINST`, `REGEXP` (ICU), full function list, `utf8mb4_0900_*` collations, `LIMIT` forms (`LIMIT offset, count`), `TABLE`/`VALUES` statements, `INTERSECT`/`EXCEPT` (8.0.31+), `LATERAL` (8.0.14+), `WITH ROLLUP`, user variables `@a := ..` (order of evaluation: unspecified), `SELECT ... INTO`, hints, `DIV`/`MOD`, bit semantics.
  **Status: DONE** (`docs/closeouts/MySQL.md`; constructs in `docs/DIALECTS.md`; added `conv`, `bin`, `oct`, `crc32`, `inet_aton`, `inet_ntoa`, `is_ipv4`, `quote`, `any_value`, `make_set`, `export_set`, `weekofyear` and synonyms).
- **4.3 MariaDB** (10.6 LTS, 10.11 LTS, 11.4 LTS, 12.x): its own function list and differences (`sql/item_create.cc`: `NATURAL_SORT_KEY`, `JSON_*`, `REGEXP_*` PCRE, `INTERSECT/EXCEPT` since 10.3, `FETCH FIRST ... WITH TIES` since 10.6, `ROWNUM()`, `SEQUENCE`s `NEXTVAL`), Oracle mode (`sql_mode=ORACLE`: `||`, `NVL`, `DECODE`, `ROWNUM`, `MINUS`, sequences, `DUAL`), `uca1400` collations, system-versioned tables (`FOR SYSTEM_TIME`: decide scope), `WITH ROLLUP`, windows `MEDIAN`, `PERCENTILE_*`, `OFFSET ... FETCH`.
  **Status: DONE** (`docs/closeouts/MariaDB.md`; `docs/DIALECTS.md`).
- **4.4 TiDB** (7.5 LTS, 8.5 LTS, master): the `funcs` map of `pkg/expression/builtin.go` function by function, new collation framework (`utf8mb4_bin`, `utf8mb4_general_ci`, `utf8mb4_unicode_ci`, `utf8mb4_0900_ai_ci`, `gbk_*`), `tidb_*` variables that change semantics (`tidb_enable_*`, `tidb_opt_*` do not; `tidb_sql_mode`), `LIMIT` semantics, `SELECT ... AS OF TIMESTAMP` (stale read: decide scope), `TABLESAMPLE`, `LATERAL`, `FULL OUTER JOIN`, `INTERSECT/EXCEPT [ALL]`, recursive CTEs, windows, `ROLLUP` + `GROUPING`, `JSON`, `REGEXP` (RE2), integer overflow rules, differences from MySQL listed in `docs/pingcap` "MySQL Compatibility".
  **Status: DONE** (`docs/closeouts/TiDB.md`; `docs/DIALECTS.md`).
- **4.5 Percona Server** (8.0, 8.4): diff against MySQL from Percona's source (`percona/percona-server`: clone it, diff `sql/` against `mysql/mysql-server` at the base version): extra functions (`HASH`/`DIGEST`-style, `COMPRESS` variants), system variables that affect queries, extended `SHOW`; record "no differences" where true, with the commit evidence.
  **Status: DONE for 8.0.43-34** (2026-12-18): `docs/closeouts/Percona.md` (the diff against `mysql-8.0.43`), `tools/spec/probes/percona-8.0.43/` (server runs), `PERCONA_SEQUENCE_TABLE` modelled in `Percona.v`, `Percona8_0_43` in `Versions.v`.
  **Status: DONE** (`docs/DIALECTS.md`: same SQL layer as MySQL; the diff from source is open (source not available)).
- **4.6 PolarDB** (MySQL edition 5.6/5.7/8.0, 8.0.1/8.0.2): from the Alibaba documentation: per-minor-version compatibility with MySQL (the table in "Engine versions"), PolarDB-specific hints and parallel query (no result effect), `IMCI` columnar engine differences (decide scope), `FOR UPDATE` handling, and a separate decision record for PolarDB-X (distributed MySQL-compatible) and the PostgreSQL/Oracle-compatible editions: add as dialects or exclude with reasons.
  **Status: DONE** (`docs/DIALECTS.md`: decision on PolarDB-X and the other editions recorded).
- **4.7 SQLite** (3.45 and the current version): full function list (`func.c`, `date.c`, `json.c`, `math` extension, `window.c`), `string_agg`/`group_concat` ordered form, `ORDER BY ... NULLS`, `RETURNING`-free, `WITHOUT ROWID`-free, `INDEXED BY` (no result effect), generated columns-free, `ROWID` and `_rowid_` pseudo-columns, `typeof`, `LIMIT` expressions, `VALUES` forms, the `bare column` rule for `min`/`max`, `pragma` effects (`case_sensitive_like`, `reverse_unordered_selects`, `legacy_alter_table`: document which change results).
  **Status: DONE** (`docs/closeouts/SQLite.md`; `docs/DIALECTS.md`).
- **4.8 OceanBase MySQL mode** (4.2 LTS, 4.3, 4.4): function list from `src/sql/engine/expr/ob_expr_*.cpp` and the expression registry (`ob_expr_operator_factory.cpp`), type system `ObObjType`, `ob_*` variables, hints with semantic effect (`/*+ NO_REWRITE */` has none), `LIMIT`, recursive CTEs, `GROUPING SETS` in MySQL mode, JSON, partition-pruning free; refine its remaining 6 conformance failures.
  **Status: DONE** (`docs/closeouts/OceanBaseMySQL.md`, `OceanBaseOracle.md`; `docs/DIALECTS.md`; conformance 768/769).
- **4.9 OceanBase Oracle mode**: the Oracle SQL language reference as OceanBase implements it (`docs`: Oracle mode SQL reference, `sql_parser_oracle_mode.y` is in the closed enterprise source: from documentation only: record that and list every behaviour taken from documentation vs from shared source); `ROWNUM`, `ROWID`, `CONNECT BY`/`START WITH`/`PRIOR`/`LEVEL` (hierarchical queries: model), `DECODE`, `NVL*`, `MINUS`, `(+)`, `DUAL`, `TO_CHAR`/`TO_DATE`/`TO_NUMBER` with format models, `||` with NULL as empty, `''` as NULL, `LISTAGG`, `PIVOT`/`UNPIVOT` (model as derived forms), `MODEL` clause (decide scope), `SAMPLE`, `FETCH FIRST`, `LATERAL`/`CROSS APPLY`, analytic functions with `KEEP (DENSE_RANK FIRST)`.
  **Status: DONE.** `docs/DIALECTS.md` "OceanBase Oracle mode" lists every construct with its source (shared engine
  source or documentation) and the exclusions with their reasons (`(+)`, `ROWID`, `SAMPLE`, `MODEL`, `KEEP`, `NOCYCLE`).
  `CONNECT BY`, `ROWNUM <=`, `PIVOT`, `UNPIVOT` are derived forms in `SqlFullSyntax.v` (`connect_by`, `rownum_le`,
  `pivot`, `unpivot`); `TO_NUMBER` added; tests in `src/testing/Test_OracleForms.v`.
- **4.10 Per-version flags**: a `version` parameter on each dialect record, and `supports d v feature`; tests that a construct introduced in version N is rejected before it.
  **Status: DONE** (`src/data/dialects/Versions.v`, `src/testing/Test_Versions.v`; the values of functions do not depend on the version).
- **4.11 Decide the scope of further engines** (Oracle Database, SQL Server, DuckDB, ClickHouse, CockroachDB, Snowflake, BigQuery): a short decision record in `docs/OPEN_ISSUES.md` for the user; do not start them before it is answered.
  **Status: DONE** (decision record D1 in `docs/OPEN_ISSUES.md`, awaiting the answer).

---------------------------------------------------------------------------------------------------------

## Phase 5. Validation against real engines

- **5.1 Translator coverage**: extend `tools/spec/sql2coq.py` / `slt2coq.py` to the whole fragment: window functions, `WITH [RECURSIVE]`, `GROUPING SETS`/`ROLLUP`/`CUBE`, ordered aggregates, `DISTINCT ON`, `FETCH ... WITH TIES`, `VALUES`, derived columns lists, dates, JSON.
  **Status: DONE** for window functions, `WITH [RECURSIVE]`, grouping sets, ordered aggregates, `VALUES`, derived column lists, views, dates, JSON; skips are counted by reason in each run's statistics.
  Each translated construct must reproduce a recorded result, otherwise the case is skipped and counted by reason (a skip report, with the reasons, checked in per run).
- **5.2 MySQL-family suites**: MariaDB `mysql-test/main/*.test` + `.result` (functions, window functions `win*.test`, CTEs, `intersect*.test`, `except*.test`, `fetch_first.test`), MySQL `mysql-test/t` and `r` (BSD/GPL: do not copy the data: replay, as with OceanBase),
  **Status: DONE** (`tools/spec/suite_run.sh`; MariaDB, TiDB and MySQL suites replayed, the failures grouped and explained in `docs/CONFORMANCE.md`; Percona and PolarDB have no open suite of their own: they are MySQL's).
  TiDB `tests/integrationtest/t` and `r`, Percona (same as MySQL plus its own), PolarDB (no open suite: use the MySQL one and the documented exceptions). Goal: a table in `docs/CONFORMANCE.md` of queries replayed and passed per dialect, with the failure list explained.
- **5.3 PostgreSQL regression suite**: `src/test/regress/sql/*.sql` and `expected/*.out` (`select.sql`, `aggregates.sql`, `window.sql`, `with.sql`, `join.sql`, `subselect.sql`, `union.sql`, `numeric.sql`, `strings.sql`, `text.sql`, `float8.sql`, `date.sql`, `timestamp.sql`, `json.sql`, `jsonb.sql`, `arrays.sql`, `groupingsets.sql`): the expected files print result tables; write the parser for that format.
  **Status: DONE** (harness `tools/spec/pg_run.sh`, `pg2result.py`; run 1: 232/320, the failures classified in `docs/CONFORMANCE.md`; window functions are not translated yet: 5.1).
- **5.4 SQLite tests**: `test/*.test` TCL files are hard to replay; use the sqllogictest corpus fully (`test/select*.test`, `index/*`, `evidence/*`) for SQLite, and the `sqlite3` CLI's own results (not available here: see 5.7).
  **Status: DONE.** sqllogictest for SQLite: `test/evidence` (128 queries), `test/random/expr` (9600) and `random/select`, `random/aggregates`, `random/groupby`, `index/between`, `index/in`, `index/orderby` (7200), 0 failures (`docs/CONFORMANCE.md`); the queries whose result is only an MD5 hash (most of `test/select*.test`) are not comparable. The `sqlite3` engine itself is checked by the live differential of 5.7 (SQLite 3.45).
- **5.5 OceanBase**: finish the 6 failures (1.2.1), add the Oracle-mode cases that the documentation gives with outputs (the documentation's examples with printed results are a source of recorded results: extract them).
  **Status: DONE.** The 6 failures of 1.2.1 are fixed (OceanBase MySQL mode: 774 translated, 773 pass, the remaining case being over the time limit, `docs/CONFORMANCE.md`). The Oracle-mode examples of the documentation are extracted automatically: `tools/spec/oradoc2result.py` reads the `obclient>` statements and the printed tables of the 351 pages of `oceanbase-doc` (en-US) which have some (871 queries with their results), and the translator reads Oracle mode (`--dialect OceanBaseOracle`: `||` is the concatenation). 172 queries are translated, **122 pass**; the 50 others are explained in `docs/CONFORMANCE.md` (the precision of `NUMBER` for irrational results, format models and dates, `JSON_ARRAYAGG`, and pages whose examples are not one script). The run found two defects, fixed: `MEDIAN` interpolated the values in the order of the group instead of their sorted order (all dialects), and `POWER` with a negative integer exponent was NULL (Oracle mode and the MySQL family: `POWER(4, -2)` is `0.0625`).
- **5.6 Bug reports as regression cases**: from the two papers (ValScope OSDI '26, Pinolo ATC '23) and the bug trackers of MySQL, MariaDB, TiDB, OceanBase, Percona, PolarDB: for each logic bug, the query and the correct result as documented by the fix; run against the model; any mismatch is either a model defect or a documented engine bug (kept in `docs/ENGINE_BUGS.md` with the model result).
  **Status: DONE.** `docs/ENGINE_BUGS.md`, `tools/spec/engine_bugs/`: all the MySQL (33) and MariaDB (24) reports of the Pinolo and ValScope lists were read (November 2026), with the TiDB issues: 6 have a correct result stated by a fix, by the developers, or by the report and verified as described by a developer (TiDB #38756, #40015, MariaDB MDEV-30255, MySQL #119321, #119402, #119695); the reasons of the exclusions are listed. The model gives the correct result for the four which are replayed; #119402 and #119695 are recorded but not replayed, their tables having `YEAR`, `TIME`, `SET`, `ENUM`, `BIT` and `BLOB` columns which the translator does not read. Reading them added non-recursive `WITH` (a reference to a common table expression is its query as a derived table), MySQL index hints and `AUTO_INCREMENT` columns given explicit values to the translator; the 37 translated queries of MariaDB's `cte_nonrecursive*` tests pass.
  *The model's results define the expected semantics; where an engine deviates, the deviation is recorded, not copied.*
- **5.7 Live engines**: when an environment with engines is available (Docker or a permitted host), a differential script: generate queries from a grammar of the fragment, run on the engine, compare with the model's `vm_compute`/extracted interpreter; until then, record that no live differential result exists.
  **Status: DONE.** `tools/spec/live_diff.py`: tables and queries generated from a grammar of the fragment (integers with NULLs, strings; arithmetic, comparisons, three-valued logic, `CASE`, `BETWEEN`, `IN`, `LIKE`; `WHERE`, `DISTINCT`, `GROUP BY`, aggregates, `HAVING`, inner and left joins, set operations with and without `ALL`, `IN`/`EXISTS`/scalar subqueries), run on a live engine, translated and checked by the extracted interpreter. PostgreSQL 16.15 (a local server), SQLite 3.45 and MariaDB 10.11 (a local server, `pymysql`): 1000 queries each (seed 7): 915, 906 and 909 translated, **0 differences** (20, 19 and 16 queries rejected by the engine, which are not compared). MySQL itself is not available here as a live engine (the Docker daemon does not run in this environment, and the distribution's `mysqld` is MariaDB's).
- **5.8 Metamorphic checks inside Coq**: prove or test the oracles of the tools: Pinolo's containment relations, ValScope's value-semantics rules, TLP (`p`, `NOT p`, `p IS NULL` partition), NoREC, PQS, as lemmas over the model for each dialect (see 6.4), so that a tool's oracle is justified by the semantics, and counterexamples are found by the model first.
  **Status: DONE.** Over lists of rows and three-valued conditions (`src/data/sql/Oracles.v`): TLP (`tlp_partition`, `tlp_sum`), NoREC (`norec`), and ValScope's value rules over a filtered subset of the rows (`count_filter_le`, `sum_filter_le` for non-negative values, `max_filter_le`, `min_filter_ge`). Over the evaluation, for every dialect (`src/data/sql/SqlFullFacts.v`, the rows of an inner join with no failed row): TLP (`tlp_join`: the joins on `p` and on `NOT p` and the combinations where `p` is unknown partition the cross product), NoREC (`norec_join`), PQS (`pqs_join`: the pivot row is in the result), Pinolo's containment relations (`containment_and`: a stronger condition keeps a filter of the rows; `containment_or`: a weaker one a superset; `containment_distinct`: `DISTINCT` keeps a subset), which with the value rules justify ValScope's checks of aggregates.
- **5.9 CI**: the build workflow checks every conformance sample; add a job that regenerates samples from the checked-in generator and fails on a diff; budget the build time (split into jobs).
  **Status: DONE.** CI has two jobs: `build` (the library, every conformance sample of `src/testing/slt` and the Coq tests, the assumptions, provenance, hygiene and the round trip of the frontend) and `samples`, which regenerates the sqllogictest samples from the recorded commit of sqllogictest (`tools/spec/gen_slt_regression.sh`) and fails on a difference. The first regeneration found that the checked-in samples predated the translator's changes (decimal literals, 33 files): they are regenerated and pass.

---------------------------------------------------------------------------------------------------------

## Phase 6. Metatheory and quality of the formalisation

- **6.1 Relate `SqlFull.v` to `Sql.v`/`SqlAlgebra.v` (I2)**: prove that on the fragment of `Sql.v` (no `ORDER BY`, windows, outer joins, `WITH`) `eval_squery` equals `eval_sql_query` as bags; fix or document `Sql.v` deviations A4 and A6; port the algebra equivalence to the new semantics for the common fragment.
  **Status: DONE.**
  - `src/data/sql/SqlRelate.v`: `to_full` translates the queries of `Sql.v` made of tables and its set operations (the bag operations `UNION ALL`, `INTERSECT ALL`, `EXCEPT ALL` and the maximum of multiplicities) to `SqlFull.v`, and `sql_full_agree` proves that the two semantics give the same bag (for a dialect which does not convert the columns of set operations, whose canonical form identifies only equal tuples, on stored rows without error values, and operands of the same sort, as `Sql.v` requires); the multiplicity lemmas (`tuple_count_filter_occ`, `eval_set_op_all_count`: sum, minimum, truncated difference and maximum) are the bag laws of `SqlFull.v`'s `ALL` operations.
  - The deviations A4 (an aggregate without `GROUP BY` over an empty input) and A6 (attributes of the same name in a `FROM` list) are documented in `docs/SQL_COVERAGE.md` (A4 is correct in `SqlFull.v`; A6 is the design of named tuples).
  - Selections, products and renamings (`src/data/sql/SqlRelateSelect.v`): the blocks `SELECT s FROM q1 [AS r1 (b...)], ..., qn WHERE f` of `Sql.v` without grouping, whose `SELECT` list and `WHERE` formula are built from function terms and predicates, translate (`ft_to`, `f_to`, `s_to`); `select_agree_g`: the two semantics give the same bag when the `FROM` items do (`item_star`, `item_ren`: a renamed item, for tuples whose missing columns have the default value of their type, `Hdot`) (the product of `SqlFull.v`, a left fold of `cross_product`, lists the combinations of the right nested product of `Sql.v` up to the equality of tuples: `prod_F2`, through the associativity of `join_tuple`), and `sql_full_agree2` for every query made of tables, set operations and such selections (`to_full2`), for a dialect whose functions, predicates and literals are those of the instance, which converts nothing before a comparison, has no error value, and whose NULLs have no type (`SqlFull.v` stores a NULL with the type of its column, `Sql.v` keeps the value: a documented deviation); the agreement of terms (`ft_agree`), formulas (`f_agree`) and rows (`row_agree`), and the bags through permutations up to the equality of tuples.
  - Grouping and aggregates (`select_agree_grp`): the blocks with `GROUP BY t1, ..., tk` (`k > 0`) and a `HAVING` formula of predicates over such terms (`hf_to`, `hf_agree`) whose items outside the aggregates are built on the grouping terms and whose aggregated terms read the columns of the `FROM` clause (`gcheck`), for a dialect whose aggregates are those of the instance, for the aggregates which do not depend on the order of their input (`perm_ag`, which `gcheck` requires: 8.29), and whose canonical form of a value is injective; the groups of `Sql.v` (`partition`) are those of `SqlFull.v` (`group_on_list`) in the same order, each reversed (`partition_groups`); `to_full2` and `sql_full_agree2` include them.
  - The algebra (`src/data/sql/SqlRelateAlg.v`): `sql_full_alg`, for the queries of the common fragment, the evaluation of the translation to `SqlFull.v` is the evaluation of the translation to the relational algebra (`sql_query_to_alg`), by `sql_full_agree2` and `sql_query_to_alg_is_sound`.
  - Subqueries in formulas (correlated): `EXISTS`, `IN` and the quantified comparisons (`f_to3`, `f_agree3`; `IN` by position, `in_rows`, for a dialect whose comparison `eq3` is UNKNOWN on NULLs and equality otherwise, `in_ok`), in every block, grouped or not, through related environments of one row per block (`Renv`: the slices of `Sql.v` and of `SqlFull.v`, `lookup_R`, `ft_agree_R`, `select_agree_R`, `select_agree_grpR`); `to_full3` and `sql_full_agree3` for every query made of tables, set operations (of operands of the same sort), selections and grouped blocks with such subqueries, and renamings of columns of the query (`ren_ok`); `sql_full_alg3` for the algebra.
  - The two deviations of `Sql.v` which this needed are fixed: `IN` compared the columns by name (A7: now by position, in the order of the `SELECT` lists, `sql_cols`), and an aggregate in a subquery was given to the outermost block covering it (A8: now the innermost block binding one of its columns, as in SQL and `SqlFull.v`).
- **6.2 Well-formedness and static typing (I5)**: `wf_query : senv_sorts -> squery -> Prop` and `typeof_query`; scoping of columns, aggregate placement (aggregate in `WHERE` is an error), ambiguity, arity of set operations, `GROUP BY` coverage (`ONLY_FULL_GROUP_BY` with functional dependencies from declared keys), type checking per dialect (1.9); theorem: well-formed queries evaluate without a scoping error and the result has the inferred sort.
  **Status: DONE.**
  - `src/data/sql/SqlWellFormed.v`: `wf_query` checks scoping (no free column: `squery_cols`), no aggregate of a block in its `WHERE`, equal sorts of the operands of set operations, and no ambiguous column (a column which a block reads and which two of its tables, through the joins, have: `ambiguous`), through the `FROM` and `WITH` clauses; `accepted_wf` is acceptance plus `wf_query`; tests in `src/testing/Test_WellFormed.v`.
  - `group_covered keys q` is the coverage of `GROUP BY` with the functional dependencies of declared keys (a column of a grouped block is allowed when the key of its table is grouped: MySQL's `ONLY_FULL_GROUP_BY` since 5.7; without keys it is the check of `F_Bare_Column`, `determined_no_keys`), with tests.
  - The relation to the evaluation (`src/data/sql/SqlScoping.v`): `scope_e`, `scope_c`: an expression or a condition without subqueries and aggregates whose columns are columns of the current row (the scoping condition of `wf_query` for such a block) has the same value, and raises the same errors, whatever the enclosing blocks; `wf_set_op`: a well-formed set operation is evaluated as the operation of its operands (operands of different sorts give no row).
  - The type checking of the branches per dialect (`src/data/dialects/Typing.v`): static types (`stype`), the common type of the branches of `UNION`, `CASE`, `COALESCE` by family (PostgreSQL's categories and preferred types, `unknown` literals, the errors "UNION types ... cannot be matched"; the MySQL family's merge of types; SQLite without static types; Oracle mode's `ORA-01790`), with tests checked on live PostgreSQL 16 and MariaDB 10.11 (`Test_Typing.v`).
  - The sort of the result (`src/data/sql/SqlSorts.v`): `eval_sorts`: every row of `eval_squery ce env q` has the attributes of `squery_sort ce q`, and a failed row has `err_attr` and some of them (a failed row of an operand of a product keeps the attributes of its operand), when the stored relations hold rows of their sorts (`inst_ok`), the `WITH` relations of `ce` too (`ce_ok`), and the recursive term of each `WITH RECURSIVE` has the sort of its base (`rok_q`; operands of a set operation of different sorts give no row); `query_sorts` for the queries of the database.
  - The proof is by the induction principle of the syntax (`src/data/sql/SqlInduction.v`), with lemmas on the rows which each helper of the evaluation returns (joins, set operations, sorting, grouping, windows, the iteration of `WITH RECURSIVE`, `FETCH ... WITH TIES`).
  - The static type of every expression (`src/data/dialects/TypeOf.v`): `typeof_e`, `typeof_c`, `typeof_q` give, per family, the type of every expression (constants, columns from the innermost block which has them, functions by `fun_type`: arithmetic by the preferred numeric type, the division of integers an integer in PostgreSQL and a decimal in the MySQL family, comparisons booleans and integers in the MySQL family, string functions text, `ROUND` / `FLOOR` of an integer double precision in PostgreSQL and an integer in MariaDB, `CEIL` of a decimal an integer in MariaDB, casts their target; aggregates by `agg_type`: `count` an integer, `sum` of integers bigint in PostgreSQL and decimal in MariaDB, `avg` a decimal; window functions; scalar subqueries the type of their column; SQLite has no static type) and the types of the columns of every query, derived tables and `WITH` relations included; `None` is a type error of the engine (`CASE` branches which cannot be matched).
  - `typeof_sort`: the columns which `typeof_q` gives are the sort of the query.
  - `src/testing/Test_TypeOf.v`: 29 expressions with the types of live PostgreSQL 16 (`pg_typeof`) and MariaDB 10.11 (`CREATE TABLE ... AS SELECT`).
  - The scoping of whole queries (`src/data/sql/SqlScopeQuery.v`): `scope_query`: the evaluation of a query in `p ++ env1` and in `p ++ env2` (`p` non empty: the blocks between the query and the outer environments) is the same when `env1` and `env2` bind none of the columns which occur in the query (`atts_q`), through subqueries, aggregates (which belong to the innermost block binding one of their columns, `agg_env`), windows, `WITH [RECURSIVE]`, `ORDER BY` and `FETCH`; `scope_block`: a query in a block depends on the blocks further out only through the columns which it names; `cols_atts`: the columns which a query reads from outside (`squery_cols`, the scoping condition of `wf_query`) occur in it.
  - The condition on names is needed: a failed row of an operand of a product has the columns of its operand only (`eval_sorts`), and an expression of the block over the columns of the other operand reads them from the enclosing blocks.
  - The proofs use functional extensionality (`AssumptionsExt.v`).
  `accepted_by` becomes `wf` plus feature acceptance.
- **6.3 Positional semantics (I4)**: tuples as lists with column names as metadata, so duplicate names and `SELECT *` over joins behave as in SQL; migrate `SqlFull.v` and keep a named view for the old lemmas.
  **Status: DONE (as decided in `docs/OPEN_ISSUES.md` I10: the tuples of `SqlFull.v` stay named, and the independence from the names is a theorem for the whole syntax).**
  - `src/data/dialects/Positional.v`: the positional view of results: the items of a SELECT at the positions `c0`, `c1`, ..., a result as its column names (metadata, which may repeat: `SELECT a AS x, b AS x`, two `?column?`) and its rows as lists of values (`eval_positional`); tests in `src/testing/Test_Positional.v`.
  - The conformance harnesses use this view.
  - The positional semantics inside a query (`src/data/sql/SqlPositional.v`): a language of tables, selections, `SELECT *` over products and `UNION ALL` whose rows are lists of values and whose column names are metadata which may repeat (`pnames`), with its positional semantics (`peval`: the product of the `FROM` items concatenates their rows, a column is read by its position, `PE_Col i`), and its named view: the compilation to `SqlFull.v` (`pq_to`) puts the columns of a query at the attributes `pa 0`, `pa 1`, ... and renames the columns of the `i`-th item of a `FROM` clause after those of the items before it, so that the named product keeps every column of every item; `positional_agree` / `positional_rows`: the rows of the compiled query, read by position, are the rows of the positional semantics, in the same order (for a dialect without error values, whose NULLs have no type, which converts nothing before a comparison and nothing in a set operation, and stored rows of the attributes of their table).
  - The tuples of `SqlFull.v` stay named, and its lemmas apply to the named view unchanged; `src/testing/Test_SqlPositional.v`: `SELECT * FROM t, t` (the columns `a, b, a, b`), `SELECT * FROM (SELECT a AS x, b AS x FROM t)` (two columns `x`), the columns of the second item by position, each checked against the named semantics of MySQL.
  - The whole syntax (`src/data/sql/SqlRename.v`): `eval_rename`: for a bijection `rho` of the attributes which preserves their types and their affinities and fixes the attribute of the failed rows (any exchange of two names of the same type; no condition on the order of the attributes), the rows of the renamed query (`r_q`: every column, alias, renaming and window attribute renamed) over the renamed database are the renamed rows of the query, one by one and in the same order (`RL`: `Forall2` of `RT`, the equality of a row with the renamed row), for every query of `SqlFull.v`: subqueries, aggregates and their placement (`agg_env`), grouping sets, joins (lateral and outer), table functions, set operations, `ORDER BY`, `FETCH`, windows, `WITH` and `WITH RECURSIVE`, failed rows included; it assumes that a missing attribute of a tuple has the default value of its type (`Hdot`, proved for the instance of the dialects: `td_dot`), that the rows of each stored table are related one by one in the same order (`Hinst`; the order in which a table is read is the order of its bag, which compares the values in the order of the names: I11 in `docs/OPEN_ISSUES.md`), and nothing on the dialect.
  - `eval_result_rename`: the renamed query fails exactly when the query does.
  - `src/data/dialects/Renaming.v`: `eval_rename_names`, the theorem for every dialect and every bijection of the names which keeps `#error`; `src/testing/Test_Rename.v`: the exchange of `a` and `x` on a query with a correlated subquery, an aggregate, `IN` and `ORDER BY`.
  - So the names which the front end gives to the columns (by position, in each `FROM` item and derived table) do not matter: the named semantics is a positional semantics up to the choice of the names.
  - The static functions commute with the renaming too (`sort_rename`, `cols_q`, `foreign_q`, `has_agg_e`, `eqb_rename`).
  - No axiom (`src/testing/Assumptions.v`).
  - The tuples of `SqlFull.v` themselves are still named: two columns of one name in one row are expressed through the front end's naming, not in the tuple type.
- **6.4 Theorems**: determinism and termination of `eval_squery` (structural plus fuel in recursion: show the fuel bound is irrelevant when a fixpoint exists before `rec_fuel` steps); set-operation laws (`UNION` commutative and associative as bags, `INTERSECT ALL` multiplicity); join laws (inner join commutativity up to column order, left join as inner join union padded rows); `DISTINCT` idempotence;
  **Status: DONE.**
  - Proved: `order_by_nothing`, `inner_join_spec`, `inner_join_where` (pushdown through an inner join), `union_all_spec`, `union_all_comm` (as bags), `union_all_assoc`, `dedup_idem` (`DISTINCT` is idempotent), `rollup_sets_length`, `cube_sets_length` (the grouping sets of `ROLLUP` and `CUBE`), `frame_running` (`ROWS UNBOUNDED PRECEDING .. CURRENT ROW` is the running frame), `frame_whole_partition`, `frame_rows_bounded` (`ROWS k PRECEDING .. m FOLLOWING` is the interval `i - k .. i + m`), `frame_current_row`, `frame_to_end`, `frame_exclude_no_others`, `frame_range_whole`, `frame_groups_whole`, `frame_range_current_peers`, `frame_groups_current_peers` (`RANGE` and `GROUPS` `CURRENT ROW .. CURRENT ROW` are the peers of the row), `frame_range_running` (the default frame with an `ORDER BY` goes to the last peer), `frame_range_offsets` (`RANGE k PRECEDING .. m FOLLOWING` is the rows whose key is in `[a - k, a + m]`), `frame_range_zero_offsets` (with the offsets 0, the rows of the same key), `rec_loop_fuel` (the bound of `WITH RECURSIVE` does not matter once a fixpoint is reached: the iteration is `rec_loop` in `SqlFull.v`), determinism (the semantics is a Coq function), TLP and NoREC (`Oracles.v`), `left_join_no_padding`, three-valued logic laws.
  - `rollup_groupings` (`src/data/sql/SqlGroupFacts.v`): the groups of `GROUP BY ROLLUP (e1, ..., en)` are, for `k` from `n` down to `0`, the groups of `GROUP BY e1, ..., ek`, with `e(k+1), ..., en` hidden (NULL): the decomposition of `ROLLUP` into the `UNION ALL` of the groupings by its prefixes (the grouping sets are computed by `set_groupings`, factored out of `eval_sspec`).
  - At the level of the rows: `rollup_as_grouping_sets` (`src/data/sql/SqlGroupFacts.v`): a block with `GROUP BY ROLLUP (e1, ..., en)` gives the rows of the same block with `GROUP BY GROUPING SETS ((e1, ..., en), ..., (e1), ())` (for grouping expressions which `sexpr_eqb` identifies with themselves: columns, constants and functions of them); the evaluation of a block is cut at its groups (`eval_select`, `grouping_part`, `select_rest`), and the hidden expressions of a group are kept once each (`sdedup`: they are only read by membership; the conformance runs of OceanBase and PostgreSQL give the same results).
  - The refinement between dialects: the interpretations of the functions, predicates and aggregates are fields of the record `dialect` (`interp_fun`, `interp_pred`, `interp_agg`), not of the instance of the values, so that all the dialects evaluate with the same instance (`TD d` does not depend on `d`) and `to_dialect` is the same transport for all of them; `eval_congruence` (`src/data/sql/SqlCongruence.v`): the evaluation of a query depends on the record only through the interpretations of the functions (at the arities of the calls), predicates, aggregates and table functions which the query uses (`squery_uses`), the other fields being equal; `dialect_refinement` (`src/data/dialects/Refinement.v`): two dialects with the same core fields (`same_core`) which agree on what a query uses give it the same rows; `percona_refines_mysql`: Percona and MySQL give the same rows to every query which neither calls `VERSION ()` nor uses the sequence table (`percona_specific`), the only function and table functions in which their records differ (`percona_symb`, `percona_table_fun`), and `percona_known`: they know the same functions; `src/testing/Test_Refinement.v` has the counterexample (`VERSION ()`: `8.0.43-34` and `8.0.36`) and an instance of the theorem.
  - These results use functional extensionality (to rewrite under the binders of the evaluation) and no other axiom (`src/testing/AssumptionsExt.v`, checked by CI with `tools/check_axioms.py`).
  - Writing the congruence found that `squery_uses` missed the expressions of the `ORDER BY` of a window (a function used only there was not checked by acceptance): fixed.
  - Proved for the versions of a dialect (`src/data/dialects/Versions.v`): `version_eval`, a version evaluates every query as its dialect, and `version_accepted`, it accepts only queries which the dialect accepts (the constructs which a dialect supports are now an argument of `accepted_by`, not a field of the record of the evaluation; `accepted_mono`).
  `WHERE` pushdown through inner joins; grouping-set decomposition (`ROLLUP (a,b)` equals the `UNION ALL` of its grouping sets with `NULL`s); window frame laws (`ROWS UNBOUNDED PRECEDING..CURRENT ROW` equals running aggregate); three-valued logic laws of the dialects (`TLP`); `to_dialect` is the identity on semantics when the dialects agree on the value interpretations used (a refinement theorem between dialect instances).
- **6.5 `FreshAttr.v`**: prove `fresh_attr_is_fresh` (injectivity of the decimal printing of naturals and pigeonhole), add it to `_CoqProject`, remove `Admitted`.
  **Status: DONE** (`fresh_attr_is_fresh` proved: injectivity of the decimal printing and the pigeonhole principle; the file is built; the two `Admitted` of `SqlAlgebra.v` that depended on it are proved too).
- **6.6 Executable interpreter**: extraction of `eval_squery` and the dialect tables to OCaml with a driver that reads SQL text (via the frontend 7.1) and CSV tables and prints results; test it against `vm_compute` on the whole conformance corpus; measure performance (the Coq `vm_compute` is quadratic in places: `sort_on`, `group_on`, set operations on lists: replace by balanced structures with proved equivalence if needed).
  **Status: DONE.** `tools/extraction/build.sh DIALECT OUTDIR` extracts the semantics, the dialects, `SpecRunner.diagnose`
  and the compiled conformance cases to OCaml (`ExtrOcamlNativeString`; `fix_weak.py` annotates the partial applications
  OCaml cannot generalise), compiles them with `ocamlopt` and runs them. On the OceanBase corpus (66 files, 769 cases) the
  extracted program reports the same failures as `vm_compute` (none) in 48 s, where the Coq run takes about an hour.
  `tools/sqlfs_run.py --dialect D --table t=t.csv "SELECT ..."` runs a query of a dialect on CSV tables and prints
  the rows as the dialect's client does (the frontend of 7.1, then `vm_compute`, then `result_text`).
  With `--extracted LIBDIR` it runs on the extracted program instead: `tools/extraction/build_lib.sh LIBDIR` extracts
  and compiles once (about 2 minutes) the semantics, the dialects, `run_rows`, `result_text` and the constructors which
  the translator emits (`vocab.txt`); `term2ml.py` translates the translator's term to OCaml (the numerals take the
  type of their position; the rows of the tables go to data files read at run time, so that a long table is not a
  long literal), which is linked with the library and run natively. `check_terms.py` checks the translation on the
  compiled conformance files: on the OceanBase corpus the 773 cases give the same result as `vm_compute` (none
  failing). Performance (MySQL, a table of `n` rows, wall time of the whole driver):
  | query | n = 1000 | 4000 | 16000 | 64000 |
  |---|---|---|---|---|
  | `count(*), sum(b)` | 0.8 s | 1.2 s | 2.5 s | 9.9 s |
  | `GROUP BY a` (100 groups) | 0.7 s | 1.1 s | 2.7 s | 10.7 s |
  | `ORDER BY b LIMIT 3` | 0.7 s | 0.9 s | 2.2 s | 9.2 s (205 s with the insertion sort) |
  | `DISTINCT b` (1000 values) | 0.8 s | 1.0 s | 2.4 s | 9.8 s (116 s with the list of seen tuples) |
  `DISTINCT` and the set operations without `ALL` keep the canonical forms of the tuples already seen in a balanced
  tree (`dedup_tree`, `FiniteSetImpl`), proved equal to the list version (`dedup_tree_rec`, `dedup_on_rec`).
  `ORDER BY` (`sort_on`) is a stable merge sort (`msort`, `n log n` comparisons), proved equal to the stable insertion
  sort of the earlier versions whenever the comparison of the keys is total and transitive on the rows sorted
  (`msort_stable_sort`: the sort of a total preorder is unique). Where it is not (the comparisons of values of mixed
  types in the MySQL family), the order of the rows is the one of the merge, as in the engines (`filesort` merges
  sorted runs); the OceanBase corpus (773 cases, extracted) gives the same results with it. `ORDER BY b DESC LIMIT 3` on
  64000 rows: 9.2 s (205 s with the insertion sort).
  `GROUP BY` (`group_on`) keeps the groups in a balanced tree indexed by the canonical keys (`gfold`, `tfind`,
  `tupdate`), proved equal to the list of groups of the earlier versions (`group_on_spec`,
  `src/data/sql/SqlGroupFacts.v`): 16000 groups of one row take 4.5 s (439 s with the list; the OceanBase corpus gives
  the same results).
  The elements of a bag (`Febag.elements`, read for every table) are sorted by a merge sort (`mergesort` of
  `ListSort.v`: a sorted permutation, `mergesort_sorted`, `mergesort_permut`), the quicksort of the library being
  quadratic on the rows of a table inserted in order (4000 sorted rows: 17 s before, 1.0 s now); the reversals of the
  grouping and of the window functions are linear (`rev'`, the naive `rev` reversed the list of the 64000 groups in
  2.10^9 steps). 64000 groups of one row: 11.7 s (101 s before); 16000: 2.8 s. The OceanBase corpus gives the same
  results. Profiling: `SQLFS_KEEP=DIR tools/sqlfs_run.py --extracted ...` keeps the compiled query, for `valgrind
  --tool=callgrind`.
  Remaining constant factors: the comparison of strings goes through `N` digits per character (`n_of_ascii`), and
  the library computes its constants (`atan` series) when it starts (about 0.5 s).
- **6.7 Coq hygiene**: no `Admitted`, no `Axiom`; `Print Assumptions` for each theorem in CI; module structure so the core (`SqlFull.v`) does not import any dialect; each dialect file imports only `Dialects.v` and `ValueKit.v`.
  **Status: DONE.** CI checks that no built file has `Admitted`, `admit` or `Axiom`, that the core (`src/data/sql/`) imports no dialect, that a dialect imports no other dialect (the members of the MySQL family import `MySQL.v`, of which they are instances: `mysql_vs`), and that the main results are closed under the global context (`src/testing/Assumptions.v`). The shared helpers (`canon_numeric`, `my_truth`, `case_by`, `z_arg`, ...) are in `ValueKit.v`.

---------------------------------------------------------------------------------------------------------

## Phase 7. Frontend, documentation and process

- **7.1 SQL frontend**: a lexer and parser per dialect family (PostgreSQL, MySQL family, SQLite, OceanBase Oracle) to `SqlFull` syntax, written in OCaml or Python (Python acceptable for tooling; OCaml to link with extraction): replaces `sql2coq.py`'s ad-hoc parser, with the dialect's quoting, comments, identifiers, case folding, keywords as reserved words, and operator precedence tables; round-trip tests (parse, print, parse).
  **Status: DONE.**
  - The frontend is `tools/spec/sql2coq.py` (lexer and parser with the quoting, comments, executable comments, keywords and precedence of each family: `ENGINE`); `tools/spec/sqlprint.py` prints its syntax trees back to SQL and checks the round trip parse = parse . print . parse: OceanBase `mysql_test` 28818/28818 of the parsed SELECTs, PostgreSQL regression tests 12156/12156, MySQL `mysql-test` 54373/54374 (the one left: a set operation nested on the left inside a scalar subquery, printed with a leading parenthesis); CI runs it on `tools/spec/roundtrip_samples.sql`.
  - The round trip found three parser gaps, fixed: parenthesised joins, derived tables and `IN` subqueries whose query starts with a parenthesised operand.
  - The printer covers every node of the parser: window functions, casts, `ANY`/`ALL` (of subqueries and arrays), `USING`/`NATURAL` joins, grouping sets, table functions (`generate_series ... WITH ORDINALITY`, `unnest`, `JSON_TABLE`), derived column lists, `VALUES`, the `ORDER BY`/`LIMIT` of a set operation, the special forms (`EXTRACT`, `TRIM`, `POSITION`, `SUBSTRING ... FROM`, MySQL's `INTERVAL (...)`), `FILTER`, `WITHIN GROUP`, `ILIKE`, `SIMILAR TO`, `REGEXP`, `BETWEEN SYMMETRIC`.
  - The frontend is linked with extraction through its terms: `tools/extraction/term2ml.py` translates the syntax trees it produces (as Coq terms) to OCaml over the extracted library of `tools/extraction/build_lib.sh`, and `tools/sqlfs_run.py --extracted` runs SQL text natively (6.6); the parser itself stays in Python, as the item allows for tooling.
  - Non-recursive `WITH` is read since 5.6 (a reference to a common table expression is its query as a derived table).
- **7.2 Result printer**: dialect-specific text output of values (so the conformance harness compares engine output text, not values converted by hand).
  **Status: DONE** (`src/data/dialects/ResultText.v`: `result_text d v`, the text of a value as the client of the dialect prints it: the NULL of `psql`, `sqlite3`, SQL*Plus and `mysql`, the booleans of `psql`; the other values by the engines' output functions in `text_of`; tests in `src/testing/Test_ResultText.v`).
- **7.3 Documentation**: `docs/DIALECTS.md` per-dialect sections generated from the model's tables; `docs/functions/*.md` (2.11); a "how to add a dialect" guide; a "how to read a semantic rule" guide with one worked example from query text to value.
  **Status: DONE.** `docs/guides/ADD_A_DIALECT.md`, `docs/guides/READING_A_RULE.md` (a worked example from `SELECT 1 / 0` to its value in two dialects), `docs/functions/*.md`, `docs/closeouts/*.md` (generated from the engines and the model), and `docs/DIALECT_TABLES.md`: every construct and every function name per dialect, computed by Coq from the dialect records (`tools/docs/gen_dialect_tables.py`).
- **7.4 Provenance**: each modelled behaviour carries a citation (file and line of the engine source at a recorded commit, or manual section); a script lists behaviours without citations; the checklist item "provenance" is complete when the list is empty.
  **Status: DONE.** `tools/functions/check_provenance.py` (run by CI): every name of the tables of functions, predicates and aggregates of the dialects (466) is described in `docs/functions/*.md`, whose rows cite the engines' source files or manual sections; the list of the undocumented names is empty. The rules of the semantics carry their citations in comments (file and function of the engine source, e.g. `Item_sum_sum::add`).
- **7.5 Pull-request discipline**: one pull request per item; each PR description lists what was verified and how; unresolved questions recorded as marked-unresolved entries in `docs/OPEN_ISSUES.md`; comment on PR #1 after each merge.
  **Status: DONE.** One pull request per item or group of items (#2 to the latest), each listing what was verified and how; the questions for the maintainers are marked-unresolved entries of `docs/OPEN_ISSUES.md` (D1); a comment on PR #1 after each merge.
- **7.6 Release of results**: a summary table (dialects by features) and a conformance dashboard page generated from the build, so progress is visible without reading the code.
  **Status: DONE.** `docs/CONFORMANCE_SUMMARY.md` (the conformance runs by dialect, `tools/spec/summary.py`) and `docs/DIALECT_TABLES.md` (every construct and function by dialect, computed by Coq from the dialect records, `tools/docs/gen_dialect_tables.py`).

---------------------------------------------------------------------------------------------------------

## Order of execution

1. Phase 1.1 (errors), 1.10 (session parameters), 1.2.1 (decimal scale), 1.3 (collations), 1.2.3/1.2.2 (integers, floats), 1.4, 1.8, 1.5, 1.6, 1.7, 1.9.
2. In parallel with 1: 5.1 (translator coverage) and 5.2 (MySQL-family suites): they need no value changes and find defects early; 3.1–3.5.
3. Phase 2 family by family (2.1, 2.2, 2.3, 2.5, 2.6, then 2.7, 2.4, 2.8, 2.9), each followed by its Phase 5 validation.
4. Phase 3 remainder (3.6–3.11), then Phase 4 closeouts dialect by dialect (4.1 PostgreSQL, 4.2 MySQL, 4.7 SQLite, 4.3 MariaDB, 4.4 TiDB, 4.8 OceanBase MySQL, 4.5 Percona, 4.6 PolarDB, 4.9 OceanBase Oracle, 4.10, 4.11).
5. Phase 6 (6.1–6.7) once the value model is stable; Phase 7 throughout.

Stop condition: every item of `docs/CHECKLIST.md` is `[x]` or is marked out of scope with a reason accepted by the user, and each dialect's conformance table in `docs/CONFORMANCE.md` has no unexplained failure.

## Phase 8 — Audit backlog

Items found by the audits of the iterations (`docs/ITERATIONS.md`). Each item says which iteration found it.

- **8.1 Tracked build products** (iteration 2): two `__pycache__/*.pyc` files were tracked although `.gitignore`
  excludes them. **Status: DONE** (removed from the index).
- **8.2 Legacy files outside the build** (iteration 2): `Pokus2_Radim.v` (with an `Admitted`), `Test_NaturalJoin.v`
  and `Test_SqlExt.v` were in `src/testing` without being in `_CoqProject`. **Status: DONE** (moved to
  `src/testing/legacy/` with a README; they still compile).
- **8.3 Stale statuses in `docs/OPEN_ISSUES.md`** (iteration 2): I1, I2, I4, I5, I6, I7 and I8 described work as open
  which TODO 1.x, 2.x, 6.1, 6.2, 6.3 and 6.5 have done. **Status: DONE** (each entry has its current status and keeps
  its former text).
- **8.4 README** (iteration 2): it describes the state before the dialects, the conformance harness, the tools and
  the theorems of Phase 6. Rewrite it with a map of the repository, the main results and the checks to run.
  **Status: DONE** (iteration 3).
- **8.5 `eval_rename` is not instantiated** (iteration 2): no concrete renaming shows that its hypotheses can be
  met (an order-preserving bijection which is not the identity, `Hdot` for the tuples of the instance), and it is
  stated for the list of rows only: add an instance checked by computation, and the corollaries for
  `eval_query_result` (the same failure) and for the bags.
  **Status: DONE** (iteration 4). The audit found that the hypothesis "the renaming preserves the order of the
  attributes" made the theorem useless for the instance (the order is on the type and the name, so no exchange of
  two names preserves it): the hypothesis is removed (`existsb_elements`, `elements_length`, `find_col` replace the
  equality of the lists of elements). `eval_result_rename`, `Renaming.v` (`td_dot`, `eval_rename_names`,
  `swap_name`), `Test_Rename.v`. Found on the way: I11 (the order of the stored rows depends on the names).
- **8.6 `docs/TODO.md` statuses are single paragraphs** (iteration 2): the status of 6.1, 6.2, 6.4 is one paragraph
  of several thousand characters each. Restructure them as lists, without changing their content.
  **Status: DONE** (iteration 6): the statuses of 6.1, 6.2, 6.3, 6.4 and 7.1 are lists, one sentence per entry.
- **8.7 Further engines** (D1, decided in iteration 2): a DuckDB dialect, then CockroachDB.
- **8.8 Old `TODO` comments** (iteration 2): `SqlExt.v` ignores the join type of a `Join_Item` (line 214);
  `SqlAlgebraExt.v` duplicates `sql_formula_to_alg` (line 133). Fix or document each.
  **Status: DONE** (iteration 5): `SqlExt.v` has two join types, cross and inner, which are the same evaluation (a
  cross join is an inner join on `TRUE`), so nothing is ignored; both comments now say what the code does.
- **8.9 Failing conformance cases** (iteration 3): `docs/CONFORMANCE_SUMMARY.md` lists 215 failing cases for the
  PostgreSQL regression tests, 125 for TiDB, 118 for MySQL, 6 for MariaDB. Classify them again (model gap,
  translator gap, engine-specific output) and fix the model gaps, most frequent first.
  **Status: IN PROGRESS.**
  - PostgreSQL (iteration 6): 238 failing cases of 514 became 133 (`docs/CONFORMANCE.md`, run 8). Remaining classes:
    `NaN` / `Infinity` of `numeric`, infinite dates, `to_char` with numeric formats (TODO 8.11, 8.12); after iteration 7
    (BC dates, `EXTRACT (JULIAN ...)`) 120 fail.
  - MariaDB (iteration 8): 396 translated, 7 fail. TiDB (iteration 9): 2095 translated, 128 fail. MySQL (iteration
    9): 1211 translated, 95 fail. Their classes are items 8.17 to 8.21.
- **8.10 Storage order and names** (iteration 4, I11): the order in which a stored table is read depends on the
  names of its columns. Decide between the options of I11 and do it.
  **Status: DONE** (iteration 5), by decision: option (a) of I11. The order of an unordered table is
  implementation-defined in SQL, the harness compares such results as bags or with the allowed results of TODO
  3.10, and `eval_rename` states its hypothesis on the order explicitly.
- **8.11 `NaN` and `Infinity` of `numeric`, infinite dates and timestamps** (iteration 6): PostgreSQL has them, the
  model does not (`Value_D` is finite, a date is a number of days): 75 failing cases of the regression tests.
  **Status: DONE** (iterations 9 and 12). `NaN` and the infinities of `numeric` are the special values of the doubles
  (the type of such a value is not distinguished from `double precision`; its text and its arithmetic are those of
  PostgreSQL); the aggregates over them. The infinite dates and timestamps are numbers of days and of microseconds
  beyond every date (`date_infinity`, `ts_infinity`): their texts, the casts between them, `EXTRACT` (infinite for
  the fields which grow with the date, NULL for the others), `isfinite`, `date_trunc`; the special inputs `today`,
  `tomorrow`, `yesterday`, `epoch`, `now`. PostgreSQL: 53 failing cases of 514.
- **8.12 `to_char` of numbers** (iteration 6): the numeric format models (`9`, `0`, `FM`, `EEEE`, `RN`, `V`, ...): 28
  failing cases.
  **Status: DONE** (iteration 20). `src/data/dialects/PgNumFormat.v` follows `formatting.c`: the parser of the format
  (`NUM_keywords`, the quoted texts), the description of the format with its syntax errors (`NUMDesc_prepare`), the
  text of the number by type (`int4_to_char`, `numeric_to_char`, `float8_to_char`: rounding, `V`, `EEEE`, Roman
  numerals, `#` on overflow) and the processor (`NUM_processor_to_char`, `NUM_numpart_to_char`: signs, `FM`, `PR`,
  `S`, `MI`, `PL`, `SG`, `TH`, the group separator). The locale is C. Tests: `src/testing/Test_NumFormat.v` (the
  examples of the manual which do not depend on the locale, queries of `numeric.sql`).
- **8.13 BC dates** (iteration 6): the date parser reads years of the common era only: 12 failing cases.
  **Status: DONE** (iteration 7). `parse_date` reads the eras `AD` and `BC`, `date_text` prints `BC`, `EXTRACT` gives
  the negative years, decades, centuries and millennia of `extract_date`, and `JULIAN`. Found on the way, and
  fixed: `days_from_civil` and `civil_from_days` corrected the division for negative years as the C code does,
  but the division of Coq already rounds down, so every day before 0000-03-01 was off by one (the day of the week
  of such a date, the days between a BC and an AD date). `src/testing/Test_Date.v`: the Julian day 0, the day
  before the year 0, a round trip over 2000 days.
- **8.14 `INSERT IGNORE` of a NULL into a `NOT NULL` string column** (iteration 6): the OceanBase suite expects the
  implicit default `''`; the replay gives NULL (`insert_ignore:117`).
  **Status: DONE** (iteration 8). The translator records the `NOT NULL` columns: a column which an `INSERT IGNORE`
  does not give takes the implicit default of its type (`''`, 0); without `IGNORE` the statement is an error of
  the strict mode and the table is not read. Found on the way, and fixed: the `AUTO_INCREMENT` columns were
  recorded by table name and never forgotten, so that a later table of the same name, in another script, was
  skipped: 19 more cases are translated (775), all pass.
- **8.15 Speed of the text of a long decimal** (iteration 6): `1.234 ^ 5678` (519 digits) takes 70 seconds to
  check, most of it in the conversion to text.
  **Status: PARTIAL** (after PR 74). The power of a large integer exponent is computed by a fixed point of the size
  of the result (`pow_round_fp`): `1.234 ^ 5678` takes 1 s (81 s before), with the same digits; `exp` of a
  `numeric` by `exp_digits` (shifts instead of divisions by powers of 2). Open: the numbers of 131072 digits
  (`10::numeric ^ 131071`, `to_char` of `1.2345e131071`).

- **8.16 The calendar conversions are not proved** (iteration 8; the bug of 8.13 was in them): prove that
  `civil_from_days` and `days_from_civil` are inverse of each other.
  **Status: DONE** (iteration 8). `src/data/proof_of_concept/TemporalFacts.v`: `civil_round_trip` (every day),
  `days_round_trip` (every valid date), `civil_valid`; by the periodicity of both functions (400 years are 146097
  days) and a check of one period by computation.
- **8.17 An error line of TiDB read as an empty result** (iteration 9): `Error 1582 ...` under a query of one column
  is taken for the header of an empty result. Fix the reader, and check the queries which the engine rejects: the
  model must fail on them too.
  **Status: DONE** (iteration 10). The error lines are recognised first. A query of the suites of the MySQL
  family which the engine rejects is a case of its own (`mk_case_error`, `error_ok` in `SpecRunner.v`): it passes
  when the dialect does not accept the query (`accepted_by`) or its evaluation fails (`QR_Error`). TiDB: 53 such
  cases.
- **8.18 JSON functions on arguments which are not JSON** (iteration 9): `JSON_MERGE (1, 2)` is an error in MySQL
  and TiDB ("Invalid data type for JSON data"), a value in the model: 31 cases of TiDB.
  **Status: DONE** (iteration 10). `my_json_doc` reads a JSON value or a string only; an invalid text is an error in
  `JSON_PRETTY`, `JSON_CONTAINS_PATH`, `JSON_SEARCH`, `JSON_OVERLAPS`; `JSON_QUOTE` takes a string; the mode of
  `JSON_SEARCH` is checked also when nothing is found; a path with a wildcard cannot be changed. TiDB `json`: 5
  failing cases (23 before). Open: the wildcards `*`, `**` of the paths are read as names (TODO 8.22).
- **8.19 A name used as a number** (iteration 9): `DAYNAME (d) + 0` is the number of the day in the MySQL family
  (`Item_func_dayname::val_int`): 9 cases.
  **Status: DONE** (iteration 11), in the translator: an operand `DAYNAME (d)` of an arithmetic operator, or of a
  comparison with a number, is `WEEKDAY (d)` (`numctx`). TiDB `time`: the 27 cases pass.
- **8.20 Date literals of the MySQL family with other delimiters** (iteration 9): `TIMESTAMP '2017@01@01 00~00~00'`.
  **Status: DONE** (iteration 10). `lit_datetime`, `lit_time` (`ValueKit.v`): the typed literals, stricter than the
  casts (an invalid literal is an error) and with the formats of the manual. TiDB `misc`: no failing case (15
  before).
- **8.21 Overflow of `BIGINT` in the MySQL family** (iteration 9): `ABS (-9223372036854775808)`, `ROUND
  (9223372036854775807, -1)` are errors; the integers of the model are unbounded there.
  **Status: DONE** (iteration 15). The sums, differences and products of integers were already checked
  (`my_arith2`); `ABS` and `ROUND` of an integer are now (`my_int_range`).
- **8.22 Wildcards of JSON paths in the MySQL family** (iteration 10): `$.*`, `$[*]`, `$**.a` are read as member
  names by `parse_path`; `JSON_EXTRACT` and `JSON_CONTAINS_PATH` with them are wrong.
  **Status: DONE** (iteration 19). `parse_wpath` and `seek` (`Json.v`): `.*`, `[*]`, `[m to n]`, `last`, `last-n`, `**`,
  and the wrapping of a value which is not an array by `[0]` and `[last]`; `JSON_EXTRACT` takes several paths and
  gives the array of the values found; the functions which name one place (`JSON_SET`, `JSON_LENGTH`, ...) reject
  a wildcard or a range; `JSON_SET` on `[last]` of a value which is not an array replaces it; a NULL path of
  `JSON_CONTAINS_PATH` and `JSON_SEARCH` gives NULL. Tests: `src/testing/Test_Json.v` (the examples of the MySQL
  manual); TiDB `expression/json`: 5 failing cases before, 0 after. Not modelled: the
  removal of the duplicates which `**` can give with the wrapping; the path arguments of `JSON_SEARCH`.
- **8.23 `INTERVAL` with a fraction in the MySQL family** (iteration 10): `d + INTERVAL 1.2 SECOND`, `INTERVAL '1.9'
  MINUTE` (the fraction is dropped or rounded by the unit), `INTERVAL true MICROSECOND`: 11 cases of TiDB `time`.
  **Status: DONE** (iteration 11). The `interval` of the MySQL family follows `get_interval_value`; a sum with a
  fraction of a second has 6 fractional digits. TiDB `time`: 1 failing case (38 before), a datetime written as a
  number with a fraction.
- **8.24 The translator of the harness has no test** (iteration 13): four problems were found in it by reading
  failing cases (8.9, 8.14, 8.17, 8.19).
  **Status: DONE** (iteration 13). `tools/spec/test_sql2coq.py`: 9 regression tests on small result files, run by
  the continuous integration.
- **8.25 Static errors which the cases expecting an error show** (iteration 14): the queries which the engines reject
  and the model accepts.
  **Status: PARTIAL** (iterations 14, 17, 18 and 23). Done: an aggregate in a grouping expression (`F_Group_Aggregate`, no dialect
  has it); a `SELECT DISTINCT` ordered by an expression which is not selected (`F_Order_Not_Selected`:
  rejected by PostgreSQL, Oracle mode and `ONLY_FULL_GROUP_BY`; accepted by SQLite, MariaDB, OceanBase's MySQL
  mode); tests in `src/testing/Test_Arity.v`; `docs/DIALECT_TABLES.md` regenerated. Iteration 17: a window frame
  whose start is after its end by its form (`F_Frame_Bounds`) and `NTILE (0)` (`F_Ntile_Zero`), which no dialect
  has; `LAG` / `LEAD` over a window without `ORDER BY` (`F_Shift_No_Order`, rejected by MariaDB; `F_No_Order_List`
  since iteration 23); a window function
  in the argument of an aggregate cannot be written in `SqlFull.v`: the translator does not translate it. The
  cases of MariaDB which expect these errors pass. Iteration 18: the invalid regular expressions (`a**`,
  `a{37,17}`, in ICU a reference to a group which does not exist and a lookbehind without a bounded length);
  with them the scoped options `(?-i:…)`, `(?i)` inside an expression, atomic groups, comments, `\10` and the
  groups of a lookahead: MySQL `regular_expressions_func` goes from 39 failing cases to 4 (`(?x)`, a set
  operation of ICU). Iteration 23: MariaDB requires an `ORDER BY` for `RANK`, `DENSE_RANK`, `PERCENT_RANK`,
  `CUME_DIST` too (`F_No_Order_List`, after `is_order_list_mandatory`); a `RANGE` frame with an offset needs
  exactly one sort key (`F_Range_Offset_Keys`, every engine), and in MariaDB any `RANGE` frame bounded at one end
  (`F_Range_Keys`); tests in `Test_Arity.v`. The translator no longer translates the queries of a mysqltest
  connection other than the default one: the "error" which MariaDB `cte_nonrecursive_not_embedded` expects is a
  privilege of its user. Open: a window ordered by an alias of the same block, a duplicate name of `WITH` up to
  the case (no case of the suites shows them; kept for a later audit).
- **8.26 Result files of the same name** (iteration 14): 39 result files of TiDB have the name of another one in
  another directory; their cases were written to the same file, so that only the last one was checked.
  **Status: DONE** (iteration 14). Such files are named after their directory too (`executor_integration`); 12 more
  files of cases are checked. A test in `tools/spec/test_sql2coq.py`.
- **8.27 `TRIM ([LEADING | BOTH | TRAILING] FROM s)` without the characters to remove** (iteration 14): an error
  in the model (TiDB `executor/issues`).
  **Status: DONE** (iteration 15): the spaces are removed (`f_trim_str`).
- **8.28 Replay of the scripts** (iteration 14): the failing cases of TiDB which come from statements the
  translator does not follow (`EXPLAIN ANALYZE` of an `INSERT`, cascading foreign keys, temporary tables shadowing a
  table, `LAST_INSERT_ID ()`, batch DML): the tables they change must be marked unreliable.
  **Status: DONE** (after PR 74). `EXPLAIN ANALYZE` of a change, TiDB's `BATCH ... DML`, a temporary table, and an
  `INSERT IGNORE` into a table with a foreign key (which drops the rows without a parent) make the tables which
  they mention unreliable; the cascades of `UPDATE` and `DELETE` were followed already (`parents`); a query of
  `LAST_INSERT_ID ()` is not translated (session state). Tests in `tools/spec/test_sql2coq.py`.
- **8.29 The hypotheses of the relation between `Sql.v` and `SqlFull.v` could not be met** (iteration 16): two
  hypotheses of `sql_full_agree`, `sql_full_agree2`, `sql_full_agree3`, `sql_full_alg`, `sql_full_alg3` and
  `positional_agree` were false for the instance of the project, so that these theorems said nothing about it.
  `Hu` asked `unify_rows O atts rows = rows` as an equality of lists, but `unify_rows` builds the tuples again:
  they are equal as tuples, not as terms. `Hperm` asked every aggregate to be independent of the order of its
  input, which `string_agg` and `group_concat` are not.
  **Status: DONE** (iteration 16). `Hu` is replaced by `Hun : forall l, unify_column O l = l` (the dialect does not
  convert the columns of a set operation), from which `unify_rows_eq`, `unify_rows_bag`, `unify_rows_clean`
  (`SqlRelate.v`) give the rows up to the equality of tuples; the proofs go through bags and through the
  invariance of the statements under this equality (`Inv_teq` in `SqlPositional.v`). `Hperm` is asked for the
  aggregates accepted by a predicate `perm_ag`, which `gcheck` requires of the aggregates of a grouped block. The
  witness: `src/testing/Test_Relate.v` gives a dialect of the instance (`paper`), a database and two queries (a
  selection with `UNION ALL`, a correlated `EXISTS`) for which every hypothesis holds: `relate_witness`.
- **8.30 The NULLs of the relation theorems** (iteration 16): `Hnull` (`is_null O v = true -> null_of T a = v` for
  every attribute `a`) holds on the instance only for a dialect which takes no value for a NULL (`is_null` is
  false: `paper`), because the NULLs of the instance have a type. The theorems therefore relate the two semantics
  where `SqlFull.v` does not normalise the NULLs. To relate them for the dialects of the engines, the statement has
  to be up to the type of the NULLs.

- **8.31 The type of `PERCENT_RANK` and `CUME_DIST`** (iteration 20): the window functions give an exact rational
  (`value_of_rat` is `Value_Q` for every dialect), where the engines give a double (PostgreSQL, the MySQL family,
  SQLite), of 10 decimals in MariaDB (`Item_sum_percent_rank`), or a `NUMBER` (Oracle). Seen on MariaDB
  `win_percent_cume` (`0.2222222222` expected, 40 digits given).
  **Status: DONE** (iteration 22). A field `vs_of_rat` of the dialects (`Dialects.v`) gives the value of a rational:
  a double in PostgreSQL, SQLite and the MySQL family, of 10 decimals in MariaDB, the exact number in Oracle
  mode; `same_core` (`Refinement.v`) and `at_version` (`Versions.v`) carry it. Tests: `src/testing/Test_Range.v`.
- **8.32 The texts of the numbers of PostgreSQL** (iteration 20, found with the cases of `to_char`): an integer
  is read with `0x`, `0o`, `0b` and underscores (`pg_strtoint32_safe`); a `numeric` with an exponent (`'4.2e9'`);
  a string literal in a column of `VALUES` takes the type of the other entries (the translator kept it a string).
  Also open: `'nan'::numeric % 0` is NaN (NULL given); `power ('-inf'::numeric, -3)` is `0` (`-0` given).
  **Status: PARTIAL** (iteration 21). Done: the bases and the underscores of the integers (`pg_int_of_string`,
  `Values.v`), the exponent of a `numeric` and its scale (`numeric_of_string`), the literals of `VALUES` (translator,
  `values_types`), `%` on NaN and the infinities (`special_mod`). Tests: `Test_Integer.v`, `Test_Decimal.v`,
  `tools/spec/test_sql2coq.py`. Iteration 24: a double with an exponent (`'100e9'::float8`, `float8in`), `log (b, x)`
  of `numeric` with NaN or an infinity (`pg_log_special`, after `numeric_log`); tests in `Test_Decimal.v`. Open, a
  limit of the representation: the NaN and the infinities of `numeric` are the special values of the doubles
  (iteration 9), so `power ('-inf'::numeric, -3)` follows the doubles and gives `-0`, which `numeric` does not
  have.
- **8.34 One slow case loses the results of its file** (iteration 21): a file of cases is one `vm_compute`; with
  the exponents of 8.32, `numeric:754` (`to_char` of `1.2345e131071`) made `numeric.sql` go over the limit of the
  runner, and its 155 cases were reported as not run.
  **Status: DONE** (iteration 21). `tools/spec/compile_spec.sh` compiles a file over its limit again case by case
  (`split_cases.py`); `summary.py` counts as not run only the cases over the limit of a case (`TIMEOUT_CASE`). The
  slow cases themselves (`numeric:754`, the power `1.234 ^ 5678`, sums over 100,000 rows) are TODO 8.15: the
  numbers of the model are binary terms, and the normalisation of a fraction of 10^131071 is quadratic.
- **8.33 The padding of the psql tables** (iteration 20): the converter of the PostgreSQL results removed the
  spaces at the start of every cell; in a column aligned on the left they are data (`to_char (485, '999')` is
  `' 485'`).
  **Status: DONE** (iteration 20): `aligned_cells` in `tools/spec/pg2result.py` tells the alignment of a column from
  its padding; a test in `tools/spec/test_sql2coq.py`.
- **8.35 Audit of iterations 18 to 24** (iteration 25): the definitions added are all used; `JSON_TABLE` still read its
  row path with the old reader of paths, which took only a final `[*]` (`$.a[*].b`, `$.*` were invalid).
  **Status: DONE** (iteration 25). `my_json_table` takes the rows from `my_seek` (iteration 19): the values which the
  path designates, in the order of the document; a test in `Test_TableFuns.v`. `pyflakes` on the tools: one unused
  variable removed. `docs/DIALECT_TABLES.md` regenerated for the features of iteration 23; the conformance summary
  updated with the runs of PostgreSQL, MariaDB and MySQL of iterations 18 to 25.
- **8.36 The padding of the psql tables, again** (iteration 25, found by the PostgreSQL run of the commit `5115400`:
  106 failing cases instead of 53): iteration 21 kept the leading spaces of a column which no padding shows to be
  aligned on the left, and let the comparison of a number ignore them; but the runner gives a double of
  PostgreSQL as the text of its client (`client_value`), which the comparison took for a string, so that
  `    NaN` no longer matched `NaN` (53 cases of `float8`, `numeric`, `aggregates`).
  **Status: DONE** (iteration 25). The text of a double of PostgreSQL is tagged as a number (`Value_C` with the
  pseudo-collation `float8out`, `SpecRunner.v`); a test in `Test_Float.v`.

- **8.37 The failures left after iteration 25** (audit after PR 74): the 15 failing cases of PostgreSQL run 14 and
  the 5 of MariaDB run 7, by cause.
  - Model, small: `rank ('3') WITHIN GROUP (ORDER BY x)` with an integer `x` (the literal is not converted to the
    type of the key; `aggregates:429`); `power (float8 '-inf', float8 '-2') = '0'` is NULL (the comparison of a
    double with an untyped literal; `float8:134`); `SUM` over a frame which holds a `NaN` of `numeric` gives NULL
    instead of NaN (`window:397`); the text of `json_object_agg` (`{ "k" : "v" }`, `json:425`); `MEDIAN (x) OVER ()`
    of MariaDB gives NULL (`win_percentile:59, 60`).
  - Model, larger: `GROUPING` in a scalar subquery of a grouped block (`groupingsets:206`); MariaDB computes the
    aggregates of a moving frame incrementally (the row which enters is added, the row which leaves subtracted),
    so that the doubles differ in the last digit from a sum of the frame (`win_avg:3`, `win_sum:3`); the precision
    of `exp` of a large `numeric` (`numeric:985`).
  - Representation: the special `numeric` values are doubles (`numeric:563`, `numeric:613`, the `-0`); very long
    decimals (`numeric:996`, and `numeric:754` over the time limit: TODO 8.15).
  - Harness: `ROW_NUMBER` / `NTILE` over a window without `ORDER BY`, or among peers of its `ORDER BY`, are
    implementation-defined and should not be translated (`window:313, 324, 327`, MariaDB `win_empty_over:2`); the
    spaces at the end of a psql cell are lost (`json:87`); `concat` of a date prints it in the `DateStyle` of the
    session, which the converter changes only for whole cells (`text:54, 56`).
  **Status: PARTIAL** (after PR 74). Done:
  - `rank ('3') WITHIN GROUP`: the hypothetical row takes the type of the keys (`hyp_agg`, `Aggregates.v`);
  - a literal compared with a number takes its type in PostgreSQL (`vs_cmp_coerce`, as for the dates: `5 = '5'`
    is true, `5 = '5.5'` an error); `Test_Dialects.v` asserted the former UNKNOWN, a limit of the model which its
    own comment contradicted;
  - a column of `VALUES` with a cast to a numeric type and number literals types its string literals too
    (translator), so `SUM` over a frame holding `'NaN'` gives NaN;
  - `json_object_agg`, `array_agg`, `string_agg`, `json_agg` without `DISTINCT` over the rows of a `FROM` keep the scan
    order, which is implementation defined: not translated, as `group_concat`;
  - MariaDB's `MEDIAN (x) OVER ()` (`maria_window_aggs`, a double of 10 decimals);
  - `GROUPING (x)` belongs to the block of the columns of `x` (`grouping_of`, `SqlFull.v`); the proofs of
    `SqlScopeQuery.v` and `SqlRename.v` follow (`grouping_of_R`, `grouping_R`);
  - `0 * Infinity` is NaN and `Infinity / 0` a division by zero (`special_op`), for the doubles and the `numeric`
    values: the products of `numeric:563`;
  - the special values of `numeric` are marked (`num_special`, `k / 10 = 40`, which `fdec` ignores): `power` of a
    special `numeric` gives a `numeric` (`0`, not `-0`);
  - `exp` of `numeric` with every digit of the result (`exp_digits`, `IEEE.v`; 4 s for `exp (1234.5678)`, whose
    digits were wrong after the 77th); the power of a large integer exponent by a fixed point of the size of the
    result (`pow_round_fp`: 1 s for `1.234 ^ 5678`, which took 81 s);
  - `ROW_NUMBER`, `NTILE`, `LAG`, `LEAD`, `FIRST_VALUE`, `LAST_VALUE`, `NTH_VALUE` over a window without `ORDER BY`,
    or over one table with two rows of the same keys of the window, are not translated (but a query which the
    engine rejects: MariaDB's `LAG` without `ORDER BY`);
  - the spaces at the end of a psql cell are kept in a column of one row wider than its header;
  - the DateStyle `Postgres, MDY` of the regression database: the dialect `PostgreSQL_regress` writes the dates and
    the timestamps so in its conversions to text, and its client prints them so; `pg2result.py` no longer
    converts the cells to ISO. This checks the BC dates, which were not, and found two errors: the translator
    read `'2040-04-10 BC'` as `2040-04-10`, and `make_date (-44, 3, 15)` was 45 BC (a negative year is BC, and
    there is no year 0).
  Tests: `Test_Grouping.v`, `Test_Date.v`, `Test_Decimal.v`, `Test_OrderedSet.v`, `Test_Range.v`, `Test_Dialects.v`,
  and 4 new tests in `tools/spec/test_sql2coq.py`.
  The runs which checked these fixes found more defects of the harness, fixed too: mysqltest's `--sorted_result`
  was ignored, so a result which mysqltest had sorted was compared in the order of an `ORDER BY` (TiDB
  `executor/jointest/join` recorded `ORDER BY a DESC` as `1, 2, 2`: not an engine bug); `PREPARE`, `EXECUTE`,
  `BATCH` and a `VALUES` statement after a result were read as its rows; TiDB's `FULL JOIN ... USING` (not
  supported by TiDB, and written as an `ON` by `SqlFull.v`) and its cascades planner are not translated; a
  timestamp before the common era is read by the model and by the translator.
  Not done, with the reason:
  - MariaDB's incremental aggregates of a moving frame (`win_avg:3`, `win_sum:3`, the last digit of a double): the
    aggregate of a frame is a function of the values of the frame (`interp_agg` of the record `dialect`); MariaDB's
    result depends on the frames before it in the partition. Modelling it needs a new field of the core record and
    changes to every proof which relates dialects (congruence, refinement, the relation theorems), for a rounding
    difference.
  - `numeric:754` and `numeric:996`, on numbers of 131072 digits: the integers of the model are binary terms, whose
    multiplication is quadratic (TODO 8.15).

## Phase 9 — Backlog after PR 75

Found by the audit after PR 75 (the conformance runs of the commit `b6a731a`, the statistics of the translator,
the code). The numbers are the queries concerned in those runs.

### Coverage of the conformance runs (high)
- **9.1 Changes of the session**: a script stops at its first `SET` of `sql_mode`, a collation, `NAMES`, `time_zone`
  or `div_precision_increment` (skipped: TiDB 20,674, MySQL 12,633, MariaDB 629). The model already has these
  settings (`my_session`); the translator should go on with the dialect of the new session (a dialect per case),
  and stop only for a setting which the model does not have.
  - Done: a case carries its dialect (`sc_dialect` of `spec_case`, `with_dialect` in the files of cases), and the
    translator follows `sql_mode` (the flags which the model has: `ONLY_FULL_GROUP_BY`, `PIPES_AS_CONCAT`,
    `ANSI_QUOTES`, `NO_BACKSLASH_ESCAPES`, `REAL_AS_FLOAT`, and the strictness flags which the model's errors
    already follow), `div_precision_increment`, `group_concat_max_len`, `NAMES` of the default character set and
    collation, `time_zone` UTC, and the user variables which keep and restore them (`SET @x = @@sql_mode`,
    `SELECT @@sql_mode INTO @x`) (`my_with` of `MySQL.v`). A script still stops at another flag, another collation
    or time zone, `cte_max_recursion_depth` and MariaDB's `max_recursive_iterations`.
  - **9.1b** (open): `SET NAMES latin1` (10,903 queries of MySQL) and `utf8mb3` (4,467): a column then keeps its
    character set and collation (`Value_C`) while the literals have those of the session, and the string functions
    must keep the collation of their arguments.
- **9.2 `WITH RECURSIVE` in the translator**: the parser rejects it (`Skip('recursive with')`), while `SqlFull.v`
  has `SQ_WithRec` (TODO 3.6) (PostgreSQL 92, TiDB 118, MariaDB 39).
  - Done: `WITH RECURSIVE name (cols) AS (anchor UNION [ALL] step)` is `with_rec` (the anchors and the recursive
    terms of a chain of UNIONs of one quantifier are the anchor and the step); the relation of the recursion has the
    columns `c0, c1, ...` of the anchor. The recursion stops at an error of its last step (`rec_loop`: TiDB's
    out-of-range anchor would run 1000 steps). PostgreSQL `with`: 15 cases, 9 recursive; TiDB `cte`: 36 cases, 22
    recursive; all pass. Still skipped: several recursive CTEs in one `WITH`, `SEARCH` / `CYCLE`, a mix of `UNION` and
    `UNION ALL`, and the forms which the engines reject (`INTERSECT`, a step before the anchor, `ORDER BY` in the
    recursive term); MariaDB `cte_recursive` mostly needs `t.*` (9.5). In the MySQL family a recursive term with
    `DISTINCT`, `GROUP BY`, an aggregate, a window function, a `LIMIT`, or a reference to the relation in a
    subquery or a derived table, or twice, is not translated (`ER_NOT_STANDARD_COMPLIANT_RECURSIVE`; a `LIMIT` there
    bounds the rows of the whole recursion, not those of a step).
- **9.3 Transactions in the replay**: `BEGIN` ... `COMMIT` / `ROLLBACK` / `SAVEPOINT` make the tables unreliable;
  they can be followed on the tables of the translator (PostgreSQL 818, TiDB 1,201, MySQL 546).
- **9.4 Changes of the tables**: `UPDATE`, `DELETE`, `INSERT ... SELECT` make their tables unreliable (PostgreSQL 482,
  TiDB 1,400, MySQL 1,291, OceanBase 494): apply the simple ones in the replay (constants, conditions on columns), or
  evaluate them with the model.
- **9.5 Parser gaps**: `db.t` (TiDB 542, MySQL 312), `t.*` (PostgreSQL 45, TiDB 73), a string as an alias
  `SELECT 1 'a'` (MySQL 142), and the families `expected )` / `primary ('op' ...` (MySQL 809, TiDB 578, PostgreSQL
  152), to be broken down by construct first.
- **9.6 Constructs of the model which the translator does not write**: `ROW (...)` (MySQL 54), `ARRAY[...]`
  (PostgreSQL 55), window functions with `DISTINCT` or `FILTER` (MariaDB 43), casts to more PostgreSQL types (227).
- **9.7 Non-ASCII strings** (MySQL 220, OceanBase 41): the strings of the model are Coq strings of ASCII
  characters; needs a representation by code points, with the byte or character semantics of the character set.
  - Done (partly): the translator writes the strings whose characters are at most U+02FF (Latin-1, Latin
    Extended-A and -B, IPA) as UTF-8; the model reads its strings as UTF-8 (`Collation.utf8_decode`, the weights of
    the collations up to U+02FF): the lengths and the positions of `CHAR_LENGTH`, `SUBSTRING`, `LEFT`, `RIGHT`,
    `REVERSE`, `LPAD`, PostgreSQL's and Oracle's `LENGTH` and Oracle's `INSTR` count the characters (`utf8_chars`
    of `Values.v`), MySQL's `LENGTH` the bytes; `UPPER` / `LOWER` / `INITCAP` change the case of Latin-1 and Latin
    Extended-A (`upper_cp`, `lower_cp`; SQLite the ASCII letters only). A table of the MySQL family in another
    character set or collation than the default of the session is not translated (`CHARSET latin1`: padded
    strings, a byte per character).
  - Open: the characters beyond U+02FF (the weights of the collations there are the implicit ones, not those of
    the UCA), the character sets other than UTF-8 (9.1b).
- **9.8 Files over the memory limit**: MariaDB `union` (all its cases), TiDB `index_merge_reader` (13 cases).
  `compile_spec.sh` splits a file over its time limit only; split it when it runs out of memory too, then find the
  case which needs the memory.

### Failures left which the model can fix (medium)
- **9.9 MySQL functions**: `LPAD` / `RPAD` with an empty padding (6 cases), `INTERVAL ()` with NULL arguments (6),
  `EXTRACT` of the units `..._MICROSECOND` (4), `CAST` of an unsigned to `SIGNED` (2, it wraps), `DATEDIFF` / `SUBTIME` of
  a number read as a datetime (4), an invalid date string compared with a `DATE` (3, an error), the comparison of a
  `VARCHAR` (1), the precedence of a chained `BETWEEN` (1, parser).
  - Done: an empty padding of `LPAD` / `RPAD` (the string in MySQL 8.0, NULL in MariaDB, the empty string in TiDB:
    `my_pad`); a NULL bound of `INTERVAL (n, ...)` counts as below `n` (TiDB's `binSearch`); `EXTRACT` of the units
    `DAY_MICROSECOND` ... `SECOND_MICROSECOND`; `CAST (x AS SIGNED)` of an unsigned beyond 2^63 - 1 wraps; an integer
    given to a date function is read as a datetime (`my_ts_of`, as in the comparisons), and the string of
    `SUBTIME` / `ADDTIME` as a time (`D hh:mm:ss`); a `DATE` compared with a string which is no date nor datetime is
    an error in MySQL (`bug28940878`); the upper bound of `BETWEEN` is a predicate in the MySQL family (`a BETWEEN b
    AND c BETWEEN d AND e`). With 9.1, scripts go further and show more cases: `GREATEST` / `LEAST` of MySQL 8.0
    compare a date with the other arguments as datetimes and give a date, and strings with numbers as strings
    (`my_extremum`); a year of two digits `YY-MM-DD` is 1970-2069 (`my_yy`).
  - Open: `GREATEST` of a date or a time in a numeric context is a double in MySQL (`func_test`, 5 cases:
    `GREATEST (time '00:00:00', 120000) + 0.00` is `120000`); `type_varchar:11` is a `latin1` column (9.1b);
    **9.9b** `STR_TO_DATE` (`date_formats`, 4 cases which 9.1 shows): `%#`, the weeks `%U %u %V %v %X %x`,
    the prefixes of the month names, `%D`, `%r`, a format longer than the string.
- **9.10 Static errors** (the rest of 8.25): the aliases and CTE names of MySQL are case sensitive (`derived_cs`, 4)
  and two CTE names equal up to the case are an error (`derived_ci`, 2); a position of `ORDER BY` / `GROUP BY` beyond
  the select list (2); `ESCAPE` with a subquery (1); a window ordered by an alias of the same block; TiDB: aliases in
  a `WINDOW` clause (2), `USE INDEX` on a view (1), `ONLY_FULL_GROUP_BY` in a scalar subquery (1).
  - Done in the translator: a position of `ORDER BY` / `GROUP BY` beyond the select list is not translated (it was
    an ordering by a constant; every engine rejects it); the keys of a named window which no function uses are
    resolved all the same (TiDB: an alias of the select list there is an error); an index hint on a view and an
    `ESCAPE` with a subquery in the MySQL family are not translated. These cases are skipped, not passed: the
    translator resolves names and positions, so the model never sees these queries.
  - Open: `derived_cs` / `derived_ci` depend on `lower_case_table_names` and on the file system of the run
    (`have_case_sensitive_file_system.inc`): the translator would read the options of each test;
    `only_full_group_by:65` of TiDB needs the functional dependencies of unique keys.
- **9.11 Harness**: the version comments `/*!NNNNNN*/` and `--2` (MySQL `comments`, 5), a multi-line statement echoed
  as rows (`date_formats:0`), `RENAME TABLE` read as a row (`lowercase_table:12`).
  - Done: the header of a column over several lines (a statement over several lines repeats them: `select 1 --2`
    then `+1`, `date_formats:0`) is not read as rows; `RENAME TABLE` and an empty query `;` start a statement in a
    result file; a version comment `/*!NNNNNN*/` whose digits are not a version (5 digits, or 6 then a space) is a
    syntax error of MySQL 8.0 and is not translated.
- **9.12 TiDB's doubles**: `tan`, `cot`, `exp` of Go's math library, which are not correctly rounded (4): model its
  algorithms for TiDB, or record them as an implementation detail.
- **9.13 Server state**: roles (9), locks (7), XA, `RESET CONNECTION`, time zones, error simulation count as failures;
  the translator should not translate them (state which the model does not have), as it does for `LAST_INSERT_ID`.

### Model and proofs
- **9.14 Typed NULLs of the relation theorems** (8.30).
- **9.15 MariaDB's incremental aggregates of moving frames** (8.37, not done): a field of the record `dialect` for the
  aggregates of a frame from the frames before it, and the proofs which relate dialects.
- **9.16 Long numbers** (the rest of 8.15): numbers of 131,072 digits; machine integers (`Uint63`, `PrimInt63`) or
  another representation of the decimals.
- **9.17 Ledger gaps** (`OPEN_ISSUES.md` I9): the value of a bare column in SQLite, MariaDB, OceanBase (rows 5, 20),
  time zones other than UTC (row 12), Unicode case folding (row 24).
- **9.18 Further engines** (8.7): DuckDB, then CockroachDB.

### Code and maintenance
- **9.19 Stopgaps of PR 75 to replace by explicit fields**: the symbols `__datestyle` / `__client_text` of
  `PostgreSQL_regress`, the pseudo-collation `float8out` of `SpecRunner.v`, the marker `k / 10 = 40` of the special
  `numeric` values, MariaDB recognised by `ms_regex = 1` in `MySQL.v`.
  - Done: `vsem` has a field `vs_client : value -> client_cell` (how the client shows a value: `Cell_Value`,
    `Cell_Number` for the doubles of PostgreSQL printed by `float8out`, `Cell_Text` for the dates of
    `PostgreSQL_regress`), which replaces the pseudo-collation `float8out` and the symbols `__client_text` /
    `__datestyle`; `my_session` has `ms_engine : my_engine` (`Eng_MySQL`, `Eng_MariaDB`, `Eng_TiDB`), which replaces
    the field `ms_regex` and the tests `ms_regex = 1`.
  - Open: the special values of `numeric` are still doubles with the tag `400 + 2 * special` (`num_special`): an
    explicit representation needs a constructor of `value`, and the proofs about values with it.
- **9.20 Stable identifiers of the cases**: an identifier is the position of the statement in its script, which moves
  when the translator counts another directive (`roles:52` became `roles:70`); a hash of the statement and its
  occurrence would let runs be compared case by case.
  - Done: an identifier is `file:hash`, the first 8 hexadecimal digits of the SHA-1 of the statement with its
    spaces collapsed, then `.2`, `.3`, ... for its next occurrences in the file (`case_id` of `sql2coq.py`); the
    unit tests use `--position-ids`, the former positions. The identifiers which the documents quote from earlier
    runs (`roles:52`, `numeric:754`) are positions.
- **9.25 The cases which 9.1 shows in TiDB** (77 new failing cases of run 10, none translated before): the
  `TIMESTAMP` literals of TiDB (`types_time`, 30: a time zone `+01:00`, an hour alone `'2024-01-01 14'`, a year of
  1 to 3 digits, `14.55` for `14:55`, the rounding of more than 6 decimals), `STR_TO_DATE` of a partial date
  (`'5,2019'` with `%m,%Y` is `2019-05-00`), `EXTRACT` / `HOUR` / `MICROSECOND` of a negative time (`-838:59:59`),
  `FROM_UNIXTIME` of a string (its time zone), `DATE_ADD` with `MINUTE_SECOND` of a number, the doubles of
  `VARIANCE` and of a `FLOAT` column (`12.190999984741211`), `NOT IN` with an unsigned beyond 2^63, the temporary
  tables of TiDB (`ltemp1`), a scalar `COUNT` of an empty correlated subquery (`NULL` in TiDB's `join`).
- **9.21 `summary.py`** reads the generated files to count the cases of a file over the limit, which the next run
  deletes; the runner should print the number of cases of each file in its log.
- **9.22 A conformance smoke test in CI**: a fixed sample of cases (with the result files it needs), so that a
  regression of the harness like 8.36 is seen before a full run.
- **9.23 `tools/spec/sql2coq.py`** is one file of 3,300 lines: lexer and parser, translation, replay of the scripts,
  command line.
- **9.24 `OPEN_ISSUES.md` I9** lists as open rows 16 (arrays), 18b (ordered-set aggregates), 21 (row values) and 22
  (static typing), which are done (TODO 2.8, 3.7, 6.2, `Aggregates.v`).
