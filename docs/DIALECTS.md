# SQL dialects

The goal is one formal semantics of the query language of SQL which covers the
mainstream relational systems: PostgreSQL, MySQL, SQLite, OceanBase (in its
MySQL and Oracle modes), and the MySQL family tested by recent logical-bug detection work
(ValScope, OSDI 2026; Pinolo, ATC 2023): MariaDB, TiDB, Percona Server and PolarDB. They agree on the structure of queries and on
three-valued logic, and differ in many details. This document says how the
differences are organised, what is done, and what is planned.

## Architecture

A dialect has two parts.

1. **The engine-level part**, the record `dialect` of `src/data/sql/SqlFull.v`,
   which parameterises the evaluation of queries:
   - `canon`: the key of a value for the operations which identify values that are
     not distinct without being equal (`GROUP BY`, `DISTINCT`, set operations,
     `DISTINCT` aggregates). The identity for byte-wise string comparison; a case
     folding for a case-insensitive collation.
   - `order`, `eq3`: the comparison used by `ORDER BY`, window frames and `IN`.
   - `nulls_smallest`: where `ORDER BY` puts the NULLs by default.
   - `truth_of_value`, `value_of_truth`: how a condition is turned into a value and
     back (a boolean in PostgreSQL, 0/1 in MySQL and SQLite).
   - `supports`: the constructs of the language which the dialect accepts
     (`feature`); `accepted_by d s q` checks a query, `s` being the constructs of the dialect (`vs_supports`, a part of acceptance only: the record `dialect` of the evaluation does not hold them).
2. **The value-level part**, an instance of `Tuple.Rcd`: the type of values, and the
   interpretation of the predicates, of the function symbols and of the aggregates
   (implicit conversions, arithmetic, division, string functions, `LIKE`,
   concatenation, NULL handling of aggregates, ...). `Values.v` is the
   PostgreSQL-like base; the other dialects are in `src/data/dialects/`.

## Where the dialects differ

The table of every construct and every function name per dialect, computed from the model (so it cannot drift
from it), is `docs/DIALECT_TABLES.md` (`tools/docs/gen_dialect_tables.py`); the table below explains the differences
with their sources.

`done` means that it is modelled and tested: the engine-level aspects in
`src/testing/Test_Dialect.v`, the value-level ones in `src/testing/Test_Dialects.v`
(the same query run under the five dialects, with the expected result in each), and, for
OceanBase MySQL mode, by the conformance with the results which OceanBase records (next
section). `planned` means that it is not modelled yet.

| Aspect | PostgreSQL | MySQL 8 | SQLite | OceanBase MySQL mode | OceanBase Oracle mode | Status |
|---|---|---|---|---|---|---|
| Default `ORDER BY` position of NULL | largest | smallest | smallest | smallest | largest (doc) | done |
| `NULLS FIRST/LAST` in `ORDER BY` | yes | no | yes (3.30) | no (grammar: only in the `ORDER BY` of `ARRAY_AGG`) | yes (doc example) | done |
| Collation of strings | byte-wise | `utf8mb4_0900_ai_ci`: case insensitive, no padding | `BINARY` | `utf8mb4_general_ci` (collation 45): case insensitive, `PAD SPACE` | byte-wise | done (`canon`, `coll_key`) |
| `'a' = 'a '` | false | false | false | true (`'a' LIKE 'a '` is false) | false | done |
| `FULL JOIN` | yes | no | yes (3.39) | yes (grammar) | yes (doc) | done |
| `RIGHT JOIN` | yes | yes | yes (3.39) | yes | yes | done |
| `LATERAL` | yes | yes (8.0.14) | no | yes (grammar; doc V4.4.2: since 4.2.2; run on 4.4.2.1) | yes (doc, since 4.3.1) | done |
| `INTERSECT`/`EXCEPT` (`MINUS`) | yes | yes (8.0.31) | yes | yes (grammar: `INTERSECT`, `EXCEPT`, `MINUS`) | yes (`UNION [ALL]`, `INTERSECT`, `MINUS`; doc) | done |
| `INTERSECT ALL`/`EXCEPT ALL` | yes | yes (8.0.31) | no | no (syntax error 1064, test suite) | no (doc) | done |
| Window functions | yes | yes | yes (3.25) | yes | yes | done |
| Window frame modes | `ROWS`, `RANGE`, `GROUPS` | `ROWS`, `RANGE` | `ROWS`, `RANGE`, `GROUPS` | `ROWS`, `RANGE` (grammar) | `ROWS`, `RANGE` (doc) | done for `ROWS`, `GROUPS`; `RANGE` with an offset is planned |
| `FILTER` on aggregates | yes | no | yes (3.30) | no (grammar) | no (doc) | done |
| `ANY`/`ALL` subqueries | yes | yes | no | yes | yes | done |
| Conditions are values (booleans) | boolean | integers 1/0 | integers 1/0 | integers 1/0 | no | done (`F_Cond_Value`, `truth_of_value`) |
| String vs. number in a comparison | UNKNOWN (an error in PostgreSQL) | string read as a number | different: numbers < strings | as MySQL | string converted, UNKNOWN if not a number | done |
| Prefix of a string read as a number (`'12abc'`) | no | yes | yes | yes | no: `ORA-01722` | done |
| `/` on integers | integer, truncated | decimal, scale of the dividend + 4, rounded | integer, truncated | as MySQL (but see below) | exact | done |
| Division by zero | error | NULL | NULL | NULL (no `ERROR_FOR_DIVISION_BY_ZERO` by default) | error (`ORA-01476`) | done |
| `mod(x, 0)` | error | NULL | NULL | NULL | `x` (source) | done |
| Invalid cast / string used as a number | error (`invalid input syntax`) | prefix read, warning | prefix read | prefix read | error (`ORA-01722`) | done |
| Scalar subquery with several rows | error | error | value of the first row | error | error | done |
| `\|\|` | concatenation | logical OR | concatenation | logical OR (test suite) | concatenation, NULL is `''` (source) | done |
| `CONCAT` and NULL | ignores NULL | NULL | ignores NULL | NULL (test suite) | `NULL \|\| x` is `x` (source) | done |
| `''` and NULL | different | different | different | different | the same (source: `is_null_oracle`) | done |
| `LIKE` case sensitivity | sensitive | insensitive | insensitive (ASCII) | insensitive | sensitive | done |
| `SUBSTR(s, 0, n)`, negative start | start clipped to 1 | `''` / from the end | position 0 is before the first character | `''` / from the end (test suite) | start 1 / from the end (source) | done |
| `GREATEST`/`LEAST` with a NULL | ignores NULL | NULL | scalar `max`/`min`: NULL | NULL (source) | NULL (source) | done |
| `avg`, `sum` of integers | exact numeric, integer | decimal (scale + 4), integer | real, integer | as MySQL | number | done |
| Aggregate names | `string_agg`, `bool_and` | `group_concat` | `group_concat`, `total` | as MySQL | `listagg` (NULLs ignored; doc) | done |
| Aggregate in `ORDER BY` makes a single group | yes | yes | yes | yes (test suite) | yes | done |
| Default `sql_mode` | n/a | `ONLY_FULL_GROUP_BY`, `STRICT_TRANS_TABLES`, ... | n/a | `STRICT_ALL_TABLES`, `NO_ZERO_IN_DATE`, `NO_AUTO_CREATE_USER` (source) | n/a | recorded |
| Bare columns in a grouped query | rejected | rejected (`ONLY_FULL_GROUP_BY`) | allowed (arbitrary row; the row of the `min`/`max`) | allowed by default (value is implementation defined) | rejected | planned |
| Row limiting | `LIMIT`/`OFFSET`, `FETCH FIRST` | `LIMIT`/`OFFSET` | `LIMIT`/`OFFSET` | `LIMIT`/`OFFSET` | `OFFSET ... FETCH FIRST ... ROWS [ONLY \| WITH TIES]`, `PERCENT` | `LIMIT`/`OFFSET` done; `WITH TIES`, `PERCENT` planned |
| `ROLLUP`, `CUBE`, `GROUPING SETS` | yes | `WITH ROLLUP` | no | yes (grammar) | yes | yes (`GROUPING()` too) | all, and `GROUPING()` |
| `WITH RECURSIVE` | yes | yes | yes | yes (grammar) | yes | yes (bounded by `rec_fuel`) |
| Functions, predicates and aggregates which exist only in some dialects (`string_agg`, `group_concat`, `listagg`, `total`, `ifnull`, `nvl`, `is distinct from`, `<=>`) | | | | | | done (`accepted_by` checks the names) |
| Integer range and overflow | 4/8 bytes, error | 8 bytes, error | 8 bytes, to real | as MySQL | number | not modelled |
| Floating-point numbers | `float8`/`float4`, errors on overflow, underflow and division by zero, NaN = NaN and greatest; shortest text, `1e+15` | `DOUBLE`, `FLOAT` (binary32); strings in arithmetic are doubles; overflow is an error; shortest text, `1e15` | `REAL` (binary64); text `%!.15g` (`0.3`, `1.0e+15`) | as MySQL | `NUMBER` (no float literal) | done (`IEEE.v`, `Value_F`: correctly rounded operations, binary64 and binary32) |
| Accent folding (`_ai_ci`) | no | yes | no | yes | no | not modelled |
| Blobs, dates, JSON, regular expressions | | | | | | not modelled |

## The MySQL family: MariaDB, TiDB, Percona, PolarDB, PolarDB-X

These five share the value semantics of `MySQL.v` (`mysql_vs`, parameterised by the padding and the
case sensitivity of the collation, and by the constructs supported). The differences which the
formal model captures, from the source of MariaDB and TiDB (`MariaDB/server` at the tag `mariadb-12.0.2`,
`pingcap/tidb` at `e35413c`, November 2026), from the documentation of PolarDB, for Percona Server 8.0.43-34 from its source and server runs (section 4.5), and for PolarDB-X from
the source of its compute node (`polardb/polardbx-sql` at `polardbx-sql-5.4.19-20250822-17558320`) and runs on the
server (next section):

| | MySQL 8 | MariaDB | TiDB | Percona Server 8.0.43-34 | PolarDB (MySQL edition, 8.0.2) | PolarDB-X (CN 5.4.19, DN 8.0.32) |
|---|---|---|---|---|---|---|
| Default collation | `utf8mb4_0900_ai_ci`, NO PAD | `utf8mb4_uca1400_ai_ci`, PAD SPACE | `utf8mb4_bin`, PAD SPACE: case sensitive | as MySQL | as MySQL | `utf8mb4_general_ci` (connection: `utf8mb3_general_ci`), PAD SPACE, case and accent insensitive |
| `ONLY_FULL_GROUP_BY` by default | yes | no | yes | yes | yes | no (`sql_mode` is `NO_ENGINE_SUBSTITUTION`) |
| `INTERSECT`, `EXCEPT` (with `ALL`) | yes (8.0.31) | yes | without `ALL` (the planner refuses `ALL`, error 1105) | yes | no (MySQL 8.0.18) | without `ALL`; `MINUS`; one precedence for the set operators, left to right |
| `FULL JOIN` | no | no | no (parsed; a syntax error in 8.5.4, error 1235 in 9.0.0-beta.2.pre) | no | no | no (error 4500) |
| `LATERAL` | yes | no | from the development version 9.0 (a syntax error in 8.5.4) | yes | yes | no (error 4501) |
| `FILTER (WHERE ...)` | no | no (from 13.2) | no | no | no | parsed and ignored (wrong results): not modelled |
| `FETCH FIRST ... WITH TIES` | no | yes | no | no | no | no |
| `GROUPS` frames | no | no | parsed, rejected by the planner | no | no | no |
| `ROLLUP`, `CUBE`, `GROUPING SETS` | `WITH ROLLUP` | `WITH ROLLUP` | `WITH ROLLUP`, `GROUPING()` | `WITH ROLLUP` | `WITH ROLLUP` | all, and `GROUPING()` |
| `NULLS FIRST/LAST` | no | no | no | no | no | parsed and ignored (wrong results): not modelled |
| `DECIMAL` stored by a temporary table (`tmp_store`) | rounded to its scale where a derived table, CTE or set operation is materialized | as MySQL | rounded only where `DISTINCT` or a set operation produce the rows (`tmp_dedup`) | as MySQL | as MySQL | as MySQL (the data node) |
| Table functions | `JSON_TABLE` | not checked (the record has MySQL's) | not checked (the record has MySQL's) | `JSON_TABLE`, `PERCONA_SEQUENCE_TABLE` (`SEQUENCE_TABLE`) | not checked (the record has MySQL's) | not checked |
| `LIKE`, `REGEXP` collation | of an operand with an explicit collation, else the session's (`like_coll`, `my_rx_coll`) | as MySQL | as MySQL | as MySQL | as MySQL | as MySQL on the data node; see below for the compute node |

The rows of `INTERSECT ALL`, `FULL JOIN` and `LATERAL` for TiDB, and the last two rows, follow pull requests #84 to
#87 (December 2026), from runs on TiDB 8.5.4 and the development version, MySQL 8.4.13 and MariaDB 13. The MariaDB
column is pinned to MariaDB 12.0.2, the release of the ValScope paper, by runs on the Docker image `mariadb:12.0.2`
(`tools/spec/dialect_probes/mariadb-12.0.2/`, tests `Test_MariaDB12.v`).

Not covered for these systems: the Oracle mode of MariaDB (`sql_mode=ORACLE`), the functions which exist in
only one of them (the tables are those of MySQL), TiDB's new-collation framework beyond `utf8mb4_bin`,
the value of a bare column in MariaDB, and the optimizer-visible differences (which do not change results).
The PolarDB engine is not open for the SQL layer in the same way: for it the model relies on the documentation.
Percona Server 8.0.43-34 is modelled from its source and server runs (section 4.5 below).

## Closeouts of the dialects (TODO 4.1-4.8)

A closeout has two parts. The **functions**: `tools/functions/closeout.sh ENGINE SOURCE` reads the names which the
engine registers from its source, asks Coq which of them the tables of the dialect have, and classifies the others
(construct of the grammar, operator or `CAST`, excluded with a reason, not modelled yet); the result is
`docs/closeouts/ENGINE.md`. The **constructs** of the `SELECT` statement: one table per dialect below.

### PostgreSQL (4.1)

Functions: `docs/closeouts/PostgreSQL.md` (`pg_proc.dat` at `b443bc7`: 2,816 names; 33 not modelled yet, each
group with what it needs). Constructs (PostgreSQL 17, with `Versions.v` for 12-16):

| Construct | Status |
|---|---|
| Types: integers (2/4/8 bytes), `numeric` with scale, `float4`/`float8`, `text`/`varchar`/`char`, `bool`, `date`, `time`, `timestamp[tz]`, `interval`, `json`, `jsonb`, arrays | modelled (`Values.v`, `PostgreSQL.v`) |
| Geometric, network, range, text-search, XML, `money`, bit strings, `uuid`, `bytea` encodings | excluded: types outside the value domain (`docs/closeouts/PostgreSQL.md` lists their functions) |
| `search_path`, `pg_catalog` | excluded: names are resolved before the query; the model's tables are named directly |
| `TABLESAMPLE` | excluded: random (the result is any sub-bag); the runner's `sub_bag` can check it |
| `FETCH FIRST ... ROWS ONLY \| WITH TIES`, `OFFSET` | modelled (`SQ_Fetch`, `F_Fetch_Ties`, PostgreSQL 13) |
| `GROUPING SETS`, `ROLLUP`, `CUBE`, `GROUPING()` | modelled |
| `LATERAL`, table functions, `WITH ORDINALITY` | modelled (`Fr_Fun`, `pg_table_funs`) |
| `ROWS FROM (f(...), g(...))` | not modelled: the zip of several table functions (each one alone is modelled) |
| `DISTINCT ON` | modelled as a derived form (`distinct_on`) |
| `WITH ... [NOT] MATERIALIZED` | modelled: no effect on the result (a CTE without side effects) |
| `WITH RECURSIVE ... SEARCH ... SET`, `CYCLE ... SET` | not modelled: the ordering column and the cycle mark (the recursion itself is modelled, bounded by `rec_fuel`) |
| `ORDER BY ... USING <` / `>` | the same as `ASC` / `DESC` (the operators of the default B-tree class); other operators are excluded (user-defined operator classes) |
| `NULLS FIRST/LAST`, `FILTER`, `GROUPS` frames, frame exclusion | modelled |
| Collations | the model compares by code points (the `C` collation); ICU/libc collations are excluded (open issue: the tables of the collations) |
| `interval` output styles (`IntervalStyle`) | the default `postgres` style only |
| `INSERT ... RETURNING`, generated columns | outside the query language (no effect on `SELECT`) |

### MySQL (4.2)

Functions: `docs/closeouts/MySQL.md` (369 names; 9 not modelled yet). Constructs (8.0 and 8.4; 5.7 by `Versions.v`):

| Construct | Status |
|---|---|
| `sql_mode`: `ONLY_FULL_GROUP_BY`, `PIPES_AS_CONCAT`; `div_precision_increment`, `group_concat_max_len`, default collation | modelled (`my_session`) |
| `sql_mode`: `ERROR_FOR_DIVISION_BY_ZERO`, `STRICT_*` | no effect on `SELECT` (they turn warnings into errors on writes) |
| `sql_mode`: `ANSI_QUOTES`, `NO_BACKSLASH_ESCAPES`, `HIGH_NOT_PRECEDENCE` | lexical: decided by the parser, before the model |
| `HAVING` and `ORDER BY` on aliases | modelled (translator: `subst_deep`) |
| `GROUP BY ... WITH ROLLUP`, `GROUPING()` | modelled |
| `JSON` type and functions, `JSON_TABLE` | modelled (`JsonFuns.v`, `my_table_funs`) |
| `MATCH ... AGAINST` | excluded: needs a full-text index and its relevance ranking |
| `REGEXP`, `REGEXP_*` (ICU) | modelled (`Regex.v`, flavor ICU) |
| `utf8mb4_0900_ai_ci`, `utf8mb4_general_ci`, `utf8mb4_bin` | modelled (`Collation.v`); accent folding beyond the tables is open |
| `LIMIT n`, `LIMIT o, n`, `LIMIT n OFFSET o` | modelled |
| `TABLE t`, `VALUES ROW(...)` statements | modelled (`SELECT * FROM t`, `values_`) |
| `INTERSECT`, `EXCEPT` (8.0.31), `LATERAL` (8.0.14), windows and CTEs (8.0) | modelled, with version flags |
| User variables `@a := ...` in a query | excluded: the order of evaluation is unspecified (the manual says so) |
| `SELECT ... INTO`, hints, `FOR UPDATE` | no result semantics (TODO 3.11) |
| `DIV`, `MOD`, `%`, bit operators (64-bit unsigned) | modelled |

### MariaDB (4.3)

The record is MariaDB 12.0.2 (`MariaDB12_0` in `Versions.v` is the record itself). Functions: `docs/closeouts/MariaDB.md`
(277 names of the 12.0.2 source; 27 not modelled yet); `ANY_VALUE`, `REGEXP_LIKE` and the operators `->` and `->>`
of MySQL are not accepted (12.0.2 has none of them). Differences from MySQL are in the table of "The MySQL family"
above (`uca1400` collations, no `FILTER` before 13.2, `INTERSECT ALL` since 10.5, `WITH TIES` since 10.6, PCRE
regular expressions; a `RANGE` frame with an offset needs a single sort key, one bounded by `CURRENT ROW` does not).
Excluded: the Oracle mode (`sql_mode=ORACLE`, its `*_oracle` functions), system-versioned
tables (`FOR SYSTEM_TIME`: the history of a table is not in the database of the model), sequences (`NEXTVAL`: state),
dynamic columns (`COLUMN_*`: blobs). `ROWNUM()` is the `rownum_le` derived form; `MEDIAN` and `PERCENTILE_*` are the
ordered-set aggregates (`Aggregates.v`).

### TiDB (4.4)

Functions: `docs/closeouts/TiDB.md` (467 names of `ast/functions.go`; 19 not modelled yet). Collation `utf8mb4_bin`
with the new collation framework (modelled), `utf8mb4_general_ci` and `utf8mb4_unicode_ci` (modelled by `Collation.v`),
`gbk_*` excluded (character set). `tidb_*` variables which change results: none for `SELECT` besides `sql_mode`;
`tidb_enable_*`, `tidb_opt_*` change plans only. `AS OF TIMESTAMP` (stale read) excluded: the history of the database is
not in the model. `FULL OUTER JOIN`, `INTERSECT/EXCEPT [ALL]`, recursive CTEs, windows, `ROLLUP` + `GROUPING`, JSON and
RE2 regular expressions are modelled. Since pull request #84 `INTERSECT ALL`, `EXCEPT ALL` and `FULL OUTER JOIN` are
not accepted (`tidb_supports`): the parser has them, the planner of 8.5.4 refuses them; and since #87 the
temporary tables follow `tmp_dedup`. `TABLESAMPLE` excluded (random).

### MySQL 9.4 (`MySQL94`)

The record of MySQL 9.4.0, the release of the ValScope paper (OSDI 2026): `MySQL_9_4` in `MySQL.v`, restricted by
`Versions.v` to `MySQL94`. It was established from the source (`mysql/mysql-server`, tags `mysql-8.4.13`, `mysql-9.0.0`
to `mysql-9.3.0`, `mysql-9.4.0`) and from runs of the Docker images `mysql:8.4.13`, `mysql:9.4.0` and, to tell a fix
from a defect, `mysql:9.7` (9.7.4), on 2026-12-18 (`tools/spec/mysql94/`: the probes, `run.sh`, and the recorded
results in `results/`). The MySQL 9.4 manual could not be archived (`dev.mysql.com` is not reachable from the
development environment); nothing here rests on it.

| Aspect | 8.4.13 | 9.4.0 | Model | From |
|---|---|---|---|---|
| Default session (`sql_mode`, `collation_server`, `div_precision_increment`, `group_concat_max_len`, `optimizer_switch`) | | the same as 8.4 | `my_default_session`, the session of 8.4 | `SHOW GLOBAL VARIABLES` on both servers |
| Constructs of `SELECT` (`feature`) | | the same as 8.4 | `vs_supports MySQL94 = vs_supports MySQL84` (`Test_MySQL94.same_features`) | `sql/sql_yacc.yy` diff, probes |
| A decimal result of `+ - * /`, unary `-`, `ABS`, `MOD` used in another operation, a comparison, a `CAST`, a double, an aggregate | keeps the digits of the long division (`1/3*3` is `1.0000`, `CAST(1/7 AS DOUBLE)` is `0.142857142`, `1/7 = 0.1429` is 0) | rounded to its scale first (`0.9999`, `0.1429`, 1) | `my_round_dec_vs` (MySQL.v), `my_dec_to_scale` (ValueKit.v) | `Item_func_numhybrid::val_decimal` / `val_real`, `sql/item_func.cc` at `mysql-9.4.0` lines 1735-1745, 1817-1827; first in 9.3.0; 1,200 differing generated queries |
| `AVG` | keeps its digits | keeps its digits | unchanged | probes (`AVG(y)*100000000`) |
| `GROUP BY ... WITH ROLLUP` over no row | no row | the grand total row (`NULL, 0`) | the grand total row, for every dialect (`SqlFull.v`; `Test_Grouping.rollup_empty`) | `AggregateIterator::Read`, `sql/iterators/composite_iterators.cc` at `mysql-9.4.0` lines 270-279; first in 9.1.0; 342 differing generated queries |
| `JSON_ARRAYAGG (x NULL ON NULL)` / `ABSENT ON NULL` | syntax error | accepted, the same as `JSON_ARRAYAGG (x)` / error 1235 (not supported) | `json_arrayagg` (the clause is not in the abstract syntax) | grammar, probes |
| Functions added: `string_to_vector`, `to_vector`, `vector_to_string`, `from_vector`, `vector_dim`, `json_duality_object`, `etag`; removed: `version_with_update` | | | `VECTOR` type not modelled; `json_duality_object` only in a duality view (error 6484 elsewhere) | `docs/closeouts/MySQL94.md` |
| Values of the 171 modelled functions and the aggregates | | identical: 0 differences of value over 47,166 calls (only some warnings differ) | unchanged | `results/functions-8.4.13-vs-9.4.0.txt` |
| Keywords | `CUBE`, `QUALIFY`, `TABLESAMPLE` reserved | not reserved in `INFORMATION_SCHEMA.KEYWORDS`; `LIBRARY` reserved; `EXTERNAL`, `MANUAL`, `PARALLEL` no longer accepted as bare column aliases | lexical: decided before the model | probes |

Two defects of 9.4.0 found by these runs are recorded in `docs/ENGINE_BUGS.md` (not modelled: the model gives the
correct result): `INTERSECT` / `EXCEPT` match a non-NULL constant with a NULL operand (`SELECT 1 INTERSECT SELECT NULL`
is `1`), and `WITH ROLLUP` over a `WHERE` which the optimizer finds impossible (`WHERE 1 = 0`) still returns no row.
Both are correct on 8.4.13 and 9.7.4 for the first, on 9.7.4 for the second.

SQLMRLab: the relations proved for MySQL 8.4 do not carry over by `dialect_refinement` (the records differ on the
arithmetic of decimals); see SQLMRLab's `doc/design/mr-dialects.md`.

### Percona Server (4.5)

Pinned to Percona Server for MySQL 8.0.43-34, the release of the ValScope paper (`Percona8_0_43` in `Versions.v`,
`VERSION ()` = `8.0.43-34`). The SQL layer was diffed against MySQL 8.0.43 from source (`percona/percona-server` at
`Percona-Server-8.0.43-34`, `mysql/mysql-server` at `mysql-8.0.43`) and every behaviour was checked on the Docker
server, next to MySQL 8.0.43 and 8.4.7: `docs/closeouts/Percona.md` classifies every changed file and
`tools/spec/probes/percona-8.0.43/` holds the probes and their outputs. One change reaches the result of a query:
the table function `PERCONA_SEQUENCE_TABLE (n)` (deprecated name `SEQUENCE_TABLE`): the rows `0 .. n - 1` of a column
`value BIGINT UNSIGNED`, `n` converted as `val_int`, at most `@@tf_sequence_table_max_upper_bound` (1048576) rows,
lateral as `JSON_TABLE`. It is modelled (`ps_sequence_table`, `Test_Percona.v`). `PERCONA_SEQUENCE_TABLE` and
`CLUSTERING` are reserved words (lexical). No built-in function is added (`sql/item_create.cc` is unchanged); the
hash functions are components that the default server does not load. The default session is MySQL's. So `Percona`
is `MySQL` with the sequence table and its version string, and `percona_refines_mysql` (`Refinement.v`) proves
that they give the same rows to every query which neither calls `VERSION ()` nor uses the sequence table.

### PolarDB (4.6)

PolarDB for MySQL 8.0.1/8.0.2 follows MySQL 8.0.13/8.0.18 (from the Alibaba documentation, "Engine versions"); the dialect
`PolarDB` is MySQL without `INTERSECT`/`EXCEPT` (`polar_supports`). Hints and parallel query have no effect on results;
the `IMCI` columnar engine returns the same results (excluded: plans). PolarDB-X (distributed) is the
next section; the PostgreSQL/Oracle editions are not added as dialects (closed engines; the PostgreSQL edition is
covered by PostgreSQL).

### PolarDB-X (CN 5.4.19, DN 8.0.32)

The "PolarDB" of the ValScope paper is PolarDB-X, the distributed edition (`dialect-docs/README.md` of the project:
its server reports the data node `8.0.32-X-Cluster`), not PolarDB for MySQL. Its dialect is `PolarDBX`
(`src/data/dialects/PolarDBX.v`; `PolarDBX5_4_19` in `Versions.v`): the MySQL kernel (`mysql_vs`, which is the data
node's semantics, MySQL 8.0.32) under PolarDB-X's session, with the constructs that its compute node accepts and the
functions that its validator knows. Sources: the compute node's source (`polardb/polardbx-sql`, tag
`polardbx-sql-5.4.19-20250822-17558320`, commit `b1019bbf`) and runs on the Docker image `polardbx/polardb-x:latest`
(CN `5.6.29-PXC-5.4.19-SNAPSHOT`, DN `8.0.32-X-Cluster-8.4.19`), recorded in `tools/spec/dialect_probes/polardbx-5.4.19/`
(`run_probes.py` runs them again; `setup.sql` creates the table, `constructs.sql`, `functions.sql` and `plan.sql`
hold the queries, each `.out` the server's text). The official manual (`doc.polardbx.com`) could not be archived:
its host is not reachable from the development environment, so no row rests on it.

- **Session.** `sql_mode` `NO_ENGINE_SUBSTITUTION` (bare columns and `SELECT DISTINCT ... ORDER BY` a column that is
  not selected are accepted; `||` is OR), `utf8mb4_general_ci` for the columns of a `drds` database (the default mode
  of `CREATE DATABASE`) and `utf8mb3_general_ci` for the connection: PAD SPACE, case and accent insensitive;
  `div_precision_increment` 4, `group_concat_max_len` 1024.
- **Constructs.** `INTERSECT`, `EXCEPT`, `MINUS`; no `INTERSECT ALL` or `EXCEPT ALL`; `RIGHT JOIN`, no `FULL JOIN`
  or `LATERAL`; `ROLLUP`, `CUBE`, `GROUPING SETS`, `GROUPING`; windows in `ROWS` and `RANGE` (no `GROUPS`,
  `EXCLUDE`, `IGNORE NULLS`, `FROM LAST`; `RANGE` only over one key; `RANK`, `DENSE_RANK`, `PERCENT_RANK` and
  `CUME_DIST` need an `ORDER BY`, while `LAG` and `LEAD` do not, which the model's single feature
  `F_No_Order_List` cannot express: it rejects all six); `FETCH FIRST n ROWS ONLY` without `WITH TIES` or `PERCENT`;
  `WITH RECURSIVE`, `ANY`/`ALL`, row `IN`. The set operators have one precedence, left to right
  (`SELECT 1 UNION SELECT 1 INTERSECT SELECT 2` is empty): `tools/spec/sql2coq.py --dialect PolarDBX` parses so.
- **Parsed and ignored.** `FILTER (WHERE ...)` and `NULLS FIRST/LAST` are accepted and dropped from the plan
  (`plan.out`: the text pushed down has neither; `COUNT(*) FILTER (WHERE a > 1)` counts every row). These are
  wrong results, not semantics: the record does not support them, so no relation proved for PolarDB-X uses them.
- **Functions.** The compute node checks each call against its operator table before anything is pushed down;
  `REGEXP_LIKE`, `REGEXP_INSTR`, `REGEXP_SUBSTR`, `REGEXP_REPLACE`, `ANY_VALUE`, `INET_ATON`, `INET_NTOA`,
  `IS_IPV4`, `JSON_OVERLAPS` (and the model's synonym `TIMESTAMP_DIFF`) are refused (error 4526) though the data node
  has them; `pdx_missing_functions` removes them from the MySQL tables. Every other function of the MySQL record
  was called (`functions.out`). Not done yet: a closeout of the functions that only the compute node has
  (`docs/closeouts/`), which needs an extractor of `TddlOperatorTable` in `tools/functions/catalogue.py`.
- **Plan-dependent, not modelled.** A query over tables of one group is pushed down whole, and the data node
  computes it as MySQL 8.0.32 does (`SELECT a / 3 FROM t` is `0.3333`). Where the compute node computes an
  expression itself, it differs: an expression of constants is folded by the optimizer, where `7 / 2` is
  `3.500000000` and `1 / 7` is `0.142857142` (the quotient truncated at the scale of `FastDecimalUtils.div`,
  `frac1 + frac2 + 4` rounded up to a multiple of 9, never rounded to `frac1 + 4`), `9223372036854775807 + 1`
  wraps around, `'abc' REGEXP 'B'` is case sensitive and `'a' LIKE 'a '` is true. The compute node also prints the
  data node's doubles in Java's notation (`1.0`, `1.0E-4`). Which node computes an expression is a choice of the
  optimizer, so one deterministic record cannot follow it; these differences are listed for the testing tools,
  which should not compare such results across engines.

### SQLite (4.7)

Functions: `docs/closeouts/SQLite.md` (3.54.0 amalgamation; 19 not modelled yet). Constructs: `group_concat` with
`ORDER BY`, `NULLS FIRST/LAST`, `FILTER`, windows and `GROUPS` frames, `LIMIT` expressions, `VALUES`, the bare columns of
`min`/`max` (`F_Bare_Column`), `typeof`, affinity in comparisons (`vs_cmp_coerce`) are modelled. `ROWID`/`_rowid_`
excluded (physical identifiers: not in the database of the model). `INDEXED BY`, `WITHOUT ROWID`, generated columns,
`RETURNING`: no effect on `SELECT` results. Pragmas: `case_sensitive_like` changes `LIKE` (modelled: the default,
insensitive for ASCII); `reverse_unordered_selects` changes only unspecified orders (no effect on the bag);
`legacy_alter_table` concerns DDL.

### OceanBase MySQL mode (4.8)

Functions: `docs/closeouts/OceanBaseMySQL.md`, regenerated at the release of the ValScope paper, OceanBase CE 4.4.2.1
(tag `v4.4.2_CE_BP1`, `8cf64ed`): 507 names registered by `REG_OP`: 184 modelled, 8 by a construct, 269 excluded
with a reason, and 46 not modelled yet, the functions of the collections (arrays, maps and vectors), whose core is
modelled and whose functions are modelled by groups (`docs/COLLECTIONS.md`; the master of November 2026 had 527
names and 72 not modelled). The functions of
the MySQL mode which MySQL does not have, and those where OceanBase differs (`ROUND`, `TRUNCATE`, the time zone
`+08:00` of the session), are in `ob_my_funs` of `OceanBase.v` and in `docs/functions/oceanbase.md`. Constructs: as MySQL, with the differences of the table
"Where the dialects differ" (`PAD SPACE` collation, `MINUS`, `FULL JOIN`, `GROUPING SETS` in MySQL mode). Hints have no
semantic effect. Conformance: 768/769 of the recorded results of the test suite (`docs/CONFORMANCE.md`). Functions of
the Oracle mode: `docs/closeouts/OceanBaseOracle.md`.

**Checked on a real server (2026-12-18).** OceanBase CE 4.4.2.1 (`oceanbase/oceanbase-ce` in Docker, a MySQL tenant;
`version()` is `5.7.25-OceanBase_CE-v4.4.2.1`, build `8cf64ed`) was run for the first time against the record, with
the documentation of `oceanbase-doc` at `V4.4.2` (`657fc5a`) as the reference. The probes and the recorded answers are
in `tools/spec/oceanbase/` (`probe.py`; outputs in `tools/spec/oceanbase/4.4.2.1/`):

- the defaults of a new session (`server.txt`): `sql_mode` `STRICT_ALL_TABLES,NO_ZERO_IN_DATE,NO_AUTO_CREATE_USER`,
  `utf8mb4_general_ci`, `div_precision_increment` 4, `group_concat_max_len` 1024, as `ob_my_default_session`;
- one query for each construct of `SqlFull.feature` (`constructs.tsv`, answers in `constructs.out`):
  `src/testing/Test_OceanBase442.v` checks that `ob_my_supports` gives what the server accepts. Two flags were wrong
  and are corrected: `IGNORE NULLS` / `RESPECT NULLS` and `NTH_VALUE ... FROM LAST` are accepted (the grammar has
  `opt_respect_or_ignore_nulls` and `opt_from_first_or_last`; the documentation pages `first_value` and `nth-value`
  of the MySQL mode). Also recorded: `INTERSECT DISTINCT`, `FETCH FIRST ... ROWS ONLY` and `OFFSET ... FETCH` are
  syntax errors in MySQL mode; `VALUES ROW (...)` is accepted;
- 70 queries on values (`values.test`, answers in `values.result`: collation and padding, `||`, division and its
  scale, `DIV`, `MOD`, conversions of strings, three-valued logic, `GREATEST`, `SUBSTR`, `GROUP_CONCAT`, integer
  overflow, subqueries, `ROLLUP`, windows, `IGNORE NULLS`, `FROM LAST`): 55 are in the translated fragment, and
  `Test_OceanBase442.v` checks them under `OceanBaseMySQL`. Three differed, each with its reason in the test: two are
  the value kept for a group of strings equal under the collation (`'a'`, `'A'`, `'a '`), which depends on the order
  of storage (I11 of `OPEN_ISSUES.md`; MySQL 8.4.13 behaves as OceanBase); one was `ROUND(x, d)` with `d` a string or a
  non-integer, where OceanBase rounds `d` and keeps the scale of `x` (`round(1.2345, '2')` is `1.2300`; MySQL 8.4.13,
  MariaDB 12.0.2 and TiDB 8.5.3 give `1.23`), modelled since 2026-12-19.
- **The functions of the MySQL mode (2026-12-19).** 70 more queries on the same server (`values.test`) cover the 20
  functions which the MySQL mode adds to MySQL (`NVL`, `LNNVL`, `ORA_DECODE`, `ORA_TRUNC`, `PAD`, `SPLIT_PART`,
  `INT2IP`, `IP2INT`, `URL_ENCODE`, `URL_DECODE`, `GET_FORMAT`, `TIMESTAMPADD`, `TO_SECONDS`, `YEARWEEK`,
  `TIME_TO_USEC`, `USEC_TO_TIME`, `FORMAT_BYTES`, `FORMAT_PICO_TIME`, `JSON_APPEND`, `MEMBER OF`), `ROUND` and
  `TRUNCATE` with digits which are not an integer literal or of a double, and the time zone `+08:00` of a new
  session (`UNIX_TIMESTAMP`, `FROM_UNIXTIME`, `UTC_TIMESTAMP`); the model gives every answer. Five registered names
  are not callable in the MySQL mode (`bool`, `set_collation`, `cur_date`, `connect_by_root`, `set_to_str`: a syntax
  error or `FUNCTION does not exist`) and are excluded, with `to_pinyin` (the pinyin dictionary of the server).
- **`TO_CHAR` (2026-12-19).** 40 more queries on the same server cover `TO_CHAR` with one argument, with the number
  format models of Oracle (every element of `ObNFMElem::NFM_KEYWORDS`, the checks of their places, overflow to `#`,
  `EEEE`, `RN`, `X`, `TM`, `TME`, `V`, `B`, `FM`) and with the datetime format models of Oracle (the elements of
  `ObDFMFlag::PATTERN` on dates, datetimes and times, literals in double quotes, `FM`, the errors of `FF7`, the time-zone
  elements, `YEAR` and of a result longer than 100 characters); the model (`nfm_to_char`, `dfm_to_char` of
  `OceanBase.v`) gives every answer.
- **`JSON_VALUE` and `JSON_QUERY` (2026-12-19).** 30 more queries on the same server cover the clauses `RETURNING`,
  `ON EMPTY`, `ON ERROR` and the wrappers, the conversions to `SIGNED`, `UNSIGNED`, `DECIMAL(p,s)`, `DOUBLE` and
  `CHAR(n)`, and how the server keeps the numbers of a document (an integer of the 64-bit ranges as it is, any other
  number as a double: `1.50` is `1.5`, `1e2` is `100.0`); the model (`ob_json_value`, `ob_json_query`, `ob_jnorm` of
  `OceanBase.v`) gives every answer. The returned types `FLOAT`, `DATE`, `DATETIME`, `TIME`, `YEAR` and `BINARY` are not
  modelled.
- **`JSON_SCHEMA_VALID` and `JSON_SCHEMA_VALIDATION_REPORT` (2026-12-19).** 88 more queries on the same server cover
  every keyword of draft 4, the values of the wrong type which the server ignores, local and remote `$ref`, the
  compositions, the order in which the server checks the keywords and the locations of its report; the model
  (`js_valid` of `OceanBase.v`) gives every answer, those of the last 14 queries written after the model.
- The run found one error of the MySQL family kernel, corrected in `MySQL.v` (`my_z_arg`): an integer argument given
  as a string is the integer it starts with, not its rounded value (`CAST('12.5' AS SIGNED)` and `repeat('x', '2.6')`
  give 12 and `'xx'`; the same on MySQL 8.4.13, MariaDB 12.0.2 and TiDB 8.5.3, run on the same day).
- Random differential testing (`tools/spec/live_diff.py --engine oceanbase`, seeds 1 and 2): 3,400 generated
  queries over random tables (integers with NULLs, short strings; arithmetic, comparisons, `CASE`, `BETWEEN`, `IN`,
  `LIKE`, grouping, joins, `UNION`/`INTERSECT`/`EXCEPT`/`MINUS`, subqueries), 50 rejected by the server, 3,103
  translated and checked by the extracted interpreter: no difference.

Not covered: the Oracle mode (the CE image has no Oracle tenant), accent folding of `utf8mb4_general_ci`
(`'ä' = 'a'`), and the functions of the collections which their groups have not modelled yet (`docs/COLLECTIONS.md`).

## Versions (TODO 4.10)

`src/data/dialects/Versions.v` gives the release which introduced each construct (`introduced`), per family
(PostgreSQL, MySQL, SQLite, MariaDB, TiDB, OceanBase, PolarDB-X), and `at_version d fam v` restricts a dialect to the constructs of
version `v` (`at_version_sub`: a version never extends a dialect). Named versions: `MySQL57`, `MySQL80` (8.0.30),
`MySQL84`, `MySQL94`, `PostgreSQL12`, `PostgreSQL17`, `SQLite3_24`, `SQLite3_45`, `MariaDB10_4`, `MariaDB10_6`,
`MariaDB12_0`, `TiDB4`, `TiDB8_5`, `OceanBase4_4_2` (4.4.2.1, MySQL mode; `LATERAL` from 4.2.2 by the 4.4.2
documentation), `PolarDBX5_4_19`.
Within a record only the acceptance of constructs depends on the version; the values of functions are those of the
latest version (a function added in a release is accepted by earlier ones). `MySQL94` restricts its own record,
`MySQL_9_4`, which differs from `MySQL` in values (the decimal rounding of MySQL 9.3). Tests: `src/testing/Test_Versions.v`.

## OceanBase Oracle mode (closeout, TODO 4.9)

The parser of the Oracle mode (`sql_parser_oracle_mode.y`) is in the closed enterprise source of OceanBase, and
no expected results are recorded for it. Every behaviour of the model is therefore taken either from the **shared
engine source** (`src/sql/engine/expr/`, which both modes run: marked *source*) or from the **Oracle-mode SQL
reference** of `oceanbase-doc` (marked *doc*). Nothing is taken from Oracle Database itself without saying so.

| Construct | Model | From |
|---|---|---|
| `''` is NULL; `\|\|` with NULL as `''`; `CONCAT` | `ora_isnull`, `ora_concat` in `OceanBase.v` | source (`is_null_oracle`, `ob_expr_concat.cpp`) |
| `DECODE`, `NVL`, `NVL2`, `MINUS` | functions `decode`, `nvl`, `nvl2`; `SQ_Set Except` | doc; `decode` NULL = NULL is true (doc) |
| Division by zero, `MOD(x, 0)`, invalid number | `ORA-01476` error, `x`, `ORA-01722` error | source |
| Date arithmetic (`date ± n`, `date - date`) | `ora_date_arith`: days as numbers | source, doc |
| `TO_CHAR`, `TO_DATE`, `TO_NUMBER` | the datetime format elements (`YYYY`, `RR`, `MON`, `MM`, `DD`, `HH24`, `MI`, `SS`, ...; default `DD-MON-RR`); `TO_CHAR` of a number ignores the format model; `TO_NUMBER` converts strictly, and drops the `,` and `$` of a format model | doc |
| `LISTAGG ... WITHIN GROUP` | `listagg`, `listagg_sep` (NULLs ignored) | doc |
| `DUAL` | a one-row table, as in the MySQL mode | doc |
| `CONNECT BY`, `START WITH`, `PRIOR`, `LEVEL` | derived form `connect_by` (`SqlFullSyntax.v`): a recursive CTE whose anchor is the `START WITH` rows at level 1 and whose recursive step joins a row whose `PRIOR` columns match; `test Test_OracleForms.hierarchy` | doc |
| `ROWNUM <= n` | derived form `rownum_le`: `LIMIT n` with no order (any `n` rows: `limit_any` in the runner) | doc |
| `PIVOT (agg (v) FOR k IN (k1 AS a1, ...))` | derived form `pivot`: `agg (CASE WHEN k = ki THEN v END)` grouped by the other columns | doc |
| `UNPIVOT (v FOR k IN (c1 AS 'k1', ...))` | derived form `unpivot`: a `UNION ALL` of one `SELECT` per column, `WHERE ci IS NOT NULL` (the default `EXCLUDE NULLS`) | doc |
| `OFFSET ... FETCH FIRST ... ROWS ONLY \| WITH TIES` | `order_limit` and the ties of `F_Fetch_Ties` | doc |
| `LATERAL`, `CROSS APPLY`, `OUTER APPLY` | `Fr_Join` with `lateral` | doc (since 4.3.1) |
| Analytic functions, `ROWS`/`RANGE` frames | the windows of `SqlFull.v` | doc |
| `ROLLUP`, `CUBE`, `GROUPING SETS`, `GROUPING()` | the grouping sets of `SqlFull.v` | doc |

Excluded, with the reason:

- `(+)` outer-join markers: an older notation of `LEFT`/`RIGHT JOIN`, which the translator would rewrite; a
  `WHERE` with `(+)` on both sides of an `OR` is rejected by the engine, a rule the model does not need.
- `ROWID`: a physical address; its value is not determined by the query.
- `SAMPLE`: random (the result is any sub-bag of the rows, like `TABLESAMPLE`): not a function of the database.
- `MODEL` clause: not supported by OceanBase (absent from the Oracle-mode SQL reference).
- `KEEP (DENSE_RANK FIRST ORDER BY k)`: expressible as the aggregate over the rows whose `k` is the minimum of
  the group (a correlated subquery); not a separate construct of the model.
- `CONNECT BY NOCYCLE`, `CONNECT_BY_ROOT`, `SYS_CONNECT_BY_PATH`, `ORDER SIBLINGS BY`: not modelled. A cyclic
  hierarchy without `NOCYCLE` is an error (`ORA-01436`); the model stops at `rec_fuel` instead.

## Sources and how they were checked

For PostgreSQL, the manual. For MySQL, the 8.0/8.4 reference manual
([SQL modes](https://dev.mysql.com/doc/refman/8.0/en/sql-mode.html): in a `SELECT`,
division by zero is NULL). For SQLite,
[Datatypes In SQLite](https://www.sqlite.org/datatype3.html) (the order of storage classes,
affinity and its role in comparisons).

**OceanBase** is open source, and its behaviour is established from its code, not from
guesses. Two repositories were read:
[`oceanbase/oceanbase`](https://github.com/oceanbase/oceanbase) at `d375c6d` (11 November 2026) and
[`oceanbase/oceanbase-doc`](https://github.com/oceanbase/oceanbase-doc) at `2a5ae3a` (19 December 2025).
The online documentation site is not reachable from the development environment, so the
Markdown sources of the documentation were read instead.

- *Grammar of the MySQL mode*, `src/sql/parser/sql_parser_mysql_mode.y`: `set_type` has
  `UNION [ALL | DISTINCT]`, `INTERSECT`, `EXCEPT`, `MINUS` and no `ALL` for the last three;
  `LATERAL table_subquery`; `FULL [OUTER] JOIN`; `win_rows_or_range` is `ROWS | RANGE` (there is
  no `GROUPS`); there is no `FILTER (WHERE ...)`; `NULLS FIRST/LAST` is only in
  `order_by_opt_null`, used by `ARRAY_AGG`; `ROLLUP`, `CUBE`, `GROUPING SETS`, `WITH RECURSIVE`.
- *Defaults*: `src/share/system_variable/ob_system_variable_init.json` gives `collation_server`
  45, that is `utf8mb4_general_ci` (`CS_TYPE_UTF8MB4_GENERAL_CI = 45` in `ob_charset.h`), and
  `sql_mode` 281018368, which `deps/oblib/src/common/sql_mode/ob_sql_mode.h` decodes as
  `STRICT_ALL_TABLES | NO_ZERO_IN_DATE | NO_AUTO_CREATE_USER`: neither `ONLY_FULL_GROUP_BY` nor
  `PIPES_AS_CONCAT` nor `ERROR_FOR_DIVISION_BY_ZERO`.
- *Engine (shared by the two modes)*, `src/sql/engine/expr/`: `ObObj::is_null_oracle`
  (`deps/oblib/src/common/object/ob_object.h`: NULL, or a character value of length 0);
  `ob_expr_concat.cpp` (in Oracle mode a NULL operand is an empty string, and the result is NULL
  only if both are); `ob_expr_mod.cpp` (`MOD(x, 0)` is `x` in Oracle mode, NULL in MySQL mode);
  `ob_expr_div.cpp` (division by zero is an error in Oracle mode); `ob_expr_least.cpp`
  (`calc_mysql` and `calc_oracle` both return NULL as soon as an argument is NULL);
  `ob_expr_substr.cpp` (in Oracle mode a start of 0 is 1).
- *Expected results*, `tools/deploy/mysql_test` (433 result files recorded from OceanBase in
  MySQL mode): see the conformance section below.
- *Documentation* (`oceanbase-doc`, `en-US/700.reference/500.sql-reference`), for the Oracle
  mode: set operators (`UNION [ALL] | MINUS | INTERSECT`), `OFFSET ... FETCH`, `LISTAGG`,
  windowing clause `{ROWS | RANGE}`, `LATERAL` derived tables (release 4.3.1), an
  `ORDER BY ... NULLS LAST` example, NULLs sort last in ascending order.

**The parser of the Oracle mode is not in the open-source repository** (nor are expected
results for the Oracle mode). What is said about the Oracle mode therefore rests on its
documentation, and on the code of the engine, which the two modes share. Two Oracle-mode
points are taken from Oracle, and not checked: `LIKE` has no default escape character, and
`GROUPS` frames, `FILTER` and `INTERSECT ALL` are rejected (they are absent from the grammar
in the documentation).

## Conformance with the results recorded by OceanBase (MySQL mode)

`tools/spec/sql2coq.py` replays the statements of the test scripts of OceanBase together with
the results which OceanBase recorded, translates the `SELECT` statements which are in the
fragment of `SqlFull.v` to Coq, and `tools/spec/run.sh` checks that the formal semantics of a
dialect gives the same results. A statement which is not in the fragment is skipped, and the
tables which it modifies are marked unreliable, so that a skipped statement never makes a case
wrong. A script whose data come from a loop, a procedure or a transaction is skipped as a
whole, because the statements which its loop runs are not in the result file.

```
tools/spec/run.sh /path/to/oceanbase OceanBaseMySQL
```

The generated Coq files contain data from the test suite of OceanBase: they are written to
`src/testing/spec/`, which is not tracked.

## What the value-level models do not do

- Integers are unbounded and non-integer numbers are exact rationals: overflows, the
  ranges of the types and floating-point rounding are not modelled.
- SQLite affinity: the conversions which SQLite applies when a column is compared with
  a literal are not modelled (a literal is compared with a column as with any value).
- Runtime errors (a division by zero in PostgreSQL, an invalid conversion in Oracle) are
  NULL, as everywhere in this development (open issue I3).
- A function which a dialect does not have is NULL, and a predicate which it does not
  have is UNKNOWN; the acceptance check does not look at names yet.

## Plan

1. (done) The engine-level framework (`dialect`) and its tests.
2. (done) The value-level dialects: PostgreSQL, MySQL, SQLite, OceanBase (two modes), with
   the same query run under each (`vsem`, `TD`, `to_dialect`).
3. The acceptance rules: functions and aggregates by name, `ONLY_FULL_GROUP_BY`, and the
   semantics of bare columns (SQLite).
4. More of each dialect: dates and times, the rest of the string and numeric functions,
   regular expressions.
5. Floating-point numbers (IEEE 754) where the dialect has them.
