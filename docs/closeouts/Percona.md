# Closeout: Percona Server for MySQL 8.0.43-34

Source: `percona/percona-server` at the tag `Percona-Server-8.0.43-34` (commit `e2841f91d5430007a15e8197f579a37f669bd36c`,
2025-08-20, the revision which the server reports), compared with `mysql/mysql-server` at `mysql-8.0.43` (commit
`2d6d5e10436a8f2b58d37af737c2a3e45855d0b7`, 2025-07-09), on 2026-12-18. Server: Docker image
`percona/percona-server:8.0.43` (`version()` = `8.0.43-34`), next to `mysql:8.0.43` and `mysql:8.4.7`; the probes and
their recorded outputs are in [`tools/spec/probes/percona-8.0.43/`](../../tools/spec/probes/percona-8.0.43/).
Documentation: `percona/psmysql-docs`, branch `8.0` at `db10cc6` (archived in the project's `dialect-docs/`).

## The diff of the SQL layer

`diff -rq` of `sql/`, `sql-common/`, `strings/` and `include/`: 257 files of `sql/` differ and 23 exist only in Percona;
3 of `sql-common/`, 2 of `strings/`, 46 of `include/`. Classification:

| Change | Files | Effect on the result of a `SELECT` | Model |
|---|---|---|---|
| Table function `PERCONA_SEQUENCE_TABLE (n)` (and its deprecated name `SEQUENCE_TABLE`) | `sql/table_function.cc` (`Table_function_sequence`), `sql/sql_yacc.yy`, `sql/lex.h`, `sql/parse_tree_nodes.*`, `sql/sys_vars.cc` (`tf_sequence_table_max_upper_bound`, default 1048576) | new rows: `0 .. n - 1` in a column `value` of type `BIGINT UNSIGNED` | modelled: `ps_sequence_table` in `Percona.v`, tests in `Test_Percona.v` |
| Reserved words `PERCONA_SEQUENCE_TABLE` and `CLUSTERING` | `sql/lex.h`, `sql/sql_yacc.yy` | `SELECT 1 AS clustering` is error 1064 (MySQL accepts it) | lexical: decided before the model (`model-check.txt`) |
| Non-reserved keywords `SEQUENCE_TABLE`, `EFFECTIVE`, `COMPRESSION_DICTIONARY`, `*_STATISTICS` | `sql/lex.h`, `sql/sql_yacc.yy` | none: they remain identifiers (probes `kw_*`, `seq_old_as_ident`) | nothing to model |
| Administration statements: `SHOW USER_STATISTICS` and the other statistics, `SHOW EFFECTIVE GRANTS`, compression dictionaries, `CLUSTERING` keys, `LOCK TABLES FOR BACKUP`, `START TRANSACTION WITH CONSISTENT SNAPSHOT FROM SESSION` | `sql/sql_yacc.yy`, `sql/sql_show.cc`, `sql/sql_parse.cc`, `sql/sql_zip_dict.cc`, `sql/userstat.cc`, `sql/dd/**`, `sql/auth/**` | none (not queries) | excluded: outside the query language |
| Plans: clustering keys as covering, the choice between equal-cost range scans, the `favor_range_scan` switch | `sql/sql_select.cc`, `sql/sql_optimizer.cc`, `sql/sql_planner.cc`, `sql/range_optimizer/**`, `sql/iterators/**` | which index is read, not which rows | nothing to model |
| Semi-join pull-out of a table function (`Table_function::fix_after_pullout`), iteration fixes of `sql_resolver.cc` | `sql/sql_resolver.cc`, `sql/table_function.cc` | crash fixes; the rows are MySQL's | nothing to model |
| Instrumentation and logs: slow log, `query_plan_flags`, row counters, `DEBUG_SYNC` points | `sql/filesort.cc`, `sql/query_result.cc`, `sql/log.cc`, `sql/sql_class.*`, `sql/mysqld.cc`, `sql/item_func.cc` | none | nothing to model |
| `SELECT ... INTO OUTFILE` to a named pipe or a socket | `sql/query_result.cc` | where the rows go | excluded: no result semantics (as in MySQL) |
| Encryption of temporary files and of the binary log; thread pool; replication; storage-engine hooks | `sql/binlog*.cc`, `sql/threadpool*`, `sql/rpl_*`, `sql/handler.*`, `sql/mf_iocache.cc`, `sql/sql_tmp_table.cc` (compressed columns are never compressed in a temporary table) | none | nothing to model |
| `SHOW TABLES` hides the compression-dictionary tables | `sql/item_func.cc` (`Item_func_can_access_table`) | the rows of `INFORMATION_SCHEMA` | excluded: system tables are outside the model |
| Scanner of the pre-9.0.0 UCA collations (`utf8mb4_unicode_ci`, ...) on an ill-formed byte sequence: a weight `0xFFFF` instead of the end of the string | `strings/ctype-uca.cc` (`uca_scanner_any::next`) | none reachable: a conversion of an ill-formed string to `utf8mb4` is NULL with warning 1300 on both servers (probes `uca_illformed*`) | nothing to model (the strings of the model are well formed) |
| `assert`s, `NUL` termination of `String::copy` | `strings/ctype-utf8.cc`, `sql-common/sql_string.cc` | none | nothing to model |
| Client library: `client.cc`, `net_serv.cc` | `sql-common/` | none | nothing to model |

## Functions

`sql/item_create.cc` is the same file in both trees, and so are `item_strfunc.cc`, `item_sum.cc`, `item_timefunc.cc`,
`item_cmpfunc.cc`, `item_json_func.cc`, `item_regexp_func.cc`, `item_subselect.cc` and `sql_executor.cc`: Percona
8.0.43-34 has exactly MySQL 8.0.43's built-in functions, and the catalogue of the dialect is
[MySQL.md](MySQL.md). Percona's own functions (`fnv1a_64`, `fnv_64`, `murmur_hash`, the data-masking functions) are
loadable components or plugins: the default server does not load them (`mysql.func` is empty, a call is error 1305;
probes `udf_*`). They are excluded with the other loadable functions.

## MySQL 8.0.43 against MySQL 8.4

The 97 probes give the same output on MySQL 8.0.43 and MySQL 8.4.7 except `version()`. The constructs of the
version table (`Versions.v`) were all introduced by 8.0.31, so `MySQL8_0_43` and `Percona8_0_43` accept what the
records accept (`mysql80_43_supports`, `percona80_43_supports`).

## Conformance of the model on the recorded outputs

`record_result.sh` writes the probes and the outputs of Percona 8.0.43-34 as a result file; `sql2coq.py --dialect
Percona` translates 56 of its 71 queries, and the model differs on 4 ([model-check.txt](../../tools/spec/probes/percona-8.0.43/model-check.txt)):

| Query | Server | Model | Cause |
|---|---|---|---|
| `SELECT * FROM PERCONA_SEQUENCE_TABLE((SELECT 2)) AS s` | error 1210 | rows 0, 1 | the rejection of a subquery argument is syntactic (`do_init_args`); not modelled |
| `SELECT 1 AS percona_sequence_table`, `SELECT 1 AS clustering` | error 1064 | `1` | reserved words: lexical |
| `SELECT any_value(b), count(*) FROM t GROUP BY a ORDER BY a` | `z,1 / x,1 / y,2` | `z,1 / x,1 / Y,2` | which value of the group `ANY_VALUE` takes is unspecified (MySQL 8.4 Reference Manual 14.23, 14.19.3): the server takes the row it reads first (`y`, inserted before `Y`), the model the first row of the group in its own order of the table, a bag that keeps no insertion order. Both are values of the group |

These probes also found three differences of the MySQL record (on MySQL 8.0.43 and 8.4.7 too), fixed on
2026-12-18 (and checked again on MySQL 8.4.13, MariaDB 13.0.2 and TiDB v8.5.8):

- `SELECT 1 MINUS SELECT 2` is error 1064 on the server; the translator read `MINUS` as `EXCEPT` in every dialect
  and the model gave `[1]`. `sql2coq.py` now reads `MINUS` as a set operator only for OceanBase and PolarDB-X
  (`MINUS_DIALECTS`); elsewhere it is an identifier, as on the server, and the query is not translated (a syntax
  error, "trailing").
- `SELECT any_value(b), count(*) FROM t GROUP BY a` gave NULL for every group: the record had no aggregate
  `any_value`. It now has one, the value of the first row of the group (`my_aggregate_table`, `MySQL.v`; not in
  MariaDB, which has no `ANY_VALUE`). The remaining difference is the row taken, above.
- `SELECT CAST('3.7' AS SIGNED)` gave `4` before `my_z_arg` read the integer prefix of a string (PR #94); the
  cast now also clamps an out-of-range prefix as the server does (`my_str_int`: `CAST('99999999999999999999' AS
  SIGNED)` is -1) and skips tabs. `testing/Test_CastAnyValue.v` has the server values.
