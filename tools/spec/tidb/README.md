# TiDB v8.5.3: probes of the dialect record

The TiDB dialect of SQLFS (`src/data/dialects/TiDB.v`, `TiDB8_5_3` in `Versions.v`) is pinned to TiDB v8.5.3, the
release tested by the ValScope paper (OSDI 2026; the server reports the MySQL version `8.0.11`).

## Files

| File | What it is |
|---|---|
| `probes_v8.5.3.sql` | the probes, one `id\|SQL` per line, grouped: server and default session, constructs, collations, values, `DECIMAL` values of temporary tables (`mat_*`, the SQL of `tidb_cases` in `src/testing/Test_Materialize.v`), functions which the closeout lists as not modelled |
| `results_v8.5.3.txt` | the outputs of the run, one `id\|rows` per line (rows separated by `;`, columns by a space) |
| `probes_v8.5.3.result` | the same run in the format of TiDB's own recorded tests, read by `tools/spec/sql2coq.py` |
| `probe.py` | runs the probes on a server and writes both outputs |
| `check.sh` | translates `probes_v8.5.3.result` into cases of the model and prints those where the model differs |

## The run

On 2026-12-18, `docker run -d -p 4000:4000 pingcap/tidb:v8.5.3` (default configuration; `tidb_version()` reports
the git hash `dc2548aac79a712265e831cff2a3a896bc0a5a38`, the tag `v8.5.3`), then

    python3 tools/spec/tidb/probe.py --port 4000 --result tools/spec/tidb/probes_v8.5.3.result \
        tools/spec/tidb/probes_v8.5.3.sql > tools/spec/tidb/results_v8.5.3.txt

The same probes on `pingcap/tidb:v8.5.4` gave the same outputs except the version and the order of the two rows of
`c_rollup` (no `ORDER BY`), so the rows of `docs/DIALECTS.md` established on 8.5.4 hold for v8.5.3.

## How the model is checked against it

- the constructs (`c_*`): `tidb853_features` and `tidb_8_5_3_lateral` in `src/testing/Test_Versions.v`;
- the `DECIMAL` values of temporary tables (`mat_*`): `materialize_tidb` in `src/testing/Test_Materialize.v`
  (all 31 cases, now with `aggregate`, give the server's texts);
- the collations, the casts, `AVG`, `ROUND` and `version()` which the translator does not read:
  `src/testing/Test_TiDB.v`;
- the rest: `tools/spec/tidb/check.sh` (80 statements translated).

## Differences found and what was done

| Probe | Server | Model before | Now |
|---|---|---|---|
| `version` | `8.0.11-TiDB-v8.5.3` | `8.0.11-TiDB-v8.1.0` | the server's string (`SystemFuns.v`) |
| `v_cast_int` | `CAST('3.7' AS SIGNED)` is 3 (the digits of the integer part; MySQL 8.4.13 and MariaDB 12.0.2 too) | 4 (rounded) | `int_prefix` (`ValueKit.v`), used by `cast_int` and `cast_unsigned` of the MySQL family |
| `mat_avg`, `v_avg_tie` | `AVG` holds its scale only, rounded half away from zero (`3130000.0000`; MySQL 8.4.13: `3125000.0000`) | MySQL's `AVG` | TiDB's `AVG` rounds to its scale (`MySQL.v`) |
| `c_minus` | `MINUS` is a syntax error | the translator read it as `EXCEPT` | `sql2coq.py` leaves it out for MySQL, MariaDB, Percona and TiDB |

Left as they are (three cases of `check.sh`):

- `nm_wide_union`, `nm_wide_intersect`: a `DECIMAL` of more than 30 places has no key in TiDB, so `UNION` keeps its
  duplicates (3 rows) and `INTERSECT` returns its row twice; this is a defect of the engine, recorded in
  `Test_Materialize.v`, not a rule of the dialect;
- `f_translate`: `TRANSLATE` is one of the 11 functions not modelled yet (`docs/closeouts/TiDB.md`).

Not compared with the model (recorded only): the session variables (`sql_mode`, `collation_*`,
`group_concat_max_len`, `div_precision_increment`), which are the fields of `tidb_default_session`; `VALUES ROW`
(error 1051: the model has no `VALUES` statement); the functions of section 6, which the closeout classifies
(`mask_*`, `uuid_v7`, `json_sum_crc32` do not exist in v8.5.3, error 1305).
