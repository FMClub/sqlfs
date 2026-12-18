# Probes of the MariaDB record on MariaDB 12.0.2

The record `src/data/dialects/MariaDB.v` is pinned to MariaDB Community Server 12.0.2, the release tested by the
ValScope paper (OSDI 2026). Every behaviour it models cites the source of the server at the tag `mariadb-12.0.2`
(commit `aab83aecdca15738d114cf5a2f223f1d12e4e6bd`), a page of the archived MariaDB manual, or a probe of this
folder, run on the Docker image `mariadb:12.0.2` (`12.0.2-MariaDB-ubu2404`, image
`sha256:607835cd628b78e2876f6a586d0ec37b296c47683b31ef750002d3d17d3d8f7a`).

| File | Content |
|---|---|
| `probes.txt` | one probe per line, `ID\|SQL`: the session (`s_`), the constructs (`c_`), the values (`v_`) and the function names (`f_`) |
| `results.txt` | the output of each probe, recorded on 2026-12-18 |
| `materialize.txt` | the cases of `src/testing/Test_Materialize.v` (common and MariaDB cases) |
| `materialize_results.txt` | their output, the same as the expected texts of the test file |
| `run.sh` | runs both files again: `docker run -d --name mdb12 -e MARIADB_ROOT_PASSWORD=pw mariadb:12.0.2`, then `run.sh mdb12` |

The tests which check the record against these results are in `src/testing/Test_MariaDB12.v`,
`src/testing/Test_Arity.v` (`range_keys`), `src/testing/Test_Versions.v` (`maria_12_0_is_record`) and
`src/testing/Test_Materialize.v`.

## What changed from the earlier record (MariaDB 13.x source at `39281811`)

- `FILTER (WHERE ...)` on aggregates is rejected (`c_filter`): MariaDB adds it in 13.2.
- The JSON operators `->` and `->>` are rejected (`c_json_arrow`): MariaDB adds them in 13.1.
- `ANY_VALUE` and `REGEXP_LIKE`, which the record took from MySQL, do not exist (`f_any_value`, `f_regexp_like`).
- A `RANGE` frame bounded by `CURRENT ROW` over an `ORDER BY` of several keys, or of none, is accepted
  (`c_range_keys`, `c_range_keys_peers`, `c_range_no_order`): `ER_RANGE_FRAME_NEEDS_SIMPLE_ORDERBY` is raised only
  where a bound has an offset. The earlier record rejected it; the source of 13.x has the same test, so this was
  an error of the record, not a difference between the versions.
- `VERSION()` is `12.0.2-MariaDB-ubu2404` (`s_version`).
- The function closeout is regenerated from the 12.0.2 source (`docs/closeouts/MariaDB.md`).

Checked and unchanged: the default session (`uca1400_ai_ci`, PAD SPACE, no `ONLY_FULL_GROUP_BY`, no
`PIPES_AS_CONCAT`, `div_precision_increment` 4, `group_concat_max_len` 1048576), the set operations with `ALL`,
`WITH TIES`, the rejected constructs (`FULL JOIN`, `LATERAL`, `GROUPS`, `NULLS LAST`, `GROUPING SETS`, `CUBE`,
`PERCENT`, frame exclusion, `IGNORE NULLS`, `FROM LAST`), the static window errors, `LPAD` with an empty padding,
the 38 decimals of `ROUND`, the decimals of the variance, `MEDIAN` and `PERCENT_RANK`, PCRE replacements, and the
temporary tables of derived tables, CTEs and set operations.

Not modelled, recorded here: `VALUES ROW(...)` and `TABLE t` are syntax errors in MariaDB (`c_values_row`,
`c_table_stmt`; `VALUES (...)` is accepted), but the translator of the harness reads them before the record is
consulted.
