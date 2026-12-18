# Open issues

GitHub Issues are not enabled on this repository, so this file records the
**design and direction questions that need discussion**. Implementation-level
defects (NULL handling in aggregates, string comparison, the join order of
`SqlExt`, ...) have been fixed directly and are listed in
`docs/SQL_COVERAGE.md`; they are not repeated here.

Each entry gives the current state, why it cannot simply be changed, and the
options.

---

## I1. Two deviations from SQL in the core semantics of `Sql.v`

**Status: `IN` is fixed (and compared by position since A7, TODO 6.1); the empty-table aggregate is documented, not
changed in `Sql.v` (A4 in `docs/SQL_COVERAGE.md`).** `SqlFull.v` returns the one row of SQL, and is the reference
semantics (option 2 below); the theorems which relate the two (`sql_full_agree3`) cover the grouped blocks with at
least one grouping term.

- **Fixed**: `(a, b) [NOT] IN (subquery)` is now compared component-wise
  (`in_match` in `src/logic/Formula.v`): the result is the conjunction of the
  comparisons of the components, each of them being UNKNOWN when one of its two
  values is NULL. A component which definitely differs makes the row
  comparison FALSE. The single-column case is unchanged. The proofs of
  `SqlAlgebra.v` only needed their congruence step updated (`in_match_eq`).
  Checked by `old_row_not_in` and `old_row_in_unknown` in
  `src/testing/Test_Audit.v`.
- **Open**: an aggregate query without `GROUP BY` returns no row on an empty
  table; SQL returns one (`SELECT count(*) FROM empty` is `0`). `make_groups`
  partitions the input rows, so an empty input has no group.

**Why the second one is still open**: the natural fix is to make `make_groups`
return one empty group for `Group_By nil` on an empty input. An experiment
shows that this breaks, besides the congruence lemma `make_groups_eq` (easily
repaired), the well-sortedness proof of `Sql.v` and about ten proofs of
`SqlAlgebra.v` which unfold `make_groups` (16 uses). It also changes the
derived operator `delta` (DISTINCT, defined by grouping on all the attributes)
when the sort is empty, and `SELECT *` with an empty group needs a defined
sort: the algebra translates it to a projection on `sql_sort`, while the
evaluator of `Sql.v` returns the empty tuple.

**Options**:
1. Make the change and redo the affected proofs, giving `SELECT *` over an
   empty group the sort of the query (most work, strongest result).
2. Keep `Sql.v` as "the proven fragment" (it agrees with SQL when the
   input of an aggregate query is not empty), and take `SqlFull.v` as the
   reference semantics (see I2).
3. Add the hypothesis "the input of an aggregate query without `GROUP BY`
   is not empty" to the equivalence theorem.

## I2. No theorem relates `SqlFull.v` to the existing results

**Status: resolved (TODO 6.1).** `src/data/sql/SqlRelate.v`, `SqlRelateSelect.v`, `SqlRelateAlg.v`: the queries of
`Sql.v` (tables, set operations, selections, grouped blocks, subqueries in formulas) translate to `SqlFull.v` with
the same bag (`sql_full_agree3`), which is also the bag of the relational algebra (`sql_full_alg3`). Not done, and
not planned: an algebra for outer joins, ordering and windows; merging `SqlExt.v` into `SqlFull.v`.

**Former state**: `SqlFull.v` is a new syntax and executable semantics. Its
correctness currently rests on about 130 examples checked by computation
(`Test_SqlFull.v`, `Test_Audit.v`) and on the properties of
`SqlFullFacts.v`. Its relation to `Sql.v` and to the relational algebra is
**not proven**.

**Directions to decide**:
- Whether to prove an embedding theorem: a query of `Sql.v`, translated to
  `SqlFull`, has the same semantics (excluding the two deviations of I1, and
  dealing with bags vs. lists and with `N_join_bag` vs. the cross product).
- Whether to extend the algebra (`SqlAlgebra.v` / `SqlAlgebraExt.v`) to outer
  joins, DISTINCT, ordering and windows, and to prove a translation from
  `SqlFull` correct. This is the natural extension of the main theorem of the
  paper, but it is a large amount of work, and the set of constructs to cover
  has to be chosen first.
- `SqlExt.v` (the JOIN extension) overlaps with `SqlFull.v`: merge them, keep
  one, or make `SqlExt` a subset of `SqlFull`?

## I3. Runtime errors are modelled by NULL

**Status: resolved (TODO 1.1).** A failure is a value (`Value_Err`, dialect fields `is_error`,
`error`); functions propagate it (lazily for `COALESCE`, `IF`, `NVL2`, ...: only their first
argument); `scond_raises` says whether a condition fails (a connective fails only if the other
operand does not decide the result, since SQL leaves the order of evaluation unspecified); every
operation which drops rows keeps the failed ones (`keep_errors`, `err_row`), so a failure is never
lost; `eval_query_result` returns `QR_Error` or `QR_Rows`. Errors produced: division and modulo by
zero and invalid casts in PostgreSQL; division by zero and `ORA-01722` (invalid number, also in
comparisons) in Oracle mode; a scalar subquery with several rows (but SQLite takes the first row);
a recursion which does not terminate within `rec_fuel`. Integer overflow comes with TODO 1.2.3.
The kind of an error is kept in the value but not compared with the engine's message.

**Former state**: the semantics was a total function. Division by zero, an
invalid cast, and a scalar subquery returning several rows are runtime errors
in SQL; here they all yielded NULL.

**Problem**: this differs from most database systems (a query that fails is
given a result).

**Options**: (a) keep this and state it in the theorems; (b) make evaluation
return an `option` / error monad, with error propagation in every definition
and proof; (c) define a separate static or dynamic "does not fail" predicate,
and state the theorems for the queries which satisfy it.

## I4. Named tuples vs. the positional semantics of SQL

**Status: resolved as decided in I10 (TODO 6.3).** The tuples stay named; the front end names the columns by
position (`src/data/sql/SqlPositional.v`, `src/data/dialects/Positional.v`), and `eval_rename`
(`src/data/sql/SqlRename.v`) proves that the evaluation does not depend on the names.

**Former state**: a tuple is a finite map from attribute names to values.
Consequently:
- set operations require the same attribute names on both sides (SQL matches
  columns by position);
- a result cannot have two columns with the same name, and a self-join needs
  an explicit renaming;
- attributes with the same name in a `FROM` clause are merged silently (A6 in
  `SQL_COVERAGE.md`).

**To decide**: introduce a positional or qualified column model (this affects
`Tuple.Rcd` and every proof above it), or keep the named model and provide a
front end which normalises real SQL into the "pairwise distinct attributes"
form, together with a statement of its correctness.

## I5. No static typing, no well-formedness check

**Status: resolved (TODO 6.2).** Well-formedness (`SqlWellFormed.v`), the sorts of the results (`SqlSorts.v`),
scoping (`SqlScoping.v`, `SqlScopeQuery.v`) and static types per dialect (`Typing.v`, `TypeOf.v`). The block of an
aggregate is the innermost block which binds one of its columns, in `SqlFull.v` and, since A8, in `Sql.v`.

**Former state**: queries have no type system. A comparison between values
of different types is UNKNOWN, arithmetic over a non-number is NULL, and a
non-grouped column in the `SELECT` of a grouped query takes its value from the
first row of the group. NULLs are typed (`Value_Z None` and
`Value_string None` are different values); they are currently normalised to
the type of the attribute when a tuple is built.

**To decide**: whether to define type checking and well-formedness (as
`WellFormed.v` does for the former language), and to restrict the correctness
statements to well-formed queries. The rule which says to which query block an
aggregate belongs is currently syntactic (the block which binds one of its
columns), and differs from the `find_eval_env` of the former code; it should be
settled by the same definition.

## I6. Dialect-dependent choices are hard-wired

**Status: the dialects are modelled and checked against real engines; some features remain.**
PostgreSQL, MySQL, MariaDB, TiDB, Percona Server, PolarDB, SQLite and OceanBase (MySQL and Oracle modes) are
instances of the record
`vsem` (`src/data/dialects/`). Their behaviour is established from the documentation, from the
source code of OceanBase, and from results recorded by real engines (`docs/DIALECTS.md`,
`docs/CONFORMANCE.md`). At the time of this issue: 545 OceanBase queries (7 known deviations), and 9600
`random/expr` queries of sqllogictest per dialect with no failure. Now (`docs/CONFORMANCE_SUMMARY.md`): the test
suites of OceanBase (773 queries, none failing), PostgreSQL (513, 1 failing), MariaDB (394, 2), TiDB (2061, 17)
and MySQL (1308, 81); the failures left are listed and explained in `docs/CONFORMANCE.md` and TODO 8.9.

Since then: the decimal scale (TODO 1.2.1), floating-point numbers and integer ranges (1.2.2, 1.2.3), dates and
times, JSON, regular expressions (1.5, 1.6, 2.4), `ORDER BY` inside aggregates (2.6, `E_AggX`) and the functional
dependencies of declared keys (`group_covered`, 6.2) are modelled. Still open: the value of a bare column in SQLite
(an arbitrary row of the group, TODO 3.10), and Oracle mode has no recorded results of an engine.

Former list of what was open:
- **Decimal scale**: a decimal keeps the number of decimals of its literal (`length(0.00)` is 4).
  `Value_Q` is a rational and forgets it; a value which carries its scale would also fix the
  display of `4/3` and the type of `sum` and `avg`.
- **Acceptance of a query**: the constructs and the names of functions, predicates and aggregates are
  checked (`accepted_by`). A bare column (neither grouped nor aggregated, in a block with
  aggregates or `GROUP BY`) is the feature `F_Bare_Column`: rejected by PostgreSQL, MySQL
  (default `ONLY_FULL_GROUP_BY`) and Oracle mode, accepted by SQLite and OceanBase MySQL mode. The check is
  syntactic: functional dependencies (keys) are not modelled, so a query which groups by a
  primary key and selects other columns is rejected although PostgreSQL and MySQL accept it;
  subqueries are not inspected; the value of a bare column in SQLite (an arbitrary row, or the
  row of the `min`/`max`) is still not modelled.
- **Constructs of the dialects which `SqlFull` does not have**:
  `ORDER BY` inside `string_agg`.
- **Oracle mode** is checked against the documentation and the shared engine code, because the
  open-source repository of OceanBase has neither its parser nor recorded results for it.
- Dates and times, floating-point numbers, integer ranges, regular expressions, JSON.

## I7. SQL features which are not covered

**Status: every item of this list is done** (the last ones by TODO 1.3 collations, 1.5 dates and times, 1.2.2
floating point, 2.6 ordered-set aggregates and `ORDER BY` inside aggregates).

In the expected order of difficulty; priorities are to be decided:
- (done) recursive CTEs: `SQ_WithRec` iterates the step on the working table (`UNION ALL` appends, `UNION` keeps only new rows and stops on a fixpoint); the number of steps is bounded by `rec_fuel` (1000, as MySQL's `cte_max_recursion_depth`), so a non-terminating recursion returns the rows of the first 1000 steps instead of an error; mutual and multiple recursion are not modelled;
- (done) `GROUPING SETS` / `ROLLUP` / `CUBE` / `GROUPING()`: grouping expressions that a set does not group read as NULL;
- (done) `FETCH FIRST n [PERCENT] ROWS ONLY | WITH TIES` (`SQ_Fetch`): `WITH TIES` is accepted by PostgreSQL and Oracle mode, `PERCENT` (rounded up, computed before the offset) by Oracle mode only;
- (done) `RANGE` window frames with integer offsets (`Frame_Range`): single numeric ORDER BY key, descending order mirrored, NULL keys are peers of each other only; decimal offsets, `INTERVAL` offsets and frame exclusion are not covered;
- date/time types, floating-point numbers, collations;
- ordered-set aggregates (`percentile_cont`, ...), aggregates with several
  arguments, `ORDER BY` inside `string_agg`.

## I8. Build and repository maintenance

**Status: resolved.**

- Resolved: `make` at the top level now generates `src/Makefile` from
  `src/_CoqProject`; the generated `src/CoqMakeFile*` are no longer tracked.
- Resolved: the opam file requires Coq 8.15, as the README says.
- Resolved: a GitHub Actions workflow builds the library and checks the
  examples on every push to `main` and on every pull request.
- Resolved (TODO 6.5): `fresh_attr_is_fresh` is proved and `src/data/proof_of_concept/FreshAttr.v` is in
  `_CoqProject`. The only `Admitted` left is in a scratch file kept out of the build (`src/testing/legacy/`).

## D1. Scope of further engines (TODO 4.11): decision needed from the maintainers

Status: **decided** (by the maintainer's standing instruction to follow the recommendations without further questions): DuckDB first, then CockroachDB; ClickHouse, Snowflake and BigQuery stay out of scope; Oracle Database and SQL Server are deferred. Tracked as TODO 8.7.

| Engine | Source open? | Distance from the current dialects | Cost of a dialect | Recommendation |
|---|---|---|---|---|
| DuckDB | yes (MIT) | PostgreSQL-like grammar; its own types (`LIST`, `STRUCT`, `MAP`), `QUALIFY`, `GROUP BY ALL`, `ASOF` joins, lambdas | medium: a `vsem` derived from PostgreSQL, plus nested types | **add first**: open source, active test suite in sqllogictest format, which `slt2coq.py` already reads |
| CockroachDB | yes (source available) | PostgreSQL wire and grammar, serializable-only, its own `INT` = 8 bytes and decimal rules | small: PostgreSQL with type differences | add second (logic tests are sqllogictest-like) |
| ClickHouse | yes (Apache 2) | far: no three-valued logic by default (`join_use_nulls`), `Nullable` types, array functions, `FINAL` | large | exclude for now: its default NULL handling departs from the standard core of the model |
| Oracle Database | no | the OceanBase Oracle mode covers its documented `SELECT` | medium, from documentation only | defer: the Oracle mode is the documented subset; a separate dialect adds no source evidence |
| SQL Server | no | `TOP`, `CROSS/OUTER APPLY` (already modelled), `+` on strings, collations by default case-insensitive | medium, documentation only | defer |
| Snowflake, BigQuery | no (services) | `QUALIFY`, semi-structured types, `SAFE_` functions; results not reproducible locally | large, documentation only | exclude: no engine to validate against (Phase 5 needs one) |

Questions for the maintainers: (1) agree to DuckDB then CockroachDB as the next dialects? (2) keep ClickHouse,
Snowflake and BigQuery out of scope? (3) is Oracle Database / SQL Server worth a documentation-only dialect?

## I9. Completeness ledger

**Status: open.** The goal is a formal semantics of queries with no gap, for PostgreSQL, MySQL,
SQLite, OceanBase (two modes), MariaDB, TiDB, Percona Server and PolarDB. This ledger lists each
known gap and its status; it is updated by every pull request which touches one of them.

| # | Gap | Status |
|---|---|---|
| 1 | Aggregate home block, correlated subqueries | resolved (PR #7) |
| 2 | Names of functions, predicates and aggregates are checked per dialect | resolved (PR #7); arities of functions checked, unknown functions are errors (TODO 2.10) |
| 3 | `GROUPING SETS`, `ROLLUP`, `CUBE`, `GROUPING()`, `ORDER BY` under grouping sets | resolved (PR #8, tests of `ORDER BY` added later) |
| 4 | `WITH RECURSIVE` | resolved, bounded by `rec_fuel` (PR #9); mutual recursion not modelled |
| 5 | Bare columns (`ONLY_FULL_GROUP_BY`) | resolved for acceptance (PR #10); the value of a bare column in SQLite/MariaDB/OceanBase is not modelled; no functional dependencies |
| 6 | `RANGE` frames with integer offsets | resolved (PR #10); decimal and interval offsets, frame exclusion open |
| 7 | `FETCH FIRST ... WITH TIES`, `PERCENT` | resolved (PR #11) |
| 8 | MariaDB, TiDB, Percona, PolarDB: constructs, default collation, `sql_mode` | resolved for the constructs of `SqlFull` (PR #12); their functions beyond those of MySQL, and MariaDB's Oracle mode, open |
| 9 | `PERCENT_RANK`, `CUME_DIST` | resolved (rational values) |
| 10 | Decimal scale (`length(0.00)`, `4/3 = 1.333333333` in OceanBase) | resolved (TODO 1.2.1) |
| 11 | Floating-point numbers (IEEE rounding, `NaN`, `Infinity`, `-0`) | resolved (TODO 1.2.2); `BINARY_DOUBLE` of Oracle mode, `extra_float_digits` other than 1 and `REAL_AS_FLOAT` open |
| 12 | Dates, times, timestamps, intervals, time zones | resolved except time zones other than UTC (TODO 1.5) |
| 13 | Integer ranges, overflow, `BIGINT UNSIGNED` | resolved (TODO 1.2.3) |
| 14 | Runtime errors (division by zero in PostgreSQL, invalid casts) are NULL here (I3) | resolved (TODO 1.1) |
| 15 | Regular expressions (`~`, `REGEXP`, `REGEXP_LIKE`, `REGEXP_REPLACE`) | resolved (TODO 2.4, `docs/functions/regex.md`); groups of PostgreSQL's equal-length alternatives, `regexp_match(es)` (arrays), the `x` flag open |
| 16 | JSON and arrays | JSON resolved for the core functions (TODO 1.6); arrays open |
| 17 | Collations beyond case folding and padding (accent folding, `utf8mb4_unicode_ci`, locale collations of PostgreSQL) | resolved for the MySQL family and SQLite (TODO 1.3); unresolved: `uca1400` tables (not in MariaDB's source), PostgreSQL ICU/libc collations, column-level collations |
| 18 | `ORDER BY` and separator inside `group_concat` / `string_agg` / `listagg` (`E_AggX`; aggregates `group_concat_sep`, `string_agg_sep`, `listagg_sep`) | resolved |
| 18b | Ordered-set aggregates (`percentile_cont`, `percentile_disc`, `mode`), other multi-argument aggregates | open |
| 19 | `DISTINCT ON` (derived form `distinct_on`, by `ROW_NUMBER`), `NATURAL` join (derived form `from_natural_join`, existing) | resolved as derived forms |
| 19b | `USING` joins, table functions (`generate_series`), `TABLE` as a statement | `USING`/`NATURAL` resolved (TODO 3.2, translator); table functions resolved (TODO 3.4, `Fr_Fun`); `TABLE t` is a derived form |
| 20 | SQLite: bare column in an aggregate query with `min` / `max` | open |
| 21 | `ROW` values and row comparison with more than one column outside `IN` | open |
| 22 | Static typing and well-formedness of queries (I5) | open |
| 23 | Mathematical functions: correct rounding, `numeric` scales of PostgreSQL, bit operators | resolved (TODO 2.1, `docs/functions/math.md`); `rand()`/`random()` without seed excluded (nondeterministic) |
| 24 | String functions of each dialect | resolved (TODO 2.2, `docs/functions/strings.md`); Unicode case folding (`upper`, `lower`, `ILIKE` beyond ASCII) open: needs generated case-mapping tables |

## I10 — Scope of TODO 6.3 (positional semantics) — RESOLVED

TODO 6.3 asks to migrate the tuples of `SqlFull.v` to positions and keep a named view for the old lemmas. What exists
(`src/data/sql/SqlPositional.v`) is the converse: a positional semantics of a smaller language (tables, selections,
`SELECT *` over products, `UNION ALL`) compiled to the named semantics, with the theorem that the compiled rows read by
position are the positional rows (`positional_rows`). A real migration changes the tuple type of `SqlFull.v`
(`Tuple.Rcd` has sets of labels, which cannot hold two columns of one name), so that every definition and proof
built on it (congruence, sorts, scoping, refinement, the relation to `Sql.v`) has to be redone. Question for the
maintainers: is the compiled positional view an acceptable resolution, should it be extended to the whole `SqlFull.v`
syntax (subqueries, grouping, joins, windows, `WITH`), or is the full migration required?

Decision (maintainer): keep the tuples of `SqlFull.v` named and prove, for the whole syntax, that the evaluation does
not depend on the names. Done in `src/data/sql/SqlRename.v` (`eval_rename`): the rows of a query renamed by an
bijection of the attributes (which preserves their types), over the renamed database, are the renamed rows of the query. The
compiled positional language of `SqlPositional.v` stays as the example of the front end's naming.

Related, for TODO 6.1: `IN (subquery)` and grouped blocks inside formulas needed two fixes of `Sql.v` (A7, A8 in
`docs/SQL_COVERAGE.md`); both are fixed and the relation covers them (`sql_full_agree3`).

## I11 — The order in which a stored table is read depends on the names of its columns — DECIDED (kept, documented)

Found by iteration 4 (`docs/ITERATIONS.md`). A stored table is a bag (`instance : relname -> bagT`), and
`eval_squery` reads its rows with `Febag.elements`, in the order of the tuples; the order of the tuples of the
instance compares the values in the order of the attributes, which is the order of their types and names. So the
same rows stored under other column names may be read in another order, and a query whose result depends on the
order of the rows (`LIMIT` without `ORDER BY`, ties of an `ORDER BY`, `string_agg` without order) may give another
result. Consequences:
- `eval_rename` needs the hypothesis that the rows of each table are related one by one in the same order
  (`Hinst`); `src/testing/Test_Rename.v` uses a table for which the two orders coincide.
- The conformance harness compares such results as bags or with the allowed results of TODO 3.10, so it is not
  affected.

Options: (a) keep it, documented (the order of an unordered table is implementation-defined in SQL as well); (b)
store tables as lists (insertion order, as the engines without a clustered key do), which changes
`instance` in `SqlFull.v` and every statement which mentions `Febag.elements`; (c) prove the bag version of
`eval_rename` for the queries whose result does not depend on the order of the stored rows.

Decision (iteration 5): option (a). Reopen if a result which depends on the stored order has to be compared with an
engine row by row.


## I12 — MySQL 8.4.13 behaviours met by SQLMRLab — OPEN (to compare with the MySQL dialect)

SQLMRLab (`github.com/FMClub/SQLMRLab`, `rocq/bridge/`) proves metamorphic relations between queries in
`SqlFull.v` with the MySQL dialect and runs them on MySQL 8.4.13: at first through ValScope's checker (its bridge),
and since 2026-11-27 through its own mutator of canonical SQL texts, which since its stage 9, part 2 (2026-11-30)
is its only one. The audits of the bridge (rounds 15 to 23, November 2026) ran some 165,000 queries of an integer
fragment against an evaluator of their own and against the server; three groups of their findings concern this
repository. The path of canonical texts met four more wrong behaviours of the server (group 4). None of them was
checked against the model here; each entry says what would have to be checked.

**1. Types of the columns of a set operation.** The bridge relies on `unify_rows` keeping the keys of values
(`unify_keeps_keys` in SQLMRLab's `rocq/bridge/Unify.v`). On the server:
- a select item `NULL` is a binary string column (result type `VAR_STRING`) once it goes through a `UNION` or a `DISTINCT` in a derived table; a
  set operation of it with an `INT` column is a `VARCHAR`, and a condition above compares the values as strings
  (`'2' > '10'`); `MAX(NULL)` and `MIN(NULL)` are strings in the same way, `SUM(NULL)` is a `DOUBLE`;
- `DATE` with `DATETIME` gives `DATETIME`, `FLOAT` with `DOUBLE` widens the `FLOAT` (`1.1` becomes
  `1.100000023841858`), `BIT` of two lengths gives the longer.
Open: does the MySQL dialect give these types to such columns, and does `unify_rows` then still keep the keys? A
conformance case per item would answer it.

**2. Grammar.** ValScope's front end (sqlglot) reads some texts otherwise than MySQL, which the bridge's audits found
by comparing the two texts on the server: the comparison operators are one level, left to right (`a = b < 1` is
`(a = b) < 1`); the upper bound of `BETWEEN` is a predicate (`a BETWEEN b AND c NOT IN (0, 1)`); a comma binds weaker
than `JOIN`, so the `ON` of `t, u JOIN v ON ...` does not see `t`; `COLLATE` binds tighter than any operator. The
translator here already reads the `BETWEEN` bound as MySQL does (`tools/spec/sql2coq.py`, the comment at the upper
bound of `BETWEEN`); the other three were not checked.

**3. Candidate engine defects.** Eight wrong results of MySQL 8.4.13, each with a script, are recorded in ValScope as
`issues/025` to `issues/032` (on its branch `feature/pipeline-dev` since 2026-11-27, from
`github.com/FMClub/ValScope` pull request 9): `!!x`
read as `!x`; a correlated `EXCEPT ALL` under `EXISTS`; `EXCEPT` / `INTERSECT` in a derived table matching a NULL with
a `NOT NULL` value (a form of ValScope's 008); a `SELECT *` operand of `INTERSECT` under `EXISTS`; a correlated `MIN`
over a left join and a further join; a constant item of a derived table on the NULL side of a left join; `IN` over a
grouped sub-query with `HAVING`; a left join whose `ON` is an `IN` over an empty sub-query. They are not in
`docs/ENGINE_BUGS.md`, whose entries need a correct result stated by a fix or by the developers: none of them was
reported upstream. Options: replay them with `tools/spec/engine_bugs/run.sh` as cases where the model's result is
the expected one, or wait for upstream reports.

**4. Later findings on SQLMRLab's path of canonical texts.** SQLMRLab tested MySQL 8.4.13 with its mutator of
canonical SQL texts, the rows of each text also computed in Rocq by its reference evaluator. The source of each finding is SQLMRLab's `doc/mysql-findings.md`, in the section named, which gives
the smallest script found. Each was tried on 8.4.13 only, none was reported upstream, and whether MySQL knows it
was not looked up.
- *A semi-join inside the inner side of a left join loses the NULL padding* (section 5, from the check of the
  reference evaluator on 2026-11-28: 39 texts). `t AS x0 LEFT JOIN (t AS x1 JOIN t AS x2 ON x1.a IN (SELECT a FROM s
  WHERE b IS NULL)) ON TRUE` over two rows of `t` returns 8 rows; the `IN` is never true, so SQL gives the two rows
  of `x0` NULL-extended. `semijoin=off` or `materialization=off` removes the difference.
- *A statement on which `mysqld` ends with SIGSEGV* (section 4, from the fuzz of canonical texts on 2026-11-27, seed
  93): `SELECT x.c1 FROM (SELECT d.c0 AS c1 FROM (SELECT b AS c0 FROM r) AS d) AS x WHERE TRUE OR x.c1 IN (SELECT
  x.c1 FROM (SELECT b AS c0 FROM r) AS e)` over a table `r` of one row. It needs the merge of derived tables
  (`NO_MERGE(x)` avoids it). A crash, not a result: no semantics is needed to call it a fault.
- *A view that drops an `ALL`* (section 7, from the comparison of the server's echo of 2,000 generated texts with
  SQLMRLab's reading on 2026-11-29). The server answers `( ( SELECT x FROM a ) EXCEPT ALL ( SELECT x FROM b ) )
  EXCEPT ( SELECT x FROM e )` right, but stores the view of it as `A except B except C`, another query, so the view
  answers otherwise. It concerns the text the server stores, not the result of the query.
- *A correlated `EXISTS` over a join, in the `ON` of a left join, duplicates the joined rows* (section 8, from the
  campaign of 2026-11-29). `SELECT COUNT(*) FROM t AS x LEFT JOIN t AS y ON EXISTS (SELECT 1 FROM s JOIN t AS z ON
  s.a = z.a WHERE x.a > -2)` on the data of the script gives 13 where SQL gives 7 (MariaDB 13.0.2 answers 7);
  `semijoin=off` or `duplicateweedout=off` removes it. It is near 032 but another failure: 032 is not removed by
  `duplicateweedout=off`.

The same file records that 030 of group 3 was met again by a relation proved over `SqlFull.v` (section 4), and a
refusal: error 1054 for a qualified grouping column named in `HAVING` when another grouping column has the same
column name (section 6), which costs tests, not results. Options for the first and the last item of group 4, which
are wrong results: replay them as the cases of group 3 would be.

## I13 — The record of MySQL 8.4 against MySQL 8.4.13, found while adding MySQL 9.4 — OPEN

The runs of `tools/spec/mysql94/` (2026-12-18) compared 8.4.13 with 9.4.0, and so showed two points where the record
`MySQL` (8.4) differs from 8.4.13 itself; `MySQL94` agrees with 9.4.0 on both (`src/testing/Test_MySQL94.v`).
- `GROUP BY ... WITH ROLLUP` over no row: 8.4.13 (and 9.0) return no row; the model gives the grand total row for every
  dialect, as 9.1 and later do (`AggregateIterator::Read` of `mysql-9.1.0`, "according to SQL standard"). Options: a
  flag of the record for 8.4, or keep the standard result and list 8.4's as a defect fixed in 9.1.
- `MOD` of decimals: `MOD(1, 1/3)` is `0.0000` on 8.4.13 (the remainder `0.000000001` displayed with the scale 4 of
  its operands); the record gives `0.000000001`. In 9.4 the operand is rounded first and the result is `0.0001`, which
  the record `MySQL_9_4` gives.

Two more, common to 8.4.13 and 9.4.0 and to both records, found by replaying the recorded probes through the harness
(`tools/spec/mysql94/to_result.py`, `tools/spec/suite_run.sh`):
- `ROUND(x, d)` of a decimal with `d` larger than the scale of `x`: `ROUND(2/3, 8)` is displayed `0.6667` (the scale
  of the result is the smaller of the two, `Item_func_round::resolve_type`); the records give `0.66670000` (9.4) and
  `0.66666667` (8.4).
- `CAST(AVG(x) AS DOUBLE)`: `0.3333333333333333` on both servers (`Item_sum_avg::val_real` divides in doubles); the
  records convert the decimal value, `0.333333333`.
