# SQLFormalSemantics: the handbook

[Chinese](handbook.zh.md) · [Web page](../site/index.en.html) · [Slides](../slides/slides.en.html)

This handbook explains the code of SQLFormalSemantics ("sqlfs"): what each part does, how the parts connect, the
main definitions and theorems with their files, how to build, test and run the conformance suites, and what is
trusted. Every file or folder named below is a relative link into the repository, so a reader with a checkout can
click through to it.

It describes the branch `feature/pipeline-dev` at commit `9773c5f` (November 2026), the merge of pull requests
#80 and #81, which added this handbook, the web page and the slides; the code and the other documents are those of
`79e0829`. What it says about SQLMRLab follows SQLMRLab's branch `feature/pipeline-dev` at `3167ef9`. The numbers
it quotes come from files of the repository, each named where it is used. Section 15 lists what is in progress and
what will change next.

Since then the handbook has been brought up to commit `c04207c` (December 2026, the merge of pull request #87): the
code of `dd19df3`, which SQLMRLab locks at its `bed56dd`. The additions are the rounding of `DECIMAL` values by
window functions and by materialized derived tables, common table expressions and set operations (pull requests
#83 and #85), TiDB 8.5's constructs and its temporary tables by shape (#84 and #87), and the collation of `LIKE` and
`REGEXP` in the MySQL family (#86); each is described in the section it belongs to, and section 15 lists them.
SQLMRLab's version v1.0.0 (2026-12-12) locks this library at `dd19df3`; section 15 says what that means here.

## Contents

1. [What the library is](#1-what-the-library-is)
2. [Repository map](#2-repository-map)
3. [Building and checking](#3-building-and-checking)
4. [Foundations: collections, terms, three-valued logic, tuples](#4-foundations-collections-terms-three-valued-logic-tuples)
5. [The paper fragment: Sql.v and the relational algebra](#5-the-paper-fragment-sqlv-and-the-relational-algebra)
6. [SqlFull.v: the semantics of the query language](#6-sqlfullv-the-semantics-of-the-query-language)
7. [Values and the concrete instance](#7-values-and-the-concrete-instance)
8. [Dialects](#8-dialects)
9. [Theorems](#9-theorems)
10. [Tests in the build](#10-tests-in-the-build)
11. [Conformance testing against real engines](#11-conformance-testing-against-real-engines)
12. [Tools](#12-tools)
13. [The other documents](#13-the-other-documents)
14. [What is trusted](#14-what-is-trusted)
15. [State and what changes next](#15-state-and-what-changes-next)

---

## 1. What the library is

SQLFormalSemantics is a mechanised, executable formal semantics of SQL queries, written in Coq (Coq 8.15; Coq is
now called Rocq). It has three layers.

- **The paper fragment.** The original development by Véronique Benzaken and Évelyne Contejean
  ([AUTHORS](../../AUTHORS)), the companion of the CPP 2019 paper *A Coq mechanised formal semantics for realistic
  SQL queries: formally reconciling SQL and bag relational algebra* (see the [README](../../README.md)). It
  formalises `SELECT ... FROM ... WHERE ... GROUP BY ... HAVING` blocks with bag set operations, and proves them
  equivalent to an extended relational algebra ([Sql.v](../../src/data/sql/Sql.v),
  [SqlAlgebra.v](../../src/data/sql/SqlAlgebra.v)).
- **SqlFull.v.** An extension which aims at the whole query language of real engines
  ([SqlFull.v](../../src/data/sql/SqlFull.v)): outer and lateral joins, set operations with and without `ALL`,
  scalar, `IN`, `EXISTS` and quantified subqueries, `CASE`, aggregates with `FILTER`, `DISTINCT` and `ORDER BY`,
  grouping sets, window functions, `ORDER BY` / `OFFSET` / `LIMIT` / `FETCH`, `WITH [RECURSIVE]`, table functions,
  and failures as values. The semantics is a Coq function: a query is *evaluated* by computation (`vm_compute`),
  and theorems are proved about the same function.
- **Dialects.** SQL is a family of languages. The core of `SqlFull.v` is generic; what differs between engines is
  gathered in a record. The library has records for PostgreSQL, MySQL, MariaDB, TiDB, Percona Server, PolarDB,
  SQLite and OceanBase (MySQL and Oracle modes) ([src/data/dialects](../../src/data/dialects/)).

Around the semantics sit a conformance harness, which replays the recorded test suites of real engines through the
model ([tools/spec](../../tools/spec/)), an extracted OCaml interpreter ([tools/extraction](../../tools/extraction/)),
and generators and checks for the documentation of the function tables
([tools/functions](../../tools/functions/), [tools/docs](../../tools/docs/)).

The library is developed as a submodule of SQLMRLab, which builds it as its library `sqlfs` (without
`src/testing/`) and does three things with `SqlFull.v`, all in its own repository: it proves metamorphic relations
of queries over `SqlFull.v` in the MySQL 8.4 record (`MySQL84` of [Versions.v](../../src/data/dialects/Versions.v));
it proves that every canonical text it tests, of a query or of a value query (aggregates, `GROUP BY`, `HAVING`),
has the rows `eval_squery` gives its translation, on databases of integers, NULL and strings of the binary
collation `utf8mb4_0900_bin` (with no string in arithmetic and no result beyond BIGINT), in the MySQL 8.4 record
and, through a congruence of the evaluator over two records that agree on the values it uses, in
the MariaDB record (`MariaDB` of [MariaDB.v](../../src/data/dialects/MariaDB.v)); and it computes those rows in its
runs with a faster evaluator, proved equal to `eval_squery` with the induction principle of
[SqlInduction.v](../../src/data/sql/SqlInduction.v). The behaviours of MySQL 8.4.13 it met that concern this
library are in [OPEN_ISSUES.md](../OPEN_ISSUES.md), I12. This handbook is about the library alone.

## 2. Repository map

| Path | What it holds |
|---|---|
| [src/_CoqProject](../../src/_CoqProject) | the list of the files which the build compiles, in order (logical root `SQLFS`) |
| [src/common](../../src/common/) | ordered sets, lists, permutations, sorting, partitions, finite sets and bags, trees, a monad |
| [src/terms](../../src/terms/) | first-order terms, substitution, matching, unification |
| [src/logic](../../src/logic/) | three-valued logic ([Bool3.v](../../src/logic/Bool3.v)) and formulas with quantifiers ([Formula.v](../../src/logic/Formula.v)) |
| [src/data/flat](../../src/data/flat/) | tuples (`Tuple.Rcd`), environments, interpretation of terms and aggregates, well-formedness of the paper's language |
| [src/data/sql](../../src/data/sql/) | the two semantics (`Sql.v`, `SqlFull.v`), the algebra, and the theorems about them |
| [src/data/proof_of_concept](../../src/data/proof_of_concept/) | the concrete values ([Values.v](../../src/data/proof_of_concept/Values.v)), IEEE floats, dates, JSON, hashes, the instance of tuples, smart constructors of the syntax |
| [src/data/dialects](../../src/data/dialects/) | the dialect records, their function tables, collations, regular expressions, versions, typing, result texts |
| [src/testing](../../src/testing/) | examples checked by computation in the build, the runners of the conformance harness, the assumption checks; [slt/](../../src/testing/slt/) sqllogictest samples; [legacy/](../../src/testing/legacy/) files of the original development which are not built |
| [tools/spec](../../tools/spec/) | the SQL front end (`sql2coq.py`, `slt2coq.py`, `sqlprint.py`) and the conformance runners |
| [tools/extraction](../../tools/extraction/), [tools/sqlfs_run.py](../../tools/sqlfs_run.py) | the extracted OCaml interpreter and a command-line runner |
| [tools/functions](../../tools/functions/), [tools/docs](../../tools/docs/), [tools/collation](../../tools/collation/) | function catalogues and provenance, the generated dialect tables, the generator of the collation weights |
| [tools/check_hygiene.py](../../tools/check_hygiene.py), [tools/check_axioms.py](../../tools/check_axioms.py) | checks of the Coq sources and of the assumptions of the theorems |
| [docs](../) | the design and status documents (section 13) and this documentation set |
| [.github/workflows/build.yml](../../.github/workflows/build.yml) | the continuous integration |

## 3. Building and checking

### Requirements and build

The library compiles with Coq 8.15 (checked with 8.15.2; the [opam file](../../coq-sqlformalsemantics.opam)
requires `>= 8.15` and `< 8.16~`). The top-level [Makefile](../../Makefile) generates `src/Makefile` from
[src/_CoqProject](../../src/_CoqProject) with `coq_makefile`, then builds:

```
make            # the library and every example of src/testing listed in _CoqProject
make install
make clean
```

The build is also the main test suite: the `Test_*.v` files and the sqllogictest samples of `src/testing` are in
`_CoqProject`, and each of their examples is checked by `vm_compute; reflexivity` (section 10). A change of the
semantics that breaks a recorded behaviour breaks the build.

### The checks of the continuous integration

[.github/workflows/build.yml](../../.github/workflows/build.yml) runs these steps on every push to `main` and on
every pull request; each can be run locally from the repository root:

| Step | Command | What it checks |
|---|---|---|
| Build | `make -j2` | the library and the examples (Docker image of Coq 8.15) |
| No axiom | `(cd src && coqc -R . SQLFS testing/Assumptions.v)` must print no `Axioms:` | the 60 results of [Assumptions.v](../../src/testing/Assumptions.v) are closed |
| Functional extensionality only | `(cd src && coqc -R . SQLFS testing/AssumptionsExt.v) \| python3 tools/check_axioms.py` | the 6 results of [AssumptionsExt.v](../../src/testing/AssumptionsExt.v) use no axiom but `functional_extensionality_dep` |
| Provenance | `python3 tools/functions/check_provenance.py` | every name of the function tables is described, with its source, in [docs/functions](../functions/) |
| Hygiene | `python3 tools/check_hygiene.py` | no `Admitted`, `admit` or `Axiom` in a built file; the core (`src/data/sql`) imports no dialect; a dialect imports no other dialect (the MySQL family imports `MySQL.v`) |
| Round trip | `python3 tools/spec/sqlprint.py --dialect MySQL tools/spec/roundtrip_samples.sql` | parse, print, parse gives the same tree |
| Translator tests | `python3 tools/spec/test_sql2coq.py` | the regression tests of the conformance translator (27 tests, the `@test` functions of the file) |
| Samples (separate job) | `sh tools/spec/gen_slt_regression.sh /tmp/sqllogictest` then `git diff --exit-code src/testing/slt` | the sqllogictest samples regenerate identically from the recorded commit `c93ac41` of sqllogictest |

The rules for contributing are in [AGENTS.md](../../AGENTS.md): everything written into the repository is in
English, every commit published must pass this CI, and a pull-request branch is deleted after its merge.

## 4. Foundations: collections, terms, three-valued logic, tuples

These layers come from the original development and are used by everything above them.

- **Collections** ([src/common](../../src/common/)). [OrderedSet.v](../../src/common/comparison/OrderedSet.v)
  defines `Oset.Rcd` (a type with a decidable total order) and `Oeset.Rcd`. Finite sets and bags are
  [FiniteSet.v](../../src/common/sets/FiniteSet.v) (`Fset`), [FiniteBag.v](../../src/common/sets/FiniteBag.v)
  (`Febag`) and [FiniteCollection.v](../../src/common/sets/FiniteCollection.v) (`Fecol`), implemented by balanced
  trees in [FiniteSetImpl.v](../../src/common/sets/FiniteSetImpl.v). Lists, permutations, sorting and partitions
  are in [src/common/lists](../../src/common/lists/).
- **Terms** ([src/terms](../../src/terms/)): first-order terms, substitutions, matching and unification, used by
  the algebra and its optimiser.
- **Three-valued logic** ([Bool3.v](../../src/logic/Bool3.v)). `Bool.Rcd` is an abstract record of truth values
  (`true`, `false`, `andb`, `orb`, `negb` and their laws); `Bool3` is the instance with `true3`, `false3` and
  `unknown3`, the logic of SQL. [Formula.v](../../src/logic/Formula.v) has formulas with quantifiers over bags
  (`interp_quant`, `interp_conj`) and the component-wise comparison of `IN` (`in_match`).
- **Tuples** ([src/data/flat](../../src/data/flat/)). [FTuples.v](../../src/data/flat/FTuples.v) defines the
  record `Tuple.Rcd`: the types of attributes, values and tuples, a tuple being a finite map from a set of
  attributes to values (`labels`, `dot`, `mk_tuple`, `join_tuple`), together with the predicates, function symbols
  and aggregates and their default interpretations. Everything in `src/data/sql` is generic over a `Tuple.Rcd`.
  [FlatData.v](../../src/data/flat/FlatData.v) gathers this layer (environments, interpretation of terms,
  projections, the well-formedness of the paper's language).

## 5. The paper fragment: Sql.v and the relational algebra

- [Sql.v](../../src/data/sql/Sql.v): the syntax and bag semantics of the paper's language
  (`eval_sql_query`), with a three-valued `WHERE` and a set-oriented `GROUP BY` (`make_groups`).
- [SqlAlgebra.v](../../src/data/sql/SqlAlgebra.v): the extended relational algebra, the translation of `Sql.v`
  into it, and the soundness theorem `sql_query_to_alg_is_sound`: a query and its translation have the same bag.
- [SqlExt.v](../../src/data/sql/SqlExt.v), [SqlAlgebraExt.v](../../src/data/sql/SqlAlgebraExt.v): an extension
  of the paper's language with joins.

Two documented deviations of `Sql.v` from SQL stay as they are ([SQL_COVERAGE.md](../SQL_COVERAGE.md), A4 and A6;
[OPEN_ISSUES.md](../OPEN_ISSUES.md), I1): an aggregate query without `GROUP BY` over an empty input returns no row
(SQL returns one), because the equivalence proof depends on `make_groups`; and items of a `FROM` clause which share
an attribute name are merged, because tuples are named. `SqlFull.v` returns the one row of SQL and is the reference
semantics; the theorems of section 9.1 relate the two where they agree.

## 6. SqlFull.v: the semantics of the query language

[SqlFull.v](../../src/data/sql/SqlFull.v) is the heart of the library. Everything in it is inside one `Section`
whose hypotheses are:

- `T : Tuple.Rcd`, the instance of values and tuples;
- `relname` with an order `ORN`, the names of tables;
- `O : dialect T`, the dialect record;
- `basesort : relname -> setA` and `instance : relname -> bagT`, the schema and the contents of the database.

> Note. The header comment of the file still says that runtime errors are modelled by NULL. That was the state
> before TODO 1.1; the code now models a failure as a value (section 6.6).

### 6.1 The structure of the semantics

```
            src/common   src/terms
                 \          /
                src/logic (Bool3, Formula)
                     |
                src/data/flat (Tuple.Rcd, FlatData)
                 /                     \
   Sql.v -- SqlAlgebra.v           SqlFull.v  <-- the record [dialect]
      \         |                 /    |    \
       SqlRelate*.v  ------------+  SqlFullFacts, SqlGroupFacts, Oracles,
                                    SqlSorts, SqlScoping, SqlScopeQuery,
                                    SqlInduction -> SqlCongruence, SqlRename,
                                    SqlPositional
                                       |
   proof_of_concept: Values.v (NullValues), IEEE, Temporal, Json, Hash,
                     TuplesImpl, GenericInstance (TNull), SqlSyntax, SqlFullSyntax
                                       |
   dialects: Dialects.v (vsem, dialect_of, TD, to_dialect)
             kits: ValueKit, StringFuns, Collation(+Data), Regex(+Funs), Aggregates,
                   TemporalFuns, JsonFuns, SystemFuns, PgNumFormat, Arity
             records: PostgreSQL, MySQL (mysql_vs) -> MariaDB, TiDB, Percona, PolarDB,
                      OceanBase (MySQL and Oracle modes), SQLite
             about all dialects: Versions, Refinement, Renaming, Typing, TypeOf,
                                 ResultText, Positional
                                       |
   src/testing: Test_*.v, slt/, SpecRunner.v, SltRunner.v, Assumptions*.v
```

The arrows follow the `Require` lines of the files. The core (`src/data/sql`) does not import any dialect; this is
checked by [check_hygiene.py](../../tools/check_hygiene.py).

### 6.2 The dialect record

`dialect` (in `SqlFull.v`) gathers what the evaluation needs to know about an engine. Its fields:

| Field | Role |
|---|---|
| `is_null`, `null` | what a NULL is; a NULL when no type is known |
| `truth_of_value`, `value_of_truth` | a value used as a condition, and a condition used as a value (a boolean in PostgreSQL, 1/0 in MySQL and SQLite) |
| `eq3` | the three-valued equality used by `IN` |
| `order`, `nulls_smallest` | the total order of `ORDER BY` on non-NULL values, and the default place of NULLs |
| `canon` | the key of a value for `GROUP BY`, `DISTINCT`, set operations and `DISTINCT` aggregates (for instance a case folding for a case-insensitive collation) |
| `value_of_Z`, `rat_of`, `value_of_rat` | integers of the ranking functions, the numeric key of a `RANGE` frame, the value of `PERCENT_RANK` / `CUME_DIST` |
| `known_symbol`, `known_predicate`, `known_aggregate` | which names the dialect has (acceptance) |
| `is_error`, `error`, `err_attr` | the failure values, and the attribute which marks a failed row |
| `lazy_symbol` | the functions which do not evaluate all their arguments (`COALESCE`, `IF`, `NVL2`) |
| `pred_error` | a predicate which fails on given arguments |
| `scalar_first_row` | a scalar subquery with several rows gives its first row (SQLite) rather than an error |
| `const_of`, `truth_error` | the value of a literal; a value which cannot be a condition (PostgreSQL) |
| `attr_affinity`, `cmp_coerce` | SQLite's affinity and the conversions before a comparison |
| `unify_column` | the values of a column of a set operation, in the type of the column (MySQL `DECIMAL` scales) |
| `window_arg`, `window_result` | an argument and a result of a window function as the dialect keeps them for the windowing (the MySQL family rounds a `DECIMAL` argument to its scale, MySQL also the result) |
| `tmp_store`, `merge_subquery_items` | a value as a temporary table keeps it, and the rule which decides that a derived table or a common table expression is merged rather than materialized (`squery_merges`, `tmp_rows`: a materialized derived table, common table expression, recursive common table expression, or a set operation read as a scalar subquery rounds a `DECIMAL` to its scale in the MySQL family; [Test_Materialize.v](../../src/testing/Test_Materialize.v)) |
| `tmp_dedup` | TiDB's rule for temporary tables (pull request #87): TiDB 8.5.4 has no temporary table for a derived table or a common table expression, and rounds a `DECIMAL` to its scale only where `DISTINCT`, `UNION`, `INTERSECT` or `EXCEPT` produce the rows a query reads (`squery_dedups`); a grouped block, a `HAVING`, a `LIMIT`, a window, a block without a table or a recursive common table expression keeps the value. `false` in every other dialect |
| `table_fun` | the table functions (`generate_series`, `json_each`, `JSON_TABLE`, ...) |
| `interp_fun`, `interp_pred`, `interp_agg` | the meaning of the function symbols, predicates and aggregates |

The interpretations are fields of the record, not of the instance `T`: all dialects evaluate queries over the same
types, which is what makes the evaluations of two dialects comparable (section 9.3).

### 6.3 The syntax

The syntax is one mutual inductive family:

| Type | Constructors (meaning) |
|---|---|
| `sexpr` (expressions) | `E_Const`, `E_Col`, `E_Fun` (a function symbol applied to arguments), `E_Agg` (`agg([DISTINCT] e) FILTER (WHERE c)`), `E_AggX` (an aggregate with a separator and an `ORDER BY`: `string_agg`, `group_concat`, `listagg`), `E_Case`, `E_Cond` (a condition as a value), `E_Sub` (scalar subquery), `E_Grouping`, `E_Lambda` (a function with a lambda argument: `array_map(x -> e, a)`) |
| `scond` (conditions) | `C_Conj` (`AND`/`OR`), `C_Not`, `C_True`, `C_Pred` (a predicate: `=`, `<`, `IS NULL`, `LIKE`, ...), `C_Expr` (a value as a condition), `C_Quant` (`op ANY/ALL (q)`), `C_In` (`(e1, ..., en) IN (q)`), `C_Exists` |
| `squery` (queries) | `SQ_Table`, `SQ_Set` (`UNION`/`INTERSECT`/`EXCEPT` with `ALL` or `DISTINCT`), `SQ_Select`, `SQ_Order` (`ORDER BY ... OFFSET ... LIMIT`), `SQ_Fetch` (`FETCH FIRST ... ROWS ONLY / WITH TIES`, `PERCENT`), `SQ_Window`, `SQ_With`, `SQ_WithRec` |
| `sspec`, `sselect`, `sitem` | a `SELECT` block `Select sq s lf w g h` (quantifier, select list or `*`, `FROM` items, `WHERE`, grouping, `HAVING`); `S_As e a` names an item |
| `sfrom` | `Fr_Query q rho` (a query with a renaming of its attributes: table aliases), `Fr_Join jt lateral f1 f2 c`, `Fr_Fun` (a table function) |
| `sgroup` | `G_Fine` (no `GROUP BY`), `G_By`, `G_Sets`, `G_Rollup`, `G_Cube` |
| `sorder`, `swindow`, `swfun` | `O_By e dir nulls`; `W_As f partition order a`; the window functions (aggregates over a frame, `ROW_NUMBER`, `RANK`, `DENSE_RANK`, `NTILE`, `PERCENT_RANK`, `CUME_DIST`, `LAG`, `LEAD`, `FIRST_VALUE`, `LAST_VALUE`, `NTH_VALUE`, `W_Opts` for `IGNORE NULLS` / `FROM LAST`) |

Frames (`frame`, `frame_bound`, `exclusion`) are `ROWS`, `GROUPS` and `RANGE`, with exclusion. Tuples are named, so
the attributes of the `FROM` items are expected to be pairwise distinct; the front end names the columns of a
result `c0`, `c1`, ... by position. Some constructs are derived forms: `C_And_N`, `E_Case_N`, `SQ_Row`, `SQ_Values`,
`Fr_Cross`, and more in [SqlFullSyntax.v](../../src/data/proof_of_concept/SqlFullSyntax.v) (section 7.3).

### 6.4 Constructs and acceptance

`feature` lists the constructs which not all dialects accept (`F_Full_Join`, `F_Lateral`, `F_Intersect_All`,
`F_Filter_Agg`, `F_Nulls_Order`, `F_Grouping_Sets`, `F_Bare_Column`, `F_Fetch_Ties`, `F_Range_Keys`, ...; 33
constructors). `use` is what a query may need from a dialect: a construct (`U_Feature`), a function with its
number of arguments (`U_Symbol`), a table function, a predicate or an aggregate. `squery_uses q` lists them, and
`accepted_by supports q` checks that the dialect has each of them; `accepted_mono` says that a dialect which
supports more accepts more. Acceptance is separate from evaluation: an unknown function still evaluates (to an
error value), and the conformance harness checks both.

### 6.5 Environments

An expression is evaluated in an environment `senv`, a stack of slices, the innermost block first. A `slice` is a
set of attributes, a group of tuples (one tuple before grouping, the rows of the group after), and the grouping
expressions which the current grouping set hides (they read as NULL there). `lookup` finds a column in the
innermost slice which binds it. `cte_env` holds the common table expressions in scope with their rows.

Aggregates belong to a block: `agg_env` gives an aggregate the innermost slice which binds one of its columns, so
that `SELECT (SELECT sum(t.a) FROM u) FROM t` aggregates the rows of `t`, and a correlated aggregate in a
`HAVING ... EXISTS (...)` is evaluated on the groups of the outer block. `implicit_group` makes a block without
`GROUP BY` an aggregate query with one group when its `SELECT`, `HAVING` or `ORDER BY` holds an aggregate of the
block.

### 6.6 Three-valued logic and failures

Conditions evaluate to `bool3` (`eval_scond`): `AND`, `OR`, `NOT` follow the logic of `Bool3`, and `WHERE`, `ON`,
`HAVING` and `FILTER` keep a row only when the condition is true (`is_true3`).

A failure (division by zero in PostgreSQL, an invalid conversion, a scalar subquery with several rows, a recursion
which does not end) is a value, `error k`, which is never NULL ([OPEN_ISSUES.md](../OPEN_ISSUES.md), I3). The
evaluation never loses it:

- `E_Fun` returns the first failed argument (`first_error`), except for the arguments a lazy function does not
  evaluate;
- `scond_raises` says whether a condition fails; a connective fails only when the other operand does not decide the
  result (`FALSE AND error` is `FALSE`), the only choice which does not depend on the order of evaluation, which
  SQL leaves unspecified;
- every operation which drops rows keeps the failed ones (`row_error`, `err_row`, `keep_errors`);
- `eval_query_result` returns `QR_Error` when a row of the result failed, `QR_Rows l` otherwise.

### 6.7 How a query is evaluated

```
  SQL text ──(tools/spec/sql2coq.py, or written by hand)──▶ squery TNull         (SqlFullSyntax.v)
                                                             │ to_dialect d       (Dialects.v)
                                                             ▼
                                                        squery (TD d)
  database: basesort, instance ─────────────┐                │
  vsem d ──dialect_of d──▶ dialect (TD d) ──┼──▶ eval_squery nil nil q             (SqlFull.v)
                                            │       │  SQ_Select → eval_sspec:
                                            │       │    FROM   eval_sfrom, cross_product / eval_join
                                            │       │    WHERE  eval_scond (bool3), failed rows kept
                                            │       │    GROUP  grouping_part (canon keys), implicit group
                                            │       │    HAVING, SELECT items: eval_sexpr in the group env
                                            │       │    DISTINCT dedup_on (canon)
                                            │       │  E_Fun f l → interp_fun (the dialect's table entry)
                                            ▼       ▼
                                   list tuple  ──▶ eval_query_result: QR_Rows rows | QR_Error
                                                     │ vs_client / result_text   (Dialects.v, ResultText.v)
                                                     ▼
                                             the cells as the engine's client prints them
```

The evaluation is the mutual fixpoint `eval_sexpr`, `eval_scond`, `scond_raises`, `eval_squery`, `eval_sspec`,
`eval_sfrom`:

- **`SQ_Table r`**: the rows of a CTE named `r` if one is in scope, otherwise `Febag.elements (instance r)`.
- **`SQ_Select`** (`eval_sspec`): the `FROM` items are evaluated and combined by `cross_product`; `WHERE` filters
  them; `grouping_part` groups them by the keys of `GROUP BY` (or one group for an implicit group, one grouping per
  set for grouping sets); `HAVING` filters the groups; the select list is evaluated in the environment of each
  group; `DISTINCT` removes duplicates by `canon`. `eval_select` states this decomposition as an equation.
- **Joins** (`eval_sfrom`, `eval_join`): inner, left, right and full joins over the combined tuples; a lateral join
  evaluates its right operand in the environment of each left row; outer joins pad with `null_tuple`.
- **Set operations** (`eval_set_op`): `UNION ALL` appends; `INTERSECT ALL` keeps the minimum of the
  multiplicities and `EXCEPT ALL` their difference (`filter_occ`, `tuple_count` on canonical tuples); the
  `DISTINCT` forms deduplicate. The two sides must have the same sort, and `unify_rows` gives each column the type
  of the dialect.
- **Subqueries**: `E_Sub` is NULL for no row, the value for one row, and an error for several rows unless
  `scalar_first_row`; `C_In` compares rows component-wise with `row_eq3`; `C_Quant` quantifies a predicate over
  the rows; `C_Exists` tests for a row.
- **Aggregates** (`E_Agg`, `E_AggX`): the rows of the home group which pass the `FILTER`, the values of the
  argument, `DISTINCT` by `canon` (`quantify`), then `interp_agg`; `E_AggX` sorts the rows by its keys first and
  interleaves the separator.
- **Ordering** (`SQ_Order`, `SQ_Fetch`): a stable sort on the keys (`sort_on`, `compare_value`, with
  `nulls_smallest` and `NULLS FIRST/LAST`), then `offset_limit`, or `FETCH` with ties and percentages. A key may
  name an output column or any expression of the block.
- **Windows** (`SQ_Window`, `eval_window`, `eval_wsem`): rows are partitioned, sorted, and each function is
  evaluated on the frame of each row (`frame_rows`, `peer_groups`). Since pull request #83 an argument and a result
  of a window function go through `window_arg` and `window_result` (the MySQL family rounds a `DECIMAL` to its scale
  there: `SUM(y / 3) OVER ()` of three rows -1 is -0.9999).
- **Materialization** (pull requests #85 and #87): when a query read as a derived table, a common table expression
  or a scalar set operation is not merged into the query that reads it (`squery_merges`: never for a set operation,
  a window or a grouped select; with `merge_subquery_items`, a select list holding a subquery), its rows go through
  `tmp_rows`, which applies `tmp_store` to every value (the MySQL family rounds a `DECIMAL` to its declared scale,
  ties away from zero; the identity for PostgreSQL, SQLite and OceanBase). With `tmp_dedup` (TiDB) a query is read as
  it is unless `squery_dedups` holds, a scalar subquery is stored when it does (`squery_scalar_stored`), and the
  steps of a recursive common table expression keep their values. [Test_Materialize.v](../../src/testing/Test_Materialize.v)
  records the probes run on MySQL 8.4, MariaDB and TiDB 8.5.4, and the shapes the model leaves out.
- **`WITH`**: `SQ_With` evaluates the CTE once and binds it; `SQ_WithRec` iterates the recursive term on the
  working table (`rec_loop`), `UNION ALL` appending and `UNION` keeping the new rows only, for at most `rec_fuel`
  = 1000 steps; a recursion which has not reached a fixpoint by then gives a failed row.

The results: `eval_query_list q` (the rows as a list), `eval_query_bag q` (as a bag), `eval_query_result q` (rows or
failure). For an ordered query, `order_groups` gives the groups of peers in their order, and `allowed_ordered`
says which orders an engine may give (peers in any order, a `LIMIT` cutting the last group); the conformance runner
uses this (`ties_ok`, section 11.3).

[READING_A_RULE.md](../guides/READING_A_RULE.md) follows `SELECT 1 / 0` from its text to the row `NULL` in MySQL
and the error `division by zero` in PostgreSQL.

### 6.8 Static checks around SqlFull.v

- [SqlWellFormed.v](../../src/data/sql/SqlWellFormed.v), [SqlScoping.v](../../src/data/sql/SqlScoping.v): the
  well-formedness of queries and the scoping of expressions and conditions.
- [SqlSorts.v](../../src/data/sql/SqlSorts.v): the sort (attributes) of a query and of its rows (`eval_sorts`).
- [Typing.v](../../src/data/dialects/Typing.v), [TypeOf.v](../../src/data/dialects/TypeOf.v): static types
  (`stype`) of expressions and columns, and the common type of the branches of `UNION`, `CASE` and `COALESCE`
  computed by each family (`common_type_of`; `None` is the error of the engine).
- [SqlInduction.v](../../src/data/sql/SqlInduction.v): an induction principle on the mutual syntax (`ind_q`),
  which the congruence, scoping and renaming proofs use (and, outside this repository, SQLMRLab's proof that its
  faster evaluator equals `eval_squery`).

## 7. Values and the concrete instance

### 7.1 Values

[Values.v](../../src/data/proof_of_concept/Values.v), module `NullValues`, defines the values of the dialects.
Each domain is lifted with `option`, `None` being the NULL of that domain:

| Constructor | Domain |
|---|---|
| `Value_string` | `CHAR` / `VARCHAR` / `TEXT` |
| `Value_Z` | `BIGINT`; other integer widths and `BIGINT UNSIGNED` are `Value_I (z, w)` |
| `Value_bool` | `BOOLEAN` |
| `Value_Q` | exact rationals (canonical) |
| `Value_D` | exact decimals with the digits held and the display scale (`1.50` is `(3/2, 2, 2)`) |
| `Value_F` | binary64 / binary32 floating point, with the special values ([IEEE.v](../../src/data/proof_of_concept/IEEE.v)) |
| `Value_C` | a string with an explicit collation |
| `Value_T` | dates, times, timestamps with or without time zone ([Temporal.v](../../src/data/proof_of_concept/Temporal.v)) |
| `Value_V` | PostgreSQL intervals |
| `Value_J` | JSON values ([Json.v](../../src/data/proof_of_concept/Json.v)) |
| `Value_Err` | a failure, with its kind |

`Values.v` also holds the PostgreSQL-like base tables of predicates, functions and aggregates
(`symbol_table_raw`, ...). Predicates, function symbols and aggregates are syntactic names
(`Predicate s`, `Symbol s`, `Aggregate s`); a `DISTINCT` aggregate is named with the prefix `"distinct "`.

### 7.2 The instance of tuples

[TuplesImpl.v](../../src/data/proof_of_concept/TuplesImpl.v) implements tuples;
[GenericInstance.v](../../src/data/proof_of_concept/GenericInstance.v) builds the instance `TNull`, in which the
tests and the translator write queries. [Hash.v](../../src/data/proof_of_concept/Hash.v) has the message digests
(MD5, SHA-1, SHA-2), [TemporalFacts.v](../../src/data/proof_of_concept/TemporalFacts.v) the proofs of the
calendar conversions, [FreshAttr.v](../../src/data/proof_of_concept/FreshAttr.v) fresh attribute names.

### 7.3 Smart constructors and derived forms

[SqlFullSyntax.v](../../src/data/proof_of_concept/SqlFullSyntax.v) gives the constructors which the tests and the
translator emit (`select_full`, `s_list`, `as_`, `fn`, `int`, `col`, `table`, `from_as`, `order_limit`,
`with_rec`, `values_`, ...) and the derived forms of constructs that are not primitive: `distinct_on`
(PostgreSQL's `DISTINCT ON`, by `ROW_NUMBER`), `from_natural_join`, `connect_by` (Oracle's hierarchical queries,
as a recursive CTE), `rownum_le` (`ROWNUM <= n`), `pivot`, `unpivot`. [SqlSyntax.v](../../src/data/proof_of_concept/SqlSyntax.v)
is the same for `Sql.v`, [Naming.v](../../src/data/proof_of_concept/Naming.v) the derived output column names of
PostgreSQL, and [Movie.v](../../src/data/proof_of_concept/Movie.v) the example database of the original
development.

## 8. Dialects

The dialects are documented from the user's side in [DIALECTS.md](../DIALECTS.md) (the differences with their
sources) and [DIALECT_TABLES.md](../DIALECT_TABLES.md) (every construct and function name per dialect, computed from
the model by [gen_dialect_tables.py](../../tools/docs/gen_dialect_tables.py)). This section is about the code.

### 8.1 vsem and dialect_of

[Dialects.v](../../src/data/dialects/Dialects.v) defines the record `vsem`, the value semantics of a dialect: its
name, the tables of predicates, functions and aggregates by name (`vs_pred`, `vs_symb`, `vs_agg`), and the fields
that become the fields of `dialect` (`vs_truth`, `vs_eq3`, `vs_order`, `vs_canon`, `vs_nulls_smallest`,
`vs_supports`, `vs_scalar_first`, `vs_pred_error`, `vs_const`, `vs_truth_error`, `vs_cmp_coerce`, `vs_unify`, `vs_window_arg`, `vs_window_result`, `vs_tmp_store`, `vs_merge_subquery_items`, `vs_tmp_dedup`,
`vs_table_fun`, `vs_of_rat`) and `vs_client`, how the client prints a value (`Cell_Value`, `Cell_Number`,
`Cell_Text`).

- `vs_interp_symbol d` looks a function up by name: an unknown function, or a call with a number of arguments
  which the function does not take ([Arity.v](../../src/data/dialects/Arity.v)), is the error value; a predicate
  may be used as a boolean function.
- `vs_interp_aggregate d` strips the prefix `"distinct "` and deduplicates the values by `vs_canon`.
- `TD d` is the instance of `Tuple.Rcd` of a dialect. It is the same for every `d`: the interpretations live in the
  record, not in the instance.
- `dialect_of d : dialect (TD d)` builds the record of `SqlFull.v` from `d`.
- `to_dialect d q` moves a query written over `TNull` to `TD d`; it is the identity up to the type.

### 8.2 The kits

The tables of a dialect are assembled from shared kits, each entry being `("name", fun (l : list value) => ...)`:

| File | Content |
|---|---|
| [ValueKit.v](../../src/data/dialects/ValueKit.v) | conversions, numbers, comparison helpers, the math and bit tables (`c_math_table`, `bit_table`) |
| [StringFuns.v](../../src/data/dialects/StringFuns.v) | the string kit `skit` (`LIKE`, padding, case, positions) |
| [Collation.v](../../src/data/dialects/Collation.v), [CollationData.v](../../src/data/dialects/CollationData.v) | collations (`Coll_Binary`, `Coll_General_CI`, `Coll_UCA900_AI_CI`, `Coll_UCA520_CI`, `Coll_UCA400_CI`, SQLite `NOCASE`, ...) and their weights up to U+02FF, generated by [gen_collations.py](../../tools/collation/gen_collations.py) |
| [Regex.v](../../src/data/dialects/Regex.v), [RegexFuns.v](../../src/data/dialects/RegexFuns.v) | a regular-expression engine whose `flavor` flags select the rules of each library (PostgreSQL's ARE, ICU for MySQL, PCRE for MariaDB, RE2 for TiDB, Oracle) and the `REGEXP_*` functions |
| [Aggregates.v](../../src/data/dialects/Aggregates.v) | aggregates, ordered-set and hypothetical-set aggregates, statistics of two variables |
| [TemporalFuns.v](../../src/data/dialects/TemporalFuns.v) | date and time functions and formats |
| [JsonFuns.v](../../src/data/dialects/JsonFuns.v) | JSON functions and paths |
| [SystemFuns.v](../../src/data/dialects/SystemFuns.v) | system functions (`version()`, `current_user`, ...) |
| [PgNumFormat.v](../../src/data/dialects/PgNumFormat.v) | PostgreSQL's `to_char (number, format)`, a model of `formatting.c` |

Every name of these tables is described with its source (an engine file or a manual page) in
[docs/functions](../functions/); [INDEX.md](../functions/INDEX.md) lists the 468 names, the files which define
each and the document which describes it.

### 8.3 The dialect records

| Dialect | File | Definition |
|---|---|---|
| PostgreSQL | [PostgreSQL.v](../../src/data/dialects/PostgreSQL.v) | `PostgreSQL`; `PostgreSQL_regress` (the DateStyle `Postgres, MDY` of the regression database) |
| MySQL 8 | [MySQL.v](../../src/data/dialects/MySQL.v) | `MySQL := mysql_vs my_default_session "MySQL" my_supports` |
| MariaDB | [MariaDB.v](../../src/data/dialects/MariaDB.v) | `mysql_vs maria_default_session "MariaDB" maria_supports` |
| TiDB | [TiDB.v](../../src/data/dialects/TiDB.v) | `mysql_vs tidb_default_session "TiDB" tidb_supports` |
| Percona Server | [Percona.v](../../src/data/dialects/Percona.v) | `percona_vs my_default_session`: `mysql_vs` with the table function `PERCONA_SEQUENCE_TABLE` (8.0.43-34) |
| PolarDB for MySQL | [PolarDB.v](../../src/data/dialects/PolarDB.v) | MySQL without `INTERSECT` / `EXCEPT` (`polar_supports`) |
| SQLite | [SQLite.v](../../src/data/dialects/SQLite.v) | `SQLite` |
| OceanBase | [OceanBase.v](../../src/data/dialects/OceanBase.v) | `OceanBaseMySQL` (on `mysql_vs`), `OceanBaseOracle` |

**The MySQL family.** `mysql_vs` is parameterised by a session, `my_session`: the padding and the collation of
the default collation (`ms_pad`, `ms_coll`), `div_precision_increment`, the `sql_mode` flags `PIPES_AS_CONCAT` and
`ONLY_FULL_GROUP_BY`, `group_concat_max_len`, and the engine (`ms_engine`: `Eng_MySQL`, `Eng_MariaDB`, `Eng_TiDB`,
which selects the regular-expression library and a few engine-specific rules). `my_with` changes some fields, which
is how the harness follows a script's `SET sql_mode = ...`. `ONLY_FULL_GROUP_BY` decides `F_Bare_Column` and
`F_Order_Not_Selected`.

Since pull request #86, `LIKE` and `REGEXP` in the MySQL family take the explicit collation of either operand that
has one (`like_coll`, and `my_rx_coll`, the regular-expression environment of a collation; `my_rx` is that of the
session's collation), as the comparisons already did: `'ABC'` of a column in `utf8mb4_0900_bin` does not match
`LIKE 'a%'` on MySQL 8.4 or MariaDB. `like_escape` and `ilike` still use the session's collation.

**TiDB** (pull requests #84 and #87): `tidb_supports` no longer accepts `INTERSECT ALL`, `EXCEPT ALL` or `FULL OUTER
JOIN`, which TiDB's parser has but its planner refuses (error 1105; `FULL OUTER JOIN` is a syntax error in 8.5.4 and
error 1235 in the development version 9.0.0-beta.2.pre), and `LATERAL` comes from the development version (a syntax
error in 8.5.4; `TiDB8_5` of `Versions.v` leaves it out). TiDB's `tmp_store` is MySQL's, with `tmp_dedup` set.

**What differs** (from [DIALECTS.md](../DIALECTS.md)): the default place of NULLs, `NULLS FIRST/LAST`, the
collation of strings (byte-wise, case-insensitive with or without padding), `FULL JOIN`, `LATERAL`, `INTERSECT ALL`,
`GROUPS` frames, `FILTER`, conditions as values, string-number comparison, integer division and division by zero,
`||` as concatenation or OR, `CONCAT` and NULL, `''` as NULL in Oracle mode, `LIKE` case sensitivity, `SUBSTR` with
a start of 0, `GREATEST` with a NULL, the types of `avg` and `sum`, the aggregate names, bare columns, row limiting
and grouping sets. The full table per construct is in [DIALECT_TABLES.md](../DIALECT_TABLES.md).

### 8.4 Files about all dialects

| File | Content |
|---|---|
| [Versions.v](../../src/data/dialects/Versions.v) | the release which introduced each construct per family (`introduced`), `at_version d fam v` (a dialect restricted to a release), named versions (`MySQL57`, `MySQL80`, `MySQL84`, `PostgreSQL12`, `PostgreSQL17`, `SQLite3_24`, `SQLite3_45`, `MariaDB10_4`, `MariaDB10_6`, `TiDB4`, and since pull request #84 `TiDB8_5`) |
| [Refinement.v](../../src/data/dialects/Refinement.v) | refinement between dialects (section 9.3) |
| [Renaming.v](../../src/data/dialects/Renaming.v) | `eval_rename` instantiated for every dialect |
| [Typing.v](../../src/data/dialects/Typing.v), [TypeOf.v](../../src/data/dialects/TypeOf.v) | static types (section 6.8) |
| [ResultText.v](../../src/data/dialects/ResultText.v) | `result_text d v`: the text which the client of `d` prints (`psql`, `mysql`, `sqlite3`, SQL*Plus) |
| [Positional.v](../../src/data/dialects/Positional.v) | the positional view of results: select items at `c0`, `c1`, ..., a result read as its column names (which may repeat) and its rows |

The guide [ADD_A_DIALECT.md](../guides/ADD_A_DIALECT.md) lists the steps to add a dialect: a variant of an existing
one (`Percona.v` is one line), or a new record with `mk_vsem`, its tests, the provenance of each table entry, the
closeout of its function catalogue and a conformance run.

### 8.5 Closeouts

A closeout compares the functions which an engine registers in its source with the tables of the model
([closeout.sh](../../tools/functions/closeout.sh), [catalogue.py](../../tools/functions/catalogue.py)): each name is
modelled, modelled by a construct of the grammar, excluded with a reason, or not modelled yet. The results are in
[docs/closeouts](../closeouts/):

| Engine (source) | Registered | Modelled (tables) | Not modelled yet |
|---|---|---|---|
| [PostgreSQL](../closeouts/PostgreSQL.md) (`pg_proc.dat`) | 2816 | 210 | 33 |
| [MySQL](../closeouts/MySQL.md) | 369 | 168 | 9 |
| [MariaDB](../closeouts/MariaDB.md) | 264 | 167 | 30 |
| [TiDB](../closeouts/TiDB.md) | 467 | 214 | 19 |
| [SQLite](../closeouts/SQLite.md) | 163 | 88 | 19 |
| [OceanBase MySQL mode](../closeouts/OceanBaseMySQL.md) | 527 | 158 | 72 |
| [OceanBase Oracle mode](../closeouts/OceanBaseOracle.md) | 275 | 48 | 62 |

The rest are excluded with a reason (types outside the value domain, server state, nondeterminism, ...). Functions
added by the closeouts are listed in [functions/closeout.md](../functions/closeout.md).

## 9. Theorems

[Assumptions.v](../../src/testing/Assumptions.v) prints the assumptions of 60 results, which must use no axiom;
[AssumptionsExt.v](../../src/testing/AssumptionsExt.v) prints 6 results which may use functional extensionality and
nothing else. Both are checked by the CI (section 3). The main ones, by theme:

### 9.1 Relation to the paper's semantics and the algebra

| Theorem | File | Statement |
|---|---|---|
| `sql_query_to_alg_is_sound` | [SqlAlgebra.v](../../src/data/sql/SqlAlgebra.v) | a query of `Sql.v` and its translation to the algebra have the same bag |
| `sql_full_agree` | [SqlRelate.v](../../src/data/sql/SqlRelate.v) | tables and set operations of `Sql.v`, translated to `SqlFull.v` (`to_full`), give the same bag |
| `sql_full_agree2`, `sql_full_agree3`, `select_agree_grp` | [SqlRelateSelect.v](../../src/data/sql/SqlRelateSelect.v) | the same for selections, products, renamed items, grouped blocks with aggregates and `HAVING`, and subqueries in formulas (`to_full3`), under hypotheses on the dialect record which hold for the instance (`Test_Relate.v` instantiates `sql_full_agree3`) |
| `sql_full_alg`, `sql_full_alg3` | [SqlRelateAlg.v](../../src/data/sql/SqlRelateAlg.v) | on that fragment `SqlFull.v` gives the bag of the relational algebra |

### 9.2 Metatheory of SqlFull.v

| Theorem | File | Statement |
|---|---|---|
| `eval_select` | [SqlFull.v](../../src/data/sql/SqlFull.v) | a block is `where_rows`, then `grouping_part`, then `select_rest` |
| `eval_sorts` | [SqlSorts.v](../../src/data/sql/SqlSorts.v) | every row of a query has the attributes of its sort |
| `scope_e`, `scope_c`, `wf_set_op` | [SqlScoping.v](../../src/data/sql/SqlScoping.v) | scoping of expressions and conditions |
| `scope_query`, `cols_atts` | [SqlScopeQuery.v](../../src/data/sql/SqlScopeQuery.v) | a query depends on the enclosing blocks only through the columns it names (uses functional extensionality) |
| `eval_rename`, `eval_result_rename` | [SqlRename.v](../../src/data/sql/SqlRename.v) | renaming the attributes by a type-preserving bijection, over the renamed database, gives the renamed rows in the same order; a query fails on one exactly when it fails on the other |
| `eval_rename_names` | [Renaming.v](../../src/data/dialects/Renaming.v) | `eval_rename` for every dialect, for a renaming of the names of attributes |
| `positional_agree`, `positional_rows` | [SqlPositional.v](../../src/data/sql/SqlPositional.v) | a small positional language compiled to the named semantics: the compiled rows read by position are the positional rows |

`eval_rename` needs the hypothesis that the stored rows of each table are read in the same order before and after
the renaming: the order in which a stored bag is read depends on the column names ([OPEN_ISSUES.md](../OPEN_ISSUES.md),
I11, kept and documented).

### 9.3 Congruence and refinement between dialects

| Theorem | File | Statement |
|---|---|---|
| `eval_congruence` | [SqlCongruence.v](../../src/data/sql/SqlCongruence.v) | the evaluation under a record `O1` and under `O1` with other interpretations of functions, predicates, aggregates and table functions is the same when the two agree on every one that the query uses |
| `dialect_refinement` | [Refinement.v](../../src/data/dialects/Refinement.v) | two dialects with the same core fields (`same_core`) give the same rows to every query on whose uses they agree |
| `percona_refines_mysql` | [Refinement.v](../../src/data/dialects/Refinement.v) | Percona and MySQL give the same rows to every query which neither calls `VERSION ()` nor uses `PERCONA_SEQUENCE_TABLE` (the counterexamples are in `Test_Refinement.v` and `Test_Percona.v`) |
| `version_eval`, `version_accepted`, `at_version_sub` | [Versions.v](../../src/data/dialects/Versions.v) | a version evaluates as its dialect, and accepts only what the dialect accepts |

`eval_congruence`, `dialect_refinement`, `percona_refines_mysql` and `percona_known` are among the results of
`AssumptionsExt.v`: they rewrite under binders with functional extensionality.

### 9.4 Laws of the constructs

In [SqlFullFacts.v](../../src/data/sql/SqlFullFacts.v): `order_by_nothing` (an `SQ_Order` without keys, offset or
limit changes nothing), `inner_join_spec` and `inner_join_where` (an inner join is a filtered cross product, and its
`ON` can move to `WHERE`), `union_all_comm`, `union_all_assoc` (as bags), `dedup_idem`, the frame laws
(`frame_running`, `frame_whole_partition`, `frame_rows_bounded`, `frame_current_row`, `frame_to_end`,
`frame_exclude_no_others`, `frame_range_whole`, `frame_groups_whole`, `frame_range_current_peers`,
`frame_groups_current_peers`, `frame_range_zero_offsets`), `rec_loop_fuel`, `msort_stable_sort`,
`rollup_sets_length`, `cube_sets_length`. In [SqlGroupFacts.v](../../src/data/sql/SqlGroupFacts.v):
`group_on_spec`, `rollup_groupings`, `rollup_as_grouping_sets` (`ROLLUP` is the grouping sets of its prefixes).

### 9.5 The oracles of testing tools (metamorphic relations)

The test oracles of logic-bug detection tools are relations between the results of queries. The library proves the
ones which follow from three-valued logic:

| Theorem | File | Statement |
|---|---|---|
| `tlp_partition`, `tlp_sum` | [Oracles.v](../../src/data/sql/Oracles.v) | TLP: the rows where `p` is true, where `NOT p` is true and where `p` is unknown partition the rows (as a bag); a sum over the rows is the sum of the three parts |
| `norec` | [Oracles.v](../../src/data/sql/Oracles.v) | NoREC: the number of rows where `p` is true is the sum of `CASE WHEN p THEN 1 ELSE 0 END` |
| `max_filter_le`, `min_filter_ge`, `sum_filter_le` | [Oracles.v](../../src/data/sql/Oracles.v) | ValScope's value rules: over a filtered subset, `MAX` does not grow, `MIN` does not shrink, a sum of non-negative values does not grow |
| `tlp_join`, `norec_join`, `pqs_join` | [SqlFullFacts.v](../../src/data/sql/SqlFullFacts.v) | the same on the rows of `SqlFull.v` inner joins, and PQS: a pivot row on which the condition is true is in the result |
| `containment_and`, `containment_or`, `containment_distinct` | [SqlFullFacts.v](../../src/data/sql/SqlFullFacts.v) | a stronger condition keeps a filter of the rows, a weaker one a superset (Pinolo's containment relations) |

The metamorphic relations of SQLMRLab are proved in SQLMRLab, over this semantics, not here.

### 9.6 Calendar

`civil_round_trip`, `days_round_trip`, `civil_valid` ([TemporalFacts.v](../../src/data/proof_of_concept/TemporalFacts.v)):
the conversions between day numbers and dates of the proleptic Gregorian calendar are inverse of each other, for
every day number (negative years included), and the dates produced are valid.

## 10. Tests in the build

[src/testing](../../src/testing/) holds the examples which the build checks by computation. `_CoqProject` lists 48
`Test_*.v` files and 37 sqllogictest samples. Some of them:

| File | What it checks |
|---|---|
| [Test_SqlFull.v](../../src/testing/Test_SqlFull.v), [Test_Audit.v](../../src/testing/Test_Audit.v) | the constructs of `SqlFull.v` and the audit of [SQL_COVERAGE.md](../SQL_COVERAGE.md) |
| [Test_Dialect.v](../../src/testing/Test_Dialect.v), [Test_Dialects.v](../../src/testing/Test_Dialects.v) | the engine-level fields, and the same query under the dialects with the expected result in each (for instance `div_zero`) |
| `Test_Decimal.v`, `Test_Float.v`, `Test_Integer.v`, `Test_String.v`, `Test_Collation.v`, `Test_Date.v`, `Test_DateTime.v`, `Test_Json.v`, `Test_JsonFuns.v`, `Test_Regex.v`, `Test_Math.v`, `Test_NumFormat.v`, ... | the value-level models, behaviour by behaviour |
| `Test_Grouping.v`, `Test_Recursive.v`, `Test_Range.v`, `Test_Window2.v`, `Test_Joins.v`, `Test_SetOps.v`, `Test_Subqueries.v`, `Test_Fetch.v`, `Test_TableFuns.v`, `Test_Rows.v`, `Test_OracleForms.v` | the constructs |
| `Test_Relate.v`, `Test_Rename.v`, `Test_Refinement.v`, `Test_Versions.v`, `Test_Typing.v`, `Test_TypeOf.v` | instances and counterexamples of the theorems |
| [Test_Materialize.v](../../src/testing/Test_Materialize.v) (since pull request #85; the 49th `Test_*.v` file) | the rounding of the values of materialized derived tables, common table expressions and set operations, as probed on MySQL 8.4 and MariaDB (`materialize_mysql`, `materialize_mariadb`) and TiDB 8.5.4 (`materialize_tidb`) |
| [slt/](../../src/testing/slt/) | 150 queries of `test/evidence` and of six scripts of `random/expr` of sqllogictest per dialect (SQLite, PostgreSQL, MySQL, OceanBaseMySQL), with the results recorded by the engines |

[SpecRunner.v](../../src/testing/SpecRunner.v) and [SltRunner.v](../../src/testing/SltRunner.v) are the runners of
the conformance harness (section 11). [legacy/](../../src/testing/legacy/) holds files of the original development
which are not built.

## 11. Conformance testing against real engines

The dialects are not only argued from documentation: they are checked against the results that real engines
record ([CONFORMANCE.md](../CONFORMANCE.md)).

### 11.1 The pipeline

```
 recorded suite (.result / .out / .test)    e.g. mysql-test/r, tests/integrationtest/r,
          │                                       src/test/regress/expected, sqllogictest
          │ pg2result.py, oradoc2result.py, engine_bugs/to_result.py (other formats → .result)
          ▼
 sql2coq.py --dialect D [--lenient]          replay the script: CREATE / INSERT build the tables;
   (slt2coq.py for sqllogictest)             a statement outside the fragment is skipped and the
          │                                   tables it changes become unreliable; SET follows the session
          ▼
 Spec_*.v : list spec_case                   mk_case id ordered tables query expected sql
          │                                   (mk_case_limit, mk_case_error, with_dialect)
          ▼
 compile_spec.sh: coqc → Eval vm_compute in (diagnose D cases)      SpecRunner.v
          │   check_case: build_db, eval_query_list under dialect_of D, vs_client cells,
          │   ordered / unordered / ties_ok / sub-bag for LIMIT / error_ok
          │   a file over FILE_TIMEOUT is split (split_cases.py) and compiled case by case
          ▼
 log: failing cases "id | sql | expected ... | got ..."  ──summary.py──▶ CONFORMANCE_SUMMARY.md
```

The principle: a statement which is not in the fragment (an unknown function, an unsupported type, a construct
which is not formalised) is **skipped, never approximated**; a table changed by a skipped statement is marked
unreliable and the queries which read it are skipped too. A failure is therefore a disagreement between the model and
the engine, and a pass is a query whose result the model reproduces. The same cases run under another dialect fail
(for instance 21 of the first 71 OceanBase cases fail under PostgreSQL), so the harness discriminates.

### 11.2 The components

| File | Role |
|---|---|
| [sql2coq.py](../../tools/spec/sql2coq.py) | lexer, parser and translator of SQL to the constructors of `SqlFullSyntax.v`, and the replay of the scripts (`--dialect`, `--eval-dialect`, `--lenient`, `--outdir`); case identifiers are `file:hash` (SHA-1 of the statement, TODO 9.20) |
| [slt2coq.py](../../tools/spec/slt2coq.py) | the same for sqllogictest (`skipif` / `onlyif` directives, `I` / `R` / `T` result types, hashed results skipped) |
| [SpecRunner.v](../../src/testing/SpecRunner.v) | `spec_case`, `build_db`, `run_rows`, `check_case`, `failures`, `diagnose` |
| [SltRunner.v](../../src/testing/SltRunner.v) | `slt_case`, `slt_ok`, `slt_diagnose` |
| [compile_spec.sh](../../tools/spec/compile_spec.sh), [split_cases.py](../../tools/spec/split_cases.py) | compile a file of cases, and split it case by case when it goes over `FILE_TIMEOUT` (`CASE_TIMEOUT` per case) |
| [run.sh](../../tools/spec/run.sh), [suite_run.sh](../../tools/spec/suite_run.sh), [pg_run.sh](../../tools/spec/pg_run.sh), [run_slt.sh](../../tools/spec/run_slt.sh) | the runners of the suites |
| [pg2result.py](../../tools/spec/pg2result.py), [oradoc2result.py](../../tools/spec/oradoc2result.py) | PostgreSQL's `expected/*.out` and the Oracle-mode examples of the OceanBase documentation in the result format |
| [summary.py](../../tools/spec/summary.py) | the table of [CONFORMANCE_SUMMARY.md](../CONFORMANCE_SUMMARY.md) from the logs |
| [engine_bugs/](../../tools/spec/engine_bugs/) | confirmed logic bugs of engines as regression cases ([ENGINE_BUGS.md](../ENGINE_BUGS.md)) |
| [live_diff.py](../../tools/spec/live_diff.py) | differential testing against a live engine (random tables and queries, checked by the extracted interpreter) |
| [test_sql2coq.py](../../tools/spec/test_sql2coq.py) | the regression tests of the translator (in CI) |

### 11.3 How a case is judged

`check_case` ([SpecRunner.v](../../src/testing/SpecRunner.v)) builds the database of the case, evaluates the query
under the dialect of the case (`sc_dialect`, set by `with_dialect` when the script changed its session), turns each
value into the cell the client shows (`vs_client`), and compares:

- an unordered result as a bag (`match_unordered`);
- an ordered result row by row, or else as one of the orders which `allowed_ordered` permits (`ties_ok`: peers of the
  sort in any order, a `LIMIT` cutting the last group);
- a `LIMIT` without `ORDER BY` as any sub-bag of the right size (`sub_bag`);
- a case where the engine reported an error must be rejected by `accepted_by` or fail in the model (`error_ok`).

A cell matches its text by `value_ok`: NULLs, numbers as numbers, decimals and other values as texts.

### 11.4 Running the suites

The checkouts of the engines' test suites are not in the repository (their licences do not allow it, or they are
large); the generated Coq files go to untracked folders of `src/testing/` (`spec/`, `suite_NAME/`, `pgspec/`,
`spec_slt/`). The library must be built first (`make`).

```
tools/spec/run.sh      /path/to/oceanbase OceanBaseMySQL                  # OceanBase mysql_test
tools/spec/suite_run.sh MySQL   mysql   /path/to/mysql-server/mysql-test/r/*.result
tools/spec/suite_run.sh MariaDB mariadb /path/to/server/mysql-test/main/*.result
tools/spec/suite_run.sh TiDB    tidb    /path/to/tidb/tests/integrationtest/r/*.result
tools/spec/pg_run.sh   /path/to/postgres [select union ...]               # PostgreSQL regression tests
tools/spec/run_slt.sh  /path/to/sqllogictest mysql MySQL 300 FILES...      # sqllogictest
tools/spec/engine_bugs/run.sh                                             # the engine bugs
python3 tools/spec/summary.py LABEL:DIALECT:LOG[:seq] ...                 # the summary table
```

Environment variables: `JOBS` (parallel files), `FILE_TIMEOUT`, `CASE_TIMEOUT`, `MEM_KB` (memory per file for
`suite_run.sh`), `LINES_MAX`.

### 11.5 Results

From [CONFORMANCE_SUMMARY.md](../CONFORMANCE_SUMMARY.md) (generated by `summary.py`; the runs of PR 76):

| Suite | Dialect | Translated | Failing | Not run | Pass |
|---|---|---|---|---|---|
| OceanBase test suite (run 25) | `OceanBaseMySQL` | 773 | 0 | 0 | 773 |
| PostgreSQL regression tests (run 18) | `PostgreSQL` | 524 | 1 | 1 | 522 |
| MariaDB mysql-test, 44 files (run 11) | `MariaDB` | 447 | 2 | 36 | 409 |
| TiDB integrationtest (run 8) | `TiDB` | 2739 | 86 | 14 | 2639 |
| MySQL mysql-test (run 9) | `MySQL` | 1591 | 59 | 0 | 1532 |

"Not run" counts the cases whose compilation stopped at the time or memory limit. The failures left are explained in
[CONFORMANCE.md](../CONFORMANCE.md) and in [TODO.md](../TODO.md) 9.9 and 9.25: PostgreSQL `numeric:996` (numbers of
131072 digits), MariaDB `win_avg`, `win_sum` (MariaDB's incremental aggregates over a moving frame round
differently), and in TiDB and MySQL mostly constructs that the newly followed session changes expose
(`STR_TO_DATE` formats, TiDB's `TIMESTAMP` literals, session state).

Other evidence, from [CONFORMANCE.md](../CONFORMANCE.md):

- **sqllogictest**: `test/evidence` (128 queries for SQLite, 88 for the others), 24 scripts of `random/expr` (9600
  queries per dialect) and 15 scripts of `random/select`, `aggregates`, `groupby`, `index/*` (7200 per dialect, not
  run for OceanBase), for SQLite, PostgreSQL, MySQL and OceanBase MySQL mode: 0 failures in each cell.
- **OceanBase Oracle mode**, the examples of its documentation: 172 translated, 122 pass; the 50 others are listed
  with their reason (precision of `NUMBER` for irrational results, `TO_CHAR` format models, pages which are not one
  script).
- **Live engines** (`live_diff.py`): PostgreSQL 16.15, SQLite 3.45 and MariaDB 10.11, 1000 queries each: 915, 906
  and 909 translated, 0 differences.
- **Engine bugs** ([ENGINE_BUGS.md](../ENGINE_BUGS.md)): 6 confirmed logic bugs of TiDB, MariaDB and MySQL whose
  correct result is stated by a fix or by the developers; the model gives the correct result for the 4 which are
  replayed (the other 2 use column types which are not modelled).

The runs found and fixed defects of the model which the hand-written examples had missed; the list is at the end of
[CONFORMANCE.md](../CONFORMANCE.md) ("What this found") and in [ITERATIONS.md](../ITERATIONS.md).

## 12. Tools

- **Extraction** ([tools/extraction](../../tools/extraction/)). [build.sh](../../tools/extraction/build.sh)
  extracts the semantics, the dialects and `SpecRunner.diagnose` with the compiled cases of `src/testing/spec` to
  OCaml, compiles them with `ocamlopt`, and runs them: the failing cases must be those which `vm_compute` gives.
  [build_lib.sh](../../tools/extraction/build_lib.sh) extracts a library (`run_rows`, `result_text`, `diagnose`,
  the dialects by name, the constructors of [vocab.txt](../../tools/extraction/vocab.txt));
  [term2ml.py](../../tools/extraction/term2ml.py) translates a term of the translator to OCaml over that library;
  [check_terms.py](../../tools/extraction/check_terms.py) checks it on compiled conformance files;
  [fix_weak.py](../../tools/extraction/fix_weak.py) annotates weak types of the extracted code.
- **Command-line runner** ([sqlfs_run.py](../../tools/sqlfs_run.py)):
  `tools/sqlfs_run.py --dialect MySQL --table t=data/t.csv "SELECT ..."` runs a query on CSV tables in the model and
  prints the rows as the dialect's client does (with `--extracted LIBDIR`, natively through the extracted library).
- **Printer and round trip** ([sqlprint.py](../../tools/spec/sqlprint.py)): prints the parser's tree back to SQL and
  checks parse(print(parse(s))) = parse(s) on [roundtrip_samples.sql](../../tools/spec/roundtrip_samples.sql).
- **Function catalogues and provenance** ([tools/functions](../../tools/functions/)): `catalogue.py` and
  `closeout.sh` (section 8.5); `check_provenance.py` (section 3; `--write` regenerates
  [INDEX.md](../functions/INDEX.md)).
- **Generated documents**: [gen_dialect_tables.py](../../tools/docs/gen_dialect_tables.py) writes
  [DIALECT_TABLES.md](../DIALECT_TABLES.md) by asking Coq which dialects have each name and construct;
  [gen_collations.py](../../tools/collation/gen_collations.py) writes `CollationData.v` from the collation tables of
  MariaDB and MySQL.

## 13. The other documents

| Document | Content |
|---|---|
| [README.md](../../README.md) | overview, main results, repository map, checks |
| [SQL_COVERAGE.md](../SQL_COVERAGE.md) | the audit of the original formalisation (A1 to A8) and what `SqlFull.v` added |
| [DIALECTS.md](../DIALECTS.md), [DIALECT_TABLES.md](../DIALECT_TABLES.md) | the dialects, their differences and sources; the computed tables |
| [CONFORMANCE.md](../CONFORMANCE.md), [CONFORMANCE_SUMMARY.md](../CONFORMANCE_SUMMARY.md) | the conformance method, every run and its failures; the summary table |
| [ENGINE_BUGS.md](../ENGINE_BUGS.md) | engine logic bugs as regression cases |
| [OPEN_ISSUES.md](../OPEN_ISSUES.md) | design questions and their resolutions (I1 to I12, D1) |
| [CHECKLIST.md](../CHECKLIST.md) | the checklist of what a complete semantics of SQL queries needs |
| [TODO.md](../TODO.md) | the plan by phases (1 to 9) and the status of each item |
| [ITERATIONS.md](../ITERATIONS.md) | the log of the audit iterations (27 entries) |
| [guides/](../guides/) | how to add a dialect; how to read a semantic rule |
| [closeouts/](../closeouts/) | the function catalogue of each engine compared with the model |
| [functions/](../functions/) | the provenance of every function, predicate and aggregate, by family |

Some older passages were not updated when later work changed the facts; the code is the reference. Known ones: the
header of `SqlFull.v` (errors as NULL, before TODO 1.1); "What the value-level models do not do" and "Plan" at the end
of `DIALECTS.md` (written before the floats, integer ranges, errors and dates were modelled); "Not covered" of
`SQL_COVERAGE.md`; the unchecked items of section F of `CHECKLIST.md` which `OPEN_ISSUES.md` marks resolved (I2, I4,
I5); I7 of `OPEN_ISSUES.md` says a recursion beyond `rec_fuel` returns the rows of its first steps, while
`rec_loop` now adds a failed row.

## 14. What is trusted

- **The Coq kernel** (8.15) for the theorems; the 60 results of `Assumptions.v` use no axiom, the 6 of
  `AssumptionsExt.v` only functional extensionality.
- **The computation** (`vm_compute`) for the examples and the conformance runs; the extracted interpreter adds the
  extraction and the OCaml compiler, and is checked to give the same failing cases as `vm_compute`.
- **The models of the dialects** are definitions, not theorems: each entry of the tables cites its source
  (`docs/functions`), and conformance runs are evidence of their fidelity, not proof. Where the source of an engine is
  not open (Percona, PolarDB, OceanBase Oracle mode's parser), the model rests on documentation, as
  [DIALECTS.md](../DIALECTS.md) says.
- **The translator** (`sql2coq.py`) is not verified. Its design limits the harm: what it does not understand is
  skipped, never approximated, and it is covered by `test_sql2coq.py` and the round trip of `sqlprint.py`.
- **Not modelled** (by choice or not yet): the order of a stored table depends on its column names (I11); the
  value of a bare column in SQLite, MariaDB and OceanBase; time zones other than UTC; characters beyond U+02FF in
  collations; numbers of 131072 digits; data-modifying statements, which only the replay of the harness applies.

## 15. State and what changes next

**Version v1.0.0** (2026-12-12). SQLMRLab froze its syntax boundary and ran its experiments again from the frozen
state. The version names SQLMRLab `d7869a1`, ValScope `a3c334d` and this library at `dd19df3` (the code that
`c04207c` merged); the tag `v1.0.0` marks that commit here, made by SQLMRLab's `ops/experiments/tag-freeze.sh`,
which tags the three repositories at once. Nothing in this library changed for it. In that run (SQLMRLab's
`ops/results/20261212-1633-run-all`; its `doc/experiments-2026-12.md`, "The frozen run of 2026-12-12") the rows that
`eval_squery` gives through SQLMRLab's evaluator agreed with the rows of every compared statement: 4,872 statements
of phase B of E2 on MySQL 8.4.13, MariaDB 13.0.2 and TiDB 8.5.8, with 0 differences (61 over the bound of 2 s). The
records `MySQL84`, `MariaDB` and `TiDB8_5` are those of this commit. Later work goes on `feature/pipeline-dev`.

**State at `c04207c`** (December 2026; the code of `dd19df3`). Merged into `feature/pipeline-dev` since `9773c5f`:

- #83: `window_arg` and `window_result`: the MySQL family rounds the `DECIMAL` arguments and results of window
  functions to their scale (`AVG(y) OVER ()` of -1, 0, 0 is -0.3333 in MySQL and -0.333333333 in MariaDB); the
  dialect records of the tests get the fields.
- #84: TiDB 8.5 without `INTERSECT ALL`, `EXCEPT ALL` and `FULL OUTER JOIN`, and `LATERAL` only from the development
  version; `TiDB8_5`; `DIALECT_TABLES.md` follows.
- #85: `tmp_store` and `merge_subquery_items`: a materialized derived table, common table expression or set
  operation rounds a `DECIMAL` to its scale in the MySQL family (section 6.7); `Test_Materialize.v`.
- #86: `LIKE` and `REGEXP` take the collation of an operand that has one (section 8.3).
- #87: `tmp_dedup`: TiDB's temporary tables by their shape (section 6.2).

Each of them was asked for by SQLMRLab. **SQLMRLab's use** (at SQLMRLab `bed56dd`, which locks `dd19df3`): besides
what is said below, its agreement with `SqlFull.v` covers `LIKE` and `REGEXP` (it proves that `Regex.m` and
`Regex.search` agree with its own matcher on the patterns of its texts, `RxMatch.v`) and decimals at the query level,
it proves its pair rules on `eval_squery` (windows over a whole partition, `ANY_VALUE`, grouped correlated subqueries,
`ORDER BY ... LIMIT`), and it builds world classes from the records of TiDB (with the agreement, under a premise on
the shape of derived tables that follows `tmp_dedup`) and of SQLite (shown empty). A change to the fields above, to
`squery_merges`, or to the records `MySQL84`, `MariaDB`, `TiDB` and `SQLite` would have to be followed by those
proofs in SQLMRLab. The next items below are unchanged.

The paragraphs below describe the state at `9773c5f`, as they were written.

**State at this commit** (`9773c5f`, the documentation merged by pull requests #80 and #81 over the code of
`79e0829`): the last merged work on the code is PR 76 (TODO phase 9: the session changes followed by the harness,
`WITH RECURSIVE` in the translator, MySQL functions, static errors, stable case identifiers, UTF-8 strings up to
U+02FF), with two additions to [OPEN_ISSUES.md](../OPEN_ISSUES.md) I12 (MySQL 8.4.13 behaviours met by SQLMRLab's
bridge) and to [AGENTS.md](../../AGENTS.md). Since then I12 also lists the candidate defects of MySQL 8.4.13 that
SQLMRLab found later on its path of canonical texts (its group 4). No work on this repository is in flight.

**SQLMRLab's use** (at SQLMRLab `3167ef9`; section [1](#1-what-the-library-is)): its agreement with `SqlFull.v`
now covers strings of the binary collation and value queries, in the MySQL 8.4 and the MariaDB records, and its
runs evaluate `SqlFull.v` with a faster evaluator proved equal to `eval_squery` by `ind_q`. Nothing here changed
for this. A change to `eval_squery`, to the records `MySQL84` and `MariaDB`, or to `ind_q` would have to be
followed by those proofs in SQLMRLab.

**Next**, from [TODO.md](../TODO.md) phase 9 and [OPEN_ISSUES.md](../OPEN_ISSUES.md):

- coverage of the runs: other character sets (`SET NAMES latin1`, 9.1b), transactions and table changes in the replay
  (9.3, 9.4), parser gaps (9.5), constructs the translator does not write yet (9.6), files over the memory limit
  (9.8);
- failures the model can fix: `GREATEST` in a numeric context, `STR_TO_DATE` (9.9b), static errors (9.10), TiDB's
  doubles (9.12), the TiDB cases exposed by 9.1 (9.25);
- model and proofs: typed NULLs in the relation theorems (9.14), MariaDB's incremental aggregates (9.15), long numbers
  (9.16), the ledger gaps of I9 (9.17), DuckDB then CockroachDB (9.18, D1);
- maintenance: an explicit representation of the special `numeric` values (9.19), a conformance smoke test in CI
  (9.22), splitting `sql2coq.py` (9.23);
- I12: compare the MySQL dialect with the MySQL 8.4.13 behaviours found by SQLMRLab (the types of the columns of set
  operations, the grammar, eight candidate engine defects met by its bridge and four met later on its path of
  canonical texts).

When SQLMRLab moves its submodule pointer past new work here, this handbook, the web page and the slides should be
updated from the new state of the documents named above.
