# The collections of OceanBase: arrays, maps and vectors

OceanBase CE 4.4.2.1 (MySQL mode, tag `v4.4.2_CE_BP1`, build `8cf64ed`) has three collection types: `ARRAY(t)`
(also written `t[]` and `ARRAY<t>`, nested up to six levels), `MAP(k,v)` and `VECTOR(n)`. This file describes how the
model represents them (the core, merged first) and how their functions are modelled by five independent groups.
Every behaviour below was checked on the server (`oceanbase/oceanbase-ce:latest`, 4.4.2.1), against the archived
documentation (`oceanbase-doc` at `V4.4.2`, `en-US/700.reference/500.sql-reference`, folders
`950.array-functions-of-mysql-mode`, `980.map-functions-of-mysql-mode` and the vector functions) and against the
source at the tag (`deps/oblib/src/lib/udt/` for the types, `src/sql/engine/expr/ob_expr_array*.cpp`,
`ob_expr_map*.cpp`, `ob_expr_vector*.cpp`, `ob_array_expr_utils.cpp` for the functions).

## The core

### The value

`Value_A : option (string * list value) -> value` of `src/data/proof_of_concept/Values.v`:

- `Value_A None` is the NULL of a collection;
- `Value_A (Some (t, l))`: `t` is the type as `DESC` prints it (`ARRAY(BIGINT)`, `ARRAY(ARRAY(INT))`,
  `ARRAY(VARCHAR(262144))`, `MAP(BIGINT,VARCHAR(262144))`, `VECTOR(3)`), `l` its elements:
  - an array or a vector: its elements in order; an element is a value of the element type (`Value_Z` for the
    signed integers, `Value_I (z, 1)` for `BIGINT UNSIGNED`, `Value_F` for `DOUBLE` and `FLOAT` (binary32 tag),
    `Value_string` for `VARCHAR`), a NULL element is the NULL of that kind (`elem_null`), a nested array is a
    `Value_A`;
  - a map: the two arrays `[keys; values]`, as `ObMapType` keeps them; the keys are distinct (the last value of a
    key wins: `map(1,'a',1,'b')` is `{1:"b"}`) and in ascending order (`map('b',1,'a',2)` is `{"a":2,"b":1}`).

The structural order of the values (`value_compare`, used by `DISTINCT`, grouping and the set operations of the
model) compares two collections by their types, then by their elements in the lexicographic order (`comparelA`); it
is now a `Fixpoint`, and the three laws of `OVal` are proved by an induction which goes into the elements
(`value_ind_coll`, `value_compare_eq_ok`, `value_compare_lt_trans`, `value_compare_lt_gt`). No axiom.

`type_of_value` gives `type_string`; the static type of `Typing.v` is the new `ST_Coll`.

### The text

`text_of` (`ValueKit.v`) prints a collection as `ObArrayFixedSize::print`, `ObArrayBinary::print`,
`ObArrayNested::print` and `ObMapType::print` do: `[1,2,NULL]`, `["a","b"]`, `[[1,2],[3]]`, `{1:"a",2:"b"}`, no
spaces; a string element is between double quotes, where only a double quote is escaped (by a backslash; `\`, tabs
and newlines are written as they are); a number is written as the dialect writes it alone (the doubles and floats
by `ob_gcvt`, as at the top level: `[0.0000001]`, `[1.2345678901234568e17]`, `[1e20]`).

### The constructor and the comparison (`src/data/dialects/ObCollections.v`)

- `ARRAY(e1, ..., en)` and `[e1, ..., en]` (`ob_array`): the element type is that of the arguments
  (`join_elem_type`, after `ObArrayExprUtils::deduce_array_element_type`): the NULLs do not count, integers give
  `BIGINT` (`BIGINT UNSIGNED` when unsigned), decimals and doubles `DOUBLE`, floats `FLOAT`, strings
  `VARCHAR(262144)`; a string wins over a double, a double over a float, a float over an unsigned integer
  (`array(1, 'a', 1.5)` is `["1","a","1.5"]`); `TINYINT UNSIGNED` when every argument is NULL; arrays give the array
  of their type; arrays mixed with scalars are an error ("Invalid data type for the operation"), so is a date
  ("array element type not supported"). `array()` is a syntax error.
- `=`, `!=`, `<>` and `a IN (b)` (`coll_eq3`, wired by `ob_coll_pred` of `OceanBase.v`): the elements of both
  sides are converted to the element type of the two, then compared one by one; two NULL elements are equal; the
  strings are compared byte by byte (`array('a') = array('A')` is 0); NULL when a side is NULL.
- `<`, `<=`, `>`, `>=`, `<=>` with a collection, and `IN` with more than one element, are errors
  (`coll_cmp_error`, in `vs_pred_error`).

### The probes

`tools/spec/oceanbase/probe.py --scripts NAME.test --out tools/spec/oceanbase/4.4.2.1` runs a script of
`tools/spec/oceanbase/` on a live server (`docker run -d -p 2881:2881 -e MODE=mini oceanbase/oceanbase-ce:latest`,
user `root@test`, no password) and records `4.4.2.1/NAME.result`; `gen_cases.py NAME > src/testing/Test_OB442_NAME.v`
(add the file to `src/_CoqProject`) translates its queries with `sql2coq.py` and checks them under `OceanBaseMySQL`:
the cases where the model and the server differ are exactly those of `NAME.known` (statement, tab, reason). The
translator does not read exponent literals (`1e0`): write `CAST('1e0' AS DOUBLE)`.

The core: `collections-core.test` (22 queries), no difference (the floats are written as the server writes them
since group 1).

### What group 1 added to the core

- Element types: a boolean is an `INT` (`array(true)` is `ARRAY(INT)`); two different integer types give `BIGINT`, an
  unsigned integer beyond it being clamped (`array(18446744073709551615, -1)` is `[9223372036854775807,-1]`).
- The floats: a `FLOAT` is written with 6 significant digits at the top level (`vs_client` of `OceanBaseMySQL`), in
  an array and in the text of an element (`ob_flt_text` of `ValueKit.v`, after `ob_gcvt` with `OB_GCVT_ARG_FLOAT`);
  `CAST(x AS FLOAT)` is a binary32 float (`cast_float`, `sql2coq.py` emits it for OceanBase only).
- The conversion of a string to an array (`ob_coll_of_text` of `ObCollections.v`): the relaxed JSON parser of the
  server, then each item converted to the element type (`json_elem`); it gives `'[1,2]' = array(1,2)` (the string
  takes the type of the array) and the values of an array column (`INSERT` of `'[1,2]'`).
- `=` of arrays of arrays: their element types are joined level by level (`join_elem`), and `conv_elem` converts an
  array to an array type of the same depth (`[[1]] = [[1.0]]` is 1, `[[1]] = [1]` an error).
- Array columns in `sql2coq.py`: `INT[]`, `ARRAY(INT)`, `ARRAY<INT>`, `VARCHAR(10)[]`, `INT[][]` (with the type
  which `DESC` writes); a string literal inserted into one becomes `ob_coll_of_text "ARRAY(INT)" "..."`.
- A string element of an array has the binary collation (`element_at(['x'], 1) = 'X'` is 0).

Not modelled: the length of the `VARCHAR` of the type of an array built from strings of known length
(`array_append([1], 'a')` is an `ARRAY(VARCHAR(20))` on the server, `ARRAY(VARCHAR(262144))` in the model, which
only `DESC` of a table created from it shows), and the element type of an array of a `TINYINT`, `SMALLINT` or `INT`
column (the model keeps no width for the integers of the MySQL family: the elements are the same, the type is
`BIGINT`).

## The groups

Each group owns its file, its script, its `.known` and its test, so the groups do not edit the same files:

| Group | File (table) | Script | Names of the catalogue |
|---|---|---|---|
| 1. Constructors, conversions and access (done: 89 queries, no difference) | `ObCollBuild.v` (`ob_coll_build_funs`) | `collections-build.test` | `array`, `element_at`, `cardinality`, `array_length`, `array_to_string`, `string_to_array`, `array_range`, `array_append`, `array_prepend`, `array_concat`, `array_slice` (and `reverse` of an array, `CAST(x AS FLOAT)`) |
| 2. Search, set, aggregate and arithmetic of arrays (modelled) | `ObCollSet.v` (`ob_coll_set_funs`, `ob_coll_set_agg`, `ob_coll_set_table_fun`) | `collections-set.test` | `array_contains`, `array_contains_all`, `array_overlaps`, `array_position`, `array_distinct`, `array_remove`, `array_compact`, `array_sort`, `array_union`, `array_intersect`, `array_except`, `array_sum`, `array_avg`, `array_min`, `array_max`, `array_difference` |
| 3. Maps (done: 101 cases, no difference) | `ObCollMap.v` (`ob_coll_map_funs`) | `collections-map.test` | `map`, `map_keys`, `map_values` |
| 4. Lambdas (done: 67 queries, 4 known differences) | `ObCollLambda.v` (`ob_coll_lambda_funs`) | `collections-lambda.test` | `array_map`, `array_filter`, `array_sortby`, `array_first` |
| 5. Vectors | `ObVector.v` (`ob_vector_funs`) | `collections-vector.test` | `cosine_distance`, `cosine_similarity`, `inner_product`, `inner_product_similarity`, `negative_inner_product`, `l1_distance`, `l2_distance`, `l2_similarity`, `l2_squared`, `vector_dims`, `vector_norm`, `vector_distance`, `vector_similarity` |

`OceanBase.v` puts the five tables before its own functions (`ob_coll_funs`); the `base` of a group is the tables of
the later groups, then the table of the dialect (`table_then`), for an entry which completes an existing name
(`reverse`, `+`) and must keep its behaviour on the other values: the `+` of arrays (group 2) hands a vector operand
on to the `+` of vectors (group 5), which hands the scalars on to that of the dialect. The
rules of `tools/functions/catalogue.py` mark the names of each group `planned`; a name becomes modelled when it is
in its table (regenerate `docs/closeouts/OceanBaseMySQL.md` with `tools/functions/closeout.sh`). The internal
functions of the vector indexes (`vec_*`) stay excluded.

What each group also owns, besides its names:

1. The element types and conversions of the constructor beyond the core (`TINYINT`, `SMALLINT`, `INT` columns,
   `array(true)` is `ARRAY(INT)` on the server), the floats (OceanBase prints a `FLOAT` with 6 significant digits,
   `CAST(16777217 AS FLOAT)` is `16777200`, at the top level too: the one difference of the core), the conversion of
   a string to a collection (`'[1,2]' = array(1,2)` is 1, an `INSERT` of `'[1,2]'` into an `ARRAY(INT)` column),
   array columns in `CREATE TABLE` (`INT[]`, `ARRAY(INT)`, `ARRAY<INT>`) in `sql2coq.py`, `reverse` on an array.
2. `array_agg` (aggregate), `unnest` (table function), `ANY` (`1 = ANY([1,2])`), the arithmetic of arrays (`[1,2] +
   [3,4]` is `[4,6]`). Modelled: the common type of the search and set functions (`calc_join`: a string wins, two
   integers give `BIGINT`, the rest `DOUBLE`; a searched decimal is a `FLOAT` up to 9 digits), the orders of
   `array_distinct`, `array_intersect` and `array_except` (which differ for arrays of arrays), the checked sums and
   differences, `+`/`-` in the common type and `*` in `FLOAT`; `array_agg` is in the aggregates of
   `OceanBaseMySQL` (the translator reads `array_agg (e ORDER BY k)` and skips an `array_agg` over a table without
   `ORDER BY`: the model does not keep the order of the rows), `unnest` in its table functions, and `e = ANY (a)` is
   translated to `array_contains (a, e)`. The constructor joins arrays of arrays of different element types
   (`join_types_n` of `ObCollections.v`: `[[2],[1.0]]` is an `ARRAY(ARRAY(DOUBLE))`, `[[1],['a']]` an
   `ARRAY(ARRAY(VARCHAR(262144)))`). `collections-set.test`: 147 queries (15 of them held out, written after the
   model), no difference.
3. `map(k1, v1, ...)`, map columns, `=`/`!=` of maps (insensitive to the order of the keys), and the statements on
   collections which are errors on the server: `ORDER BY`, `GROUP BY`, `MAX` of a collection ("Invalid data
   type for the operation", "Invalid argument"), the type of a column of `UNION` of arrays (`array(1) UNION
   array('x')` is `ARRAY(VARCHAR(262144))`). Done (`collections-map.test`, 101 cases with 21 held-out probes, no difference):
   - `map` sorts its keys (numbers by value, strings byte by byte, NULL first) and keeps the last value of a key;
     `map_keys` and `map_values` give the two arrays; the errors follow the order of `deduce_element_type`;
     an array of maps is an error (`ob_array`); the arrays of `ARRAY` and the array values of `MAP` are joined
     level by level (`join_elem` in `join_elem_type`: `array([1], ['x'])` is `[["1"],["x"]]`);
   - the equality of two maps of different types converts the keys and the values to the type of the two
     (`elems_eq`, `coll_eq` of `ObCollections.v`): `map(1,2) = map('1',2)` is 1;
   - a new field of the dialect of `SqlFull.v`, `key_error : value -> bool`, marks the keys which `ORDER BY`,
     `GROUP BY` and the windows cannot sort or group (`key_fails`; the rows with such a key fail, like those
     with an error); `dialect_of` takes it from the new field `vs_key_error` of the record of a dialect,
     `fun _ => false` for every dialect but OceanBase's (`ob_sort_key_error`; definitionally false, so that the
     proofs over the other dialects need no case on the values); the theorems which assume a dialect without errors
     (`sql_full_agree2`, `sql_full_agree3`, `sql_full_alg2`, `sql_full_alg3`) assume `key_error` false too;
   - the aggregates of a collection (`ob_coll_agg`), the type of a column of a set operation (`ob_coll_unify`
     in `vs_unify`) and the identity of two collections (`ob_coll_canon` in `vs_canon`: the numbers by value);
   - map columns in `CREATE TABLE` and the `INSERT` of their text (`'{1:"y"}'`) in `sql2coq.py` (`coll_type`,
     `coll_value`), for integer and `VARCHAR(n)` keys and values (the array columns are group 1's);
   - not modelled: the server rejects these statements when it compiles them, so on an empty table too, and
     accepts them on a constant key (`SELECT array(1) ORDER BY 1`); `COUNT(DISTINCT c)` and `c IN (SELECT ...)`
     of a collection (errors).
4. The lambda syntax `(x) -> e`, `(x, y) -> e` in the AST of `SqlFull.v` and in `sql2coq.py`, and its evaluation. Done: the
   expression `E_Lambda f xs body args` of `SqlFull.v` evaluates `args`, reads the tuples of the i-th elements
   from the table function `lambda_rows` (`"->"`) of the dialect, evaluates `body` once for each tuple in an
   environment whose first slice holds the parameters, and calls `f` with the number of arrays, the arrays and the
   values of the body. Its use `U_Lambda f n` asks the dialect for `f` with `n + 1` arguments; a lambda with equal
   parameters, a number of parameters other than the number of arrays, or a subquery or an aggregate in its body
   uses `F_Lambda_Invalid`, which no engine supports. The congruence, scope and renaming theorems cover it.
   `sql2coq.py` parses `x -> e` and `(x, y) -> e` as the first argument of the four functions (OceanBase only),
   and `sqlprint.py` prints them back. Not modelled (`collections-lambda.known`): the static type of a lambda whose
   body is the literal `NULL` (`array_filter` and `array_first` are NULL on the server), and the `VARCHAR(262144)`
   type of a string parameter (`CONCAT` of one with a column is "Column length too big" on the server).
5. `VECTOR(n)` (elements `FLOAT`, binary32), the conversion of `'[1,2]'` to a vector, the arithmetic of vectors, and
   the distances (doubles: `l2_distance('[1,2]','[3,4]')` is `2.8284271247461903`). Done: `ObVector.v` models the
   float steps of the AVX2 loops of the source (and the AVX-512 normalization of the similarities) with `IEEE.v`,
   the strict and lenient conversions of arrays and texts, `VECTOR(n)` columns, `+`/`-`/`*` and `=` of vectors;
   `collections-vector.test` (165 queries, 16 held out) agrees with the server in every case
   (`docs/functions/oceanbase.md`).

Each group merges into `feature/pipeline-dev` of `FMClub/sqlfs` after the local CI, then ports its change to
`rocq/sqlfs/` of SQLMRLab (whose copy of the library has diverged: port by hand, then build every library of
`rocq/build.py`).
