# Functions of the MySQL mode of OceanBase

The record `OceanBaseMySQL` (`src/data/dialects/OceanBase.v`) is the record of MySQL with the default session of
OceanBase (`utf8mb4_general_ci`, `sql_mode` without `ONLY_FULL_GROUP_BY`, time zone `+08:00`), whose table of
functions `ob_my_funs` adds the functions which OceanBase has and MySQL does not, and corrects those where OceanBase
differs. Each row was checked on OceanBase CE 4.4.2.1 (Docker image `oceanbase/oceanbase-ce:4.4.2.1-101000022026050611`,
tag `v4.4.2_CE_BP1`, build `8cf64ed5`) on 2026-12-19: the queries are in `tools/spec/oceanbase/values.test`, the
answers of the server in `tools/spec/oceanbase/4.4.2.1/values.result`, and `src/testing/Test_OceanBase442.v` checks
that the model gives every one of them. The sources are the files `src/sql/engine/expr/ob_expr_*.cpp` of the tag;
the pages are those of the MySQL-mode functions of the 4.4.2 documentation.

| Function | Semantics | Source |
|---|---|---|
| `nvl` | `IFNULL` | `ob_expr_nvl.cpp`; page `nvl` |
| `lnnvl` | 1 when the condition is false or unknown, 0 when it is true | `ob_expr_lnnvl.cpp` |
| `ora_decode` | Oracle's `DECODE`: the first result whose search value equals the expression (two NULLs are equal); the comparison is that of the type of the first search value; numeric results take the largest scale | `ob_expr_oracle_decode.cpp` |
| `ora_trunc` | Oracle's `TRUNC`: a datetime truncated to the unit of the format (`DD` by default, `MM`, `YYYY`, `Q`, `DAY`, `HH`, `MI`); a number truncated to the integer part of the digits, without trailing zeros | `ob_expr_oracle_trunc.cpp` |
| `pad` | `PAD (s, p, n)`: `s` padded on the right with `p` to `n` characters when shorter; an empty `p` gives NULL | `ob_expr_pad.cpp` |
| `split_part` | the parts `start` to `end` of a string cut at a delimiter (compared under the collation), from the end when both are negative | `ob_expr_split_part.cpp`; page `split_part` |
| `int2ip` | the dotted text of an integer of `[0, 2^32)` | `ob_expr_int2ip.cpp`; page `int2ip` |
| `ip2int` | the integer of a dotted address: three dots, at most 15 characters, `inet_aton` of glibc | `ob_expr_ip2int.cpp` |
| `url_encode` | the bytes of the text but `A-Z a-z 0-9 - _ . ~` as `%XX` | `ob_expr_url_codec.cpp`; page `url_encode` |
| `url_decode` | the decoding of `%XX`; an incomplete or invalid escape is an error | `ob_expr_url_codec.cpp`; page `url_decode` |
| `get_format` | the format strings of `DATE`, `TIME`, `DATETIME`, `TIMESTAMP` for `USA`, `JIS`, `ISO`, `EUR`, `INTERNAL` | `ob_expr_date_format.cpp` (`ObExprGetFormat`) |
| `timestampadd` | a string: the datetime plus `n` units; `MONTH` keeps the day in the month, `QUARTER` and `YEAR` let it run into the next month | `ob_expr_timestamp_add.cpp`; page `timestampadd` |
| `to_seconds` | the seconds from the year 0 | `ob_expr_day_of_func.cpp` (`ObExprToSeconds`) |
| `yearweek` | `calc_week` of MySQL with the year of the week, modes 0 to 7 | `ob_expr_week_of_func.cpp` (`ObExprYearWeek`) |
| `time_to_usec` | the microseconds of the instant from the epoch (the session is at `+08:00`); a string which is not a datetime is the zero datetime; a number is an error | `ob_expr_time_to_usec.cpp`; page `time_to_usec` |
| `usec_to_time` | the `TIMESTAMP(6)` of a number of microseconds from the epoch | `ob_expr_usec_to_time.cpp`; page `usec_to_time` |
| `format_bytes` | `printf ("%4.2f %s")` of the double quotient by the largest unit of 1024 (`%4.2e` from 100000, `%4d bytes` below 1024) | `ob_expr_format_bytes.cpp` |
| `format_pico_time` | the same with the units `ns` to `d` of picoseconds | `ob_expr_format_pico_time.cpp` |
| `json_append` | `JSON_ARRAY_APPEND` | `ob_expr_json_append.cpp` |
| `json_member_of` | `v MEMBER OF (a)`: `v` is an element of the JSON array `a`, or is `a` | `ob_expr_json_member_of.cpp` |
| `json_query` | `JSON_QUERY (doc, path RETURNING JSON [WITH [UNCONDITIONAL \| CONDITIONAL] \| WITHOUT] [ARRAY] WRAPPER] [... ON EMPTY] [... ON ERROR])`: the JSON at `path`; `WITH WRAPPER` wraps every value in an array, `CONDITIONAL` only several; several values without a wrapper are an error handled by `ON ERROR` (`NULL`, `ERROR`, `EMPTY [ARRAY]` is `[]`, `EMPTY OBJECT` is `{}`); a lone JSON `null` is NULL; another returned type, `PRETTY` and `ASCII` are errors | `ob_expr_json_query.cpp`, `ob_expr_json_utils.cpp` |
| `json_schema_valid` | `JSON_SCHEMA_VALID (schema, doc)`: 1 when `doc` satisfies the JSON Schema (draft 4) `schema`, as the server builds and checks it: a keyword whose value has the wrong type is ignored, `type` naming no type fails, a local `$ref` replaces the other keywords of its schema (one which finds no object is ignored), a `$ref` which is not local is an error, as is a composition or a tuple of `items` with an element which is not an object; `additionalProperties` allows the keys of `properties`, `required` and `dependencies`; `integer` is a number written as an integer of the 64-bit ranges; `multipleOf` in doubles; lengths in bytes; in `uniqueItems` an integer and a double differ; a composition of empty schemas only is ignored | `ob_expr_json_schema_valid.cpp`, `ob_json_schema.cpp` |
| `json_schema_validation_report` | `JSON_SCHEMA_VALIDATION_REPORT (schema, doc)`: `{"valid": true}`, or the first failed keyword in the order of the server (`$ref`, `type`, `enum`, the keywords of the type, the members or elements, then `dependencies` with a schema, `allOf`, `anyOf`, `oneOf`, `not`) with the location in the document and in the schema (`/properties/k`, `/items/i`), and the reason the server writes (without its closing quote) | `ob_expr_json_schema_validation_report.cpp`, `ob_json_schema.cpp` |
| `json_value` | `JSON_VALUE (doc, path [RETURNING t] [{NULL \| ERROR \| DEFAULT e} ON EMPTY] [{NULL \| ERROR \| DEFAULT e} ON ERROR])`: the one scalar at `path` converted to `t` (text by default; an array or an object as its text; JSON `null` is NULL); an invalid document, several values and a failed conversion are errors handled by `ON ERROR` (NULL by default), an invalid path is always an error; numbers as the server keeps them (an integer of the 64-bit ranges, else a double); `SIGNED`/`UNSIGNED` round a double half to even and take a string of digits only, `DECIMAL(p,s)` rounds half away and is NULL on overflow, `DOUBLE`, `CHAR(n)` (NULL when longer); the other returned types are not modelled | `ob_expr_json_value.cpp`, `ob_expr_json_utils.cpp`, `ob_json_base.cpp` (`print_double`) |
| `to_char` | `TO_CHAR (x)`: the text of `x` (a string unchanged). `TO_CHAR (x, fmt)`: a number, or a string read as a number, formatted by an Oracle number format model (`0 9 , . $ B C D EEEE G L MI PR RN S TM TM9 TME U V X FM`; the checks of the elements and their places, the width with a place for the sign, `#` when the integer part does not fit, rounding half away from zero, a double written first with its shortest digits; `C` is `USD`, `L` and `U` are `$`, `D` and `G` are `.` and `,`); a date, a datetime or a time formatted by an Oracle datetime format model (the elements of `ObDFMFlag::PATTERN`, the longest which matches; names in the case of the element, padded unless `FM`; a time has the date `0000-00-00`; `FF7`-`FF9` and the time-zone elements fail, `YEAR` is not supported; at most 78 characters of format and 100 of result) | `ob_expr_oracle_to_char.cpp`, `ob_number_format_models.cpp`, `ob_time_convert.cpp` (`ob_time_to_str_by_dfm_elems`), `ob_oracle_format_models.cpp` |

Where OceanBase differs from MySQL:

- `ROUND`, `TRUNCATE` (`ob_expr_func_round.cpp`, `ob_expr_truncate.cpp`): the digits give the scale of a decimal
  result only when they are an integer literal; otherwise they are rounded (a decimal or a string half away from
  zero, a double half to even) and the result keeps the scale of the argument (`ROUND (1.2345, 2.5)` is `1.2350`).
  `ROUND` keeps at most the scale of the argument (`ROUND (1.2345, 10)` is `1.2345`). A double is rounded in doubles,
  ties to even (`ROUND (2.5e0)` is 2). The model has values, not literals: an integer column is taken as a literal.
- `UNIX_TIMESTAMP`, `FROM_UNIXTIME`, `UTC_TIMESTAMP`, `UTC_DATE`, `UTC_TIME`: the time zone of the session is
  `+08:00` (`SELECT @@time_zone`).

Not modelled: `to_pinyin` (the pinyin dictionary of the server), `bool`, `set_collation`, `cur_date`,
`connect_by_root`, `set_to_str` (not callable in the MySQL mode); the rest is listed in
`docs/closeouts/OceanBaseMySQL.md`.

## Collections: constructors, conversions and access of arrays

The functions of group 1 of `docs/COLLECTIONS.md`, in the table `ob_coll_build_funs` of
`src/data/dialects/ObCollBuild.v`. The queries are in `tools/spec/oceanbase/collections-build.test`, the answers of
the server (OceanBase CE 4.4.2.1, 2026-12-19) in `tools/spec/oceanbase/4.4.2.1/collections-build.result`, and
`src/testing/Test_OB442_collections_build.v` checks that the model gives every one of them. An integer argument is
read as a `BIGINT` (a decimal rounded, a string up to its first non-digit); an argument of the wrong kind (a scalar
for an array, a number for a string) is an error.

| Function | Semantics | Source |
|---|---|---|
| `array` | `ARRAY(e1, ..., en)` and `[e1, ..., en]`: the arguments converted to their joined element type (`ObCollections.v`); a boolean is an `INT`, two different integer types give `BIGINT` (an unsigned integer beyond it is clamped) | `ob_expr_array.cpp`, `ob_array_expr_utils.cpp` (`deduce_array_element_type`); page `array-constructor-functions` |
| `element_at` | `element_at(a, i)`: the element `i` (from 1) of `a`, NULL out of the array | `ob_expr_element_at.cpp` |
| `cardinality` | the number of scalar elements of an array, into its nested arrays (a NULL array counts for nothing) | `ob_expr_array_cardinality.cpp`, `ob_array_nested.h` (`cardinality`) |
| `array_length` | the number of elements of an array | `ob_expr_array_length.cpp` |
| `array_to_string` | `array_to_string(a, sep [, null])`: the scalar elements of `a` (into the nested arrays, a NULL array skipped) joined by `sep`, a NULL element written as `null` or left out | `ob_expr_array_to_string.cpp`; page `array-output-functions` |
| `string_to_array` | `string_to_array(s, sep [, null])`: the pieces of `s` between the `sep`s (its characters when `sep` is NULL, `s` itself when `sep` is empty, none when `s` is empty), a piece equal to `null` being NULL; an `ARRAY(VARCHAR(262144))` | `ob_expr_string_to_array.cpp`; page `array-manipulation-functions` |
| `array_range` | `array_range(end)`, `array_range(start, end [, step])`: the integers from `start` (0) to `end` excluded by `step` (1); a negative `end` alone or a zero `step` is "Invalid argument", more than 2000000 elements "Size overflow" | `ob_expr_array_range.cpp` |
| `array_append` | `array_append(a, v)`: `v` after the elements of `a`, all converted to the element type of both (two integers `BIGINT`, a string `VARCHAR`, two floats `FLOAT`, other numbers `DOUBLE`; a decimal of at most 9 digits counts as a `FLOAT`); an array must be added to an array of arrays | `ob_expr_array_append.cpp`, `ob_array_expr_utils.cpp` (`deduce_array_type`), `ob_expr_result_type_util.cpp` (`get_array_calc_type`) |
| `array_prepend` | `array_prepend(a, v)`: `v` before the elements of `a`, as `array_append` | `ob_expr_array_append.cpp` |
| `array_concat` | `array_concat(a1, ..., an)`: the elements of the arrays, converted to their joined element type; NULL when one is NULL; arrays of different depths are an error | `ob_expr_array_concat.cpp` |
| `array_slice` | `array_slice(a, offset [, length])`: `length` elements from `offset` (from the end when negative), or up to the `-length`th element from the end when `length` is negative | `ob_expr_array_slice.cpp` (`get_subarray`) |
| `reverse` | the elements of an array in the reverse order; a string as in MySQL | `ob_expr_reverse.cpp` |
| `cast_float` | `CAST(x AS FLOAT)`: the double of `x` rounded to a `FLOAT` (binary32), written with 6 significant digits (`CAST(16777217 AS FLOAT)` is `16777200`) | `ob_datum_cast.cpp`, `ob_dtoa.cc` (`ob_gcvt_strict`) |

A `FLOAT` is written with 6 significant digits at the top level and in an array (`ob_flt_text` of `ValueKit.v`,
`ob_gcvt` with `OB_GCVT_ARG_FLOAT`); a string is converted to an array by the relaxed JSON parser of the server
(`ob_coll_of_text` of `ObCollections.v`): `'[1,2]' = array(1,2)` is 1, and a string inserted into an array column
(`INT[]`, `ARRAY(INT)`, `ARRAY<INT>`, `VARCHAR(10)[]`) is converted so.

## Collections: array functions with a lambda argument

The functions of group 4 of `docs/COLLECTIONS.md`, in the table `ob_coll_lambda_funs` of
`src/data/dialects/ObCollLambda.v`. A lambda `x -> e` or `(x1, ..., xn) -> e` is the expression `E_Lambda` of
`SqlFull.v`: the arguments are evaluated, the tuples of the i-th elements of the arrays are read from the table
function `lambda_rows` of the dialect (`ob_lambda_rows`), the body is evaluated once for each tuple with the
parameters in front of the environment (a parameter hides a column of the same name; a nested lambda does not see
the parameters of the outer one), and the function receives the number of the arrays, the arrays and the values of
the body. A lambda with two equal parameters, with a number of parameters which is not the number of the arrays, or
with a subquery or an aggregate in its body is the feature `F_Lambda_Invalid`, which no engine supports. The queries
are in `tools/spec/oceanbase/collections-lambda.test`, the answers of the server (OceanBase CE 4.4.2.1, 2026-12-19)
in `tools/spec/oceanbase/4.4.2.1/collections-lambda.result`, and `src/testing/Test_OB442_collections_lambda.v` checks
that the model gives every one of them but the four of `collections-lambda.known` (the static type of a lambda whose
body is `NULL`, and the length of the `VARCHAR` of a string parameter). For all four functions an argument which is
not an array is "Invalid data type for the operation" (even when another one is NULL); then a NULL array makes the
result NULL, and two arrays of different lengths are an error.

| Function | Semantics | Source |
|---|---|---|
| `array_map` | `array_map((x1, ..., xn) -> e, a1, ..., an)`: the array of the values of `e` on the i-th elements; its element type is that of the values (a decimal becomes a `BIGINT` at scale 0, a `DOUBLE` otherwise; all NULL is `TINYINT UNSIGNED`, the default type; a date is an error) | `ob_expr_array_map.cpp`, `ob_expr_array_map_common.cpp`; page `array-manipulation-functions` |
| `array_filter` | `array_filter((x1, ..., xn) -> e, a1, ..., an)`: the elements of `a1` where `e` is a nonzero integer; `e` must be an integer (a string or a decimal is an error) | `ob_expr_array_filter.cpp` |
| `array_sortby` | `array_sortby((x1, ..., xn) -> e, a1, ..., an)`: the elements of `a1` sorted by the values of `e`, ascending, NULL keys last (numbers by value, strings byte by byte), equal keys in their order; an array key or a date is an error | `ob_expr_array_sortby.cpp` |
| `array_first` | `array_first((x1, ..., xn) -> e, a1, ..., an)`: the first element of `a1` where `e` is a nonzero integer, NULL when none; a NULL value of `e` before the match is an error | `ob_expr_array_first.cpp` |

## Collections, group 2: search, set, aggregate and arithmetic of arrays (`ObCollSet.v`)

Checked on the same server by `tools/spec/oceanbase/collections-set.test` (answers in
`tools/spec/oceanbase/4.4.2.1/collections-set.result`, checked by `src/testing/Test_OB442_collections_set.v`, which
finds no difference). See `docs/COLLECTIONS.md` for the values. The common
type of two element types (`calc_join`, `ObExprResultTypeUtil::get_array_calc_type`): a string when one is a string,
`BIGINT` for two integers (an unsigned integer above the range of `BIGINT` becomes its largest value), `DOUBLE`
otherwise; an array of arrays never meets an array of scalars ("array type mismatch"). A decimal searched in an array
is a `FLOAT` up to 9 digits, a `DOUBLE` otherwise (`ObArrayExprUtils::deduce_array_type`). Two NULL elements are
equal; strings are compared byte by byte.

| Function | Semantics | Source |
|---|---|---|
| `array_contains` | `array_contains (a, e)`: 1 when an element of `a` equals `e` in their common type, 0 otherwise; `e` NULL: whether `a` has a NULL; `a` NULL: NULL; a scalar in an array of arrays, an array in an array of scalars, a first argument which is not an array, a type which is not an element type are errors. `e = ANY (a)` is the same | `ob_expr_array_contains.cpp`; page "array judgment functions" |
| `array_contains_all` | 1 when every element of the second array (NULL included) is in the first, in their common type; NULL when one is NULL | `ob_expr_array_contains_all.cpp` |
| `array_overlaps` | 1 when an element of the second array (NULL included) is in the first; NULL when one is NULL | `ob_expr_array_overlaps.cpp` |
| `array_position` | the position (from 1) of the first element equal to the value (a NULL value: the first NULL), 0 when there is none; NULL for a NULL array | `ob_expr_array_position.cpp` |
| `array_distinct` | the NULL first when there is one, then the other elements in the order of their first occurrence | `ob_expr_array_distinct.cpp`, `ObArrayFixedSize::distinct`, `ObArrayNested::distinct` |
| `array_remove` | the elements which are not equal to the value; the array is converted to the common type, which is the type of the result (`array_remove([1,2], '1')` is `["2"]`) | `ob_expr_array_remove.cpp` |
| `array_compact` | the array without its consecutive duplicates | `ob_expr_array_compact.cpp` |
| `array_sort` | ascending, the NULLs last, strings byte by byte; an array of arrays is an error | `ob_expr_array_sort.cpp`, `ob_expr_array_sortby.cpp` (`index_sort`) |
| `array_union` | two arrays or more, converted to their common type: their elements in order without duplicates (one NULL at most); NULL when one is NULL | `ob_expr_array_union.cpp`, `unionize` |
| `array_intersect` | two arrays or more: for arrays of scalars, the elements of the last array which are in every array, in its order, without duplicates (empty when an array is empty); for arrays of arrays, the distinct elements of the first (NULL first) which are in every other | `ob_expr_array_intersect.cpp`, `ObArrayFixedSize::intersect`, `ObArrayNested::intersect` |
| `array_except` | the elements of the first array which are not in the second, without duplicates: the NULL at its first position for arrays of scalars, first for arrays of arrays | `ob_expr_array_except.cpp`, `except` |
| `array_sum` | the sum of the elements which are not NULL, checked at each step: `BIGINT` (`BIGINT UNSIGNED`) for the integers, out of range an error; a double for `FLOAT` and `DOUBLE` (each addition rounded to a double); 0 for no element; strings and arrays of arrays are errors | `ob_expr_array_sum.cpp`, `calc_array_sum` |
| `array_avg` | the sum (as `array_sum`), converted to a double, divided by the number of elements, the NULLs included; 0 for an empty array | `ob_expr_array_avg.cpp` |
| `array_min`, `array_max` | the least, the greatest element which is not NULL, of the element type; NULL when there is none; an array of arrays is an error | `ob_expr_array_max.cpp` |
| `array_difference` | 0, then the difference of each element and the one before it: `BIGINT` for the integers (checked), `FLOAT`, `DOUBLE` for the others; a NULL element, strings, arrays of arrays are errors | `ob_expr_array_difference.cpp` |
| `+`, `-` on arrays | element by element in the common type, at every depth; the arrays must have the same shape and no NULL element; a range overflow, a string element, an array and a scalar are errors; NULL when a side is NULL. A vector is left to the vectors (group 5) | `ob_expr_add.cpp`, `ob_expr_minus.cpp`, `ObArrayExprUtils::raw_check_add` |
| `*` on arrays | both arrays converted to `ARRAY(FLOAT)` (as the vectors): the products of the elements in `FLOAT`; arrays of arrays, NULL elements, different lengths are errors. `/` on an array is an error | `ob_expr_mul.cpp`, `ObArrayExprUtils::calc_cast_type2` |
| `array_agg` (aggregate) | the array of the values of the group, in the order of the rows or of its `ORDER BY`; NULL for no row | `ob_aggregate_processor.cpp` |
| `unnest` (table function) | a row for each position of the arrays, their elements side by side, the shorter arrays padded with NULL; an argument which is not an array (NULL included) is an error | `ob_table_function` (`unnest`) |

## The maps (group 3 of the collections)

`src/data/dialects/ObCollMap.v` (`ob_coll_map_funs`, `docs/COLLECTIONS.md`), checked on OceanBase CE 4.4.2.1 by
`tools/spec/oceanbase/collections-map.test` (`src/testing/Test_OB442_collections_map.v`).

| Function | Semantics | Source |
|---|---|---|
| `map` | `MAP (k1, v1, ..., kn, vn)`: a `MAP(k,v)` whose key type joins the keys and value type the values as `ARRAY` does (`TINYINT UNSIGNED` when all are NULL); the keys are sorted (numbers by value, strings byte by byte, a NULL key first) and a repeated key keeps its last value (`map(1,'a',1,'b')` is `{1:"b"}`); an odd count is "Incorrect parameter count", a collection as a key "collection type as map key not supported", a date "array element type not supported", values mixing collections and scalars "Invalid data type for the operation", a map as a value "Not supported feature or function" | `ob_expr_map.cpp` (`deduce_element_type`, `construct_key_array`); page `map` |
| `map_keys` | the array of the keys of a map; NULL on NULL; an array is "Invalid data type for the operation", a scalar "Invalid argument" | `ob_expr_map_keys.cpp`; page `map_keys` |
| `map_values` | the array of the values of a map, in the order of the keys; the same errors | `ob_expr_map_keys.cpp`; page `map_values` |

The statements on collections (all the collection types): `=` and `!=` of two maps compare the keys, then the
values, each converted to the type of the two sides (`map(1,2) = map('1',2)` is 1, `map(1,'x') = map(1,1)` is 0);
a collection as a key of `ORDER BY`, `GROUP BY`, `PARTITION BY` or the `ORDER BY` of a window is "Invalid data type
for the operation" (the `key_error` of the dialect), `MAX`, `MIN`, `JSON_ARRAYAGG` of a collection "Invalid
argument", `SUM`, `AVG` and the variances "Not supported feature or function", `GROUP_CONCAT` and the bit
aggregates "Invalid data type for the operation"; `DISTINCT`, `COUNT` and the set operations accept collections,
and a column of a `UNION` of collections takes the type of them all (`array(1) UNION array('x')` is `["1"]`,
`["x"]`; `array(1) UNION array(1.0)` is one row). Not modelled: the server rejects these statements when it
compiles them, so an empty table fails too, where the model, which fails on a row, does not; it accepts them on a
constant key (`SELECT array(1) ORDER BY 1`), which the model also does only when the sort has one row;
`COUNT(DISTINCT c)` of a collection ("vector aggregation with distinct is not supported") and `c IN (SELECT ...)`
("Invalid data type for the operation").
## Collections: vectors

The functions of group 5 of `docs/COLLECTIONS.md`, in the table `ob_vector_funs` of `src/data/dialects/ObVector.v`.
The queries are in `tools/spec/oceanbase/collections-vector.test` (the last 16 are held-out probes, written after the
model), the answers of the server (OceanBase CE 4.4.2.1, 2026-12-19) in
`tools/spec/oceanbase/4.4.2.1/collections-vector.result`, and `src/testing/Test_OB442_collections_vector.v` checks
that the model gives every one of them (165 cases, no difference). The arguments are read as vectors of floats: a
`VECTOR(n)` or an `ARRAY(FLOAT)` as it is; another array element by element (strictly for one argument, leniently
for two: `l2_distance(['12abc'],[0])` is 12); a string as a relaxed JSON array (`'[+1, .5, "2", true,]'`); with a
`VECTOR(n)`, the other argument is converted to a `VECTOR(n)` (numbers only, `n` of them). NULL gives NULL; a NULL
element, arrays of different lengths, a nested array, a map or another scalar are errors. The results are doubles
computed as the AVX2 code of the source does (float lanes for more than 4 elements, `IEEE.v` for each rounding).

| Function | Semantics | Source |
|---|---|---|
| `l2_distance` | the square root of `l2_squared`; NULL for empty vectors; an infinite result is "distance value is overflow" | `ob_expr_vector.cpp`, `ob_vector_l2_distance.h` (`l2_square` of AVX2) |
| `l2_squared` | the sum of the squares of the float differences: double adds up to 4 elements, 8 or 4 float lanes above | `ob_vector_l2_distance.h` |
| `l1_distance` | the sum, in double, of the absolute float differences; an infinite sum is an error | `ob_vector_l1_distance.h` |
| `inner_product` | the sum of the float products: added to a double up to 4 elements, float lanes summed in order above | `ob_vector_ip_distance.h` (`ip_distance` of AVX2) |
| `negative_inner_product` | `-inner_product`, 0 kept as 0 | `ob_expr_vector.cpp` |
| `cosine_distance` | `1 - ip / sqrt(\|a\|² \|b\|²)`, the cosine bounded to `[-1, 1]`; NULL when a norm is 0; a NaN cosine is an error | `ob_vector_cosine_distance.h` |
| `cosine_similarity` | `(1 + c) / 2`, `c` the inner product of the vectors normalized in float (AVX-512 sum of the squares, not normalized when within 0.00001 of 1) bounded to `[-1, 1]`; empty vectors are an error | `ob_expr_vector_similarity.cpp`, `ob_vector_common_util.cpp` (`L2_normalize_vector`) |
| `inner_product_similarity` | `(1 + c) / 2`, `c` as for `cosine_similarity`, not bounded | `ob_vector_ip_similarity.h` |
| `l2_similarity` | `1 / (1 + l2_squared)` | `ob_vector_l2_similarity.h` |
| `vector_dims` | the number of elements (converted strictly) | `ob_expr_vector.cpp` |
| `vector_norm` | the square root of the sum, in double, of the float squares; an infinite sum is an error | `ob_vector_norm.cpp` |
| `vector_distance` | `vector_distance(a, b [, metric])`: `l2_distance` (`EUCLIDEAN`, the default), `cosine_distance` (`COSINE`), `inner_product` (`DOT`), `l1_distance` (`MANHATTAN`) | `ob_expr_vector.cpp`, `sql_parser_mysql_mode.y` (`vector_distance_metric`) |
| `vector_similarity` | `vector_similarity(a, b [, metric])`: `cosine_similarity` (`COSINE`, the default), `inner_product_similarity` (`DOT`), `l2_similarity` (`EUCLIDEAN`); `MANHATTAN` is an error | `ob_expr_vector_similarity.cpp` |
| `+`, `-`, `*` | with a vector: the other operand converted to its `VECTOR(n)`, the operation on floats element by element; an infinite element is an error | `ob_expr_add.cpp`, `ob_array_expr_utils.cpp` (`vector_datum_add`) |
| `/`, unary `-` | an error on a vector | `ob_expr_div.cpp`, `ob_expr_neg.cpp` |

A `VECTOR(n)` column (`sql2coq.py`) stores a string as its floats (a number beyond the floats is an infinity, which
the server writes 0). `=`, `<>`, `!=` and `IN` with one element compare a vector with the other operand converted
to its `VECTOR(n)`, float by float (`vec_eq3`): `u = '[1,2]'`, `u = ['1','2']` are 1; different lengths are an
error.
