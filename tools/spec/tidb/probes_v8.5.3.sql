# Probes of the TiDB dialect record (src/data/dialects/TiDB.v) on TiDB v8.5.3.
# Server: docker image pingcap/tidb:v8.5.3 (git hash dc2548aac79a712265e831cff2a3a896bc0a5a38), default
# configuration. Session: SET NAMES utf8mb4 only. Outputs: results_v8.5.3.txt (probe.py).
#
# 1. The server and its default session (tidb_default_session)
version|SELECT version()
git_hash|SELECT tidb_version() LIKE '%Git Commit Hash: dc2548aac79a712265e831cff2a3a896bc0a5a38%'
sql_mode|SELECT @@sql_mode
collation_server|SELECT @@collation_server
collation_connection|SELECT @@collation_connection
default_collation_utf8mb4|SELECT @@default_collation_for_utf8mb4
new_collation|SELECT VARIABLE_VALUE FROM mysql.tidb WHERE VARIABLE_NAME = 'new_collation_enabled'
group_concat_max_len|SELECT @@group_concat_max_len
div_precision_increment|SELECT @@div_precision_increment
#
# the tables of the probes (src/testing/Test_Materialize.v): t(y) = -1, 0, 0 and u(x) = 1, 2, -1, 3
@setup|DROP DATABASE IF EXISTS sqlfs_probe
@setup|CREATE DATABASE sqlfs_probe
@setup|USE sqlfs_probe
@setup|CREATE TABLE t (y INT)
@setup|INSERT INTO t VALUES (-1), (0), (0)
@setup|CREATE TABLE u (x INT)
@setup|INSERT INTO u VALUES (1), (2), (-1), (3)
#
# 2. Constructs (tidb_supports, Versions.v): accepted unless the record says otherwise
c_right_join|SELECT x.a FROM (SELECT 1 a) x RIGHT JOIN (SELECT 1 a) y ON x.a = y.a
c_full_join|SELECT * FROM (SELECT 1 a) x FULL JOIN (SELECT 1 a) y ON x.a = y.a
c_full_outer_join|SELECT * FROM (SELECT 1 a) x FULL OUTER JOIN (SELECT 1 a) y ON x.a = y.a
c_lateral|SELECT * FROM (SELECT 1 a) x, LATERAL (SELECT x.a + 1 b) y
c_lateral_join|SELECT * FROM (SELECT 1 a) x JOIN LATERAL (SELECT x.a + 1 b) y ON true
c_intersect|SELECT 1 INTERSECT SELECT 1
c_except|SELECT 1 EXCEPT SELECT 2
c_intersect_all|SELECT 1 INTERSECT ALL SELECT 1
c_except_all|SELECT 1 EXCEPT ALL SELECT 2
c_minus|SELECT 1 MINUS SELECT 2
c_window|SELECT row_number() OVER (ORDER BY 1)
c_frame_rows|SELECT sum(a) OVER (ORDER BY a ROWS BETWEEN 1 PRECEDING AND CURRENT ROW) FROM (SELECT 1 a UNION ALL SELECT 2) t
c_frame_range|SELECT sum(a) OVER (ORDER BY a RANGE BETWEEN 1 PRECEDING AND CURRENT ROW) FROM (SELECT 1 a UNION ALL SELECT 2) t
c_frame_groups|SELECT sum(a) OVER (ORDER BY a GROUPS BETWEEN 1 PRECEDING AND CURRENT ROW) FROM (SELECT 1 a UNION ALL SELECT 2) t
c_frame_exclude|SELECT sum(a) OVER (ORDER BY a ROWS BETWEEN 1 PRECEDING AND CURRENT ROW EXCLUDE CURRENT ROW) FROM (SELECT 1 a UNION ALL SELECT 2) t
c_null_treatment|SELECT first_value(a) IGNORE NULLS OVER (ORDER BY a) FROM (SELECT 1 a UNION ALL SELECT 2) t
c_from_last|SELECT nth_value(a, 1) FROM LAST OVER (ORDER BY a) FROM (SELECT 1 a UNION ALL SELECT 2) t
c_ntile_zero|SELECT ntile(0) OVER (ORDER BY a) FROM (SELECT 1 a) t
c_frame_bounds|SELECT sum(a) OVER (ORDER BY a ROWS BETWEEN 1 FOLLOWING AND CURRENT ROW) FROM (SELECT 1 a) t
c_range_offset_keys|SELECT sum(a) OVER (ORDER BY a, b RANGE BETWEEN 1 PRECEDING AND CURRENT ROW) FROM (SELECT 1 a, 2 b) t
c_range_keys|SELECT sum(a) OVER (ORDER BY a, b RANGE BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW) FROM (SELECT 1 a, 2 b) t
c_no_order_list|SELECT rank() OVER () FROM (SELECT 1 a) t
c_filter|SELECT count(*) FILTER (WHERE a > 0) FROM (SELECT 1 a) t
c_nulls_last|SELECT a FROM (SELECT 1 a) t ORDER BY a NULLS LAST
c_any|SELECT 1 = ANY (SELECT 1)
c_all|SELECT 1 > ALL (SELECT 0)
c_with|WITH c AS (SELECT 1 a) SELECT a FROM c
c_recursive|WITH RECURSIVE r(n) AS (SELECT 1 UNION ALL SELECT n + 1 FROM r WHERE n < 3) SELECT count(*) FROM r
c_rec_aggregate|WITH RECURSIVE r(n) AS (SELECT 1 UNION ALL SELECT max(n) + 1 FROM r WHERE n < 3) SELECT count(*) FROM r
c_group_aggregate|SELECT count(*) FROM (SELECT 1 a) t GROUP BY sum(a)
c_rollup|SELECT a, count(*) FROM (SELECT 1 a) t GROUP BY a WITH ROLLUP
c_rollup_grouping|SELECT a, grouping(a) FROM (SELECT 1 a) t GROUP BY a WITH ROLLUP
c_rollup_call|SELECT a, count(*) FROM (SELECT 1 a) t GROUP BY ROLLUP (a)
c_cube|SELECT a, count(*) FROM (SELECT 1 a) t GROUP BY CUBE (a)
c_grouping_sets|SELECT a, count(*) FROM (SELECT 1 a) t GROUP BY GROUPING SETS ((a), ())
c_bare_column|SELECT a, count(*) FROM (SELECT 1 a, 2 b) t GROUP BY b
c_bare_column_table|SELECT x, count(*) FROM u GROUP BY x + 1
c_bare_column_agg|SELECT x, count(*) FROM u
c_order_not_selected|SELECT DISTINCT a FROM (SELECT 1 a, 2 b) t ORDER BY b
c_fetch_only|SELECT a FROM (SELECT 1 a) t ORDER BY a FETCH FIRST 1 ROWS ONLY
c_fetch_ties|SELECT a FROM (SELECT 1 a) t ORDER BY a FETCH FIRST 1 ROWS WITH TIES
c_fetch_percent|SELECT a FROM (SELECT 1 a) t ORDER BY a FETCH FIRST 50 PERCENT ROWS ONLY
c_cond_value|SELECT (1 < 2) + 1
c_row_in|SELECT (1, 2) IN (SELECT 1, 2)
c_values_row|VALUES ROW(1, 2)
c_values_derived|SELECT * FROM (VALUES ROW(1, 2)) t
c_table|TABLE mysql.tidb LIMIT 0
#
# 3. Collation of the default session: utf8mb4_bin, PAD SPACE, case sensitive
s_case|SELECT 'a' = 'A'
s_pad|SELECT 'a' = 'a '
s_pad_like|SELECT 'a' LIKE 'a '
s_order_case|SELECT 'B' < 'a'
s_accent|SELECT 'e' = 'é'
s_in|SELECT 'A' IN ('a', 'b')
s_distinct|SELECT count(DISTINCT x) FROM (SELECT 'a' x UNION ALL SELECT 'A' UNION ALL SELECT 'a ') t
s_group|SELECT count(*) FROM (SELECT x FROM (SELECT 'a' x UNION ALL SELECT 'A' UNION ALL SELECT 'a ') t GROUP BY x) g
s_max|SELECT max(x) FROM (SELECT 'a' x UNION ALL SELECT 'B') t
s_coll_of_literal|SELECT collation('a')
# the other collations of utf8mb4 under the new collation framework
s_general_case|SELECT 'a' = 'A' COLLATE utf8mb4_general_ci
s_general_pad|SELECT 'a' = 'a ' COLLATE utf8mb4_general_ci
s_general_accent|SELECT 'e' = 'é' COLLATE utf8mb4_general_ci
s_general_sharp_s|SELECT 'ß' = 's' COLLATE utf8mb4_general_ci
s_unicode_case|SELECT 'a' = 'A' COLLATE utf8mb4_unicode_ci
s_unicode_pad|SELECT 'a' = 'a ' COLLATE utf8mb4_unicode_ci
s_unicode_sharp_s|SELECT 'ß' = 'ss' COLLATE utf8mb4_unicode_ci
s_0900_ai_case|SELECT 'a' = 'A' COLLATE utf8mb4_0900_ai_ci
s_0900_ai_pad|SELECT 'a' = 'a ' COLLATE utf8mb4_0900_ai_ci
s_0900_bin_pad|SELECT 'a' = 'a ' COLLATE utf8mb4_0900_bin
s_like_general|SELECT 'A' LIKE 'a' COLLATE utf8mb4_general_ci
s_like_bin|SELECT 'A' LIKE 'a'
s_regexp_bin|SELECT 'A' REGEXP 'a'
s_regexp_general|SELECT 'A' REGEXP 'a' COLLATE utf8mb4_general_ci
#
# 4. Values (the MySQL value kernel)
v_div0|SELECT 1/0
v_div|SELECT 7/2
v_div_scale|SELECT 1/3
v_intdiv|SELECT 7 DIV 2
v_mod0|SELECT 7 % 0
v_pipes|SELECT 'a' || 'b'
v_concat_null|SELECT concat('a', NULL)
v_str2num|SELECT '12abc' + 1
v_str_cmp_num|SELECT '1e1' = 10
v_avg_scale|SELECT avg(a) FROM (SELECT 1 a UNION ALL SELECT 2 UNION ALL SELECT 2) t
v_avg_tie|SELECT avg(a)*100000000 FROM (SELECT 1 a UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0) t
v_avg_tie_neg|SELECT avg(a)*100000000 FROM (SELECT -1 a UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0 UNION ALL SELECT 0) t
v_sum_int|SELECT sum(a) FROM (SELECT 1 a UNION ALL SELECT 2) t
v_null_order_asc|SELECT a FROM (SELECT 1 a UNION ALL SELECT NULL) t ORDER BY a
v_null_order_desc|SELECT a FROM (SELECT 1 a UNION ALL SELECT NULL) t ORDER BY a DESC
v_bool_eq|SELECT TRUE = 1, NULL <=> NULL, NULL = NULL
v_round_half|SELECT round(2.5), round(-2.5), round(2.5e0), round(-2.5e0)
v_cast_int|SELECT CAST('3.7' AS SIGNED), CAST(3.7 AS SIGNED), CAST('-3.7' AS SIGNED), CAST('3.7e1' AS SIGNED), CAST(' 12.9abc' AS SIGNED), CAST('-0.5' AS SIGNED), CAST('3.7' AS UNSIGNED)
v_group_concat_len|SELECT length(group_concat(repeat('x', 600))) FROM (SELECT 1 a UNION ALL SELECT 2) t
v_overflow|SELECT 9223372036854775807 + 1
#
# 5. Temporary tables of DECIMAL values (tmp_dedup; src/testing/Test_Materialize.v, tidb_cases, same SQL and ids)
mat_avg|SELECT avg(y)*100000000 FROM t
mat_merged|SELECT a*100000000 FROM (SELECT y/3 a FROM t WHERE y = -1) d
mat_distinct|SELECT a*100000000 FROM (SELECT DISTINCT y/3 a FROM t WHERE y = -1) d
mat_distinct_limit|SELECT a*100000000 FROM (SELECT DISTINCT y/3 a FROM t WHERE y = -1 LIMIT 5) d
mat_limit|SELECT a*100000000 FROM (SELECT y/3 a FROM t WHERE y = -1 LIMIT 5) d
mat_union|SELECT a*100000000 FROM (SELECT y/3 a FROM t WHERE y = -1 UNION SELECT 0) d
mat_except|SELECT a*100000000 FROM (SELECT y/3 a FROM t WHERE y = -1 EXCEPT SELECT 0) d
mat_union_all_same|SELECT a*100000000 FROM (SELECT y/3 a FROM t WHERE y = -1 UNION ALL SELECT y/3 FROM t WHERE y = -1) d
mat_window|SELECT a*100000000, r FROM (SELECT y/3 a, ROW_NUMBER() OVER () r FROM t WHERE y = -1) d
mat_group_by|SELECT a*100000000 FROM (SELECT y/3 a FROM t WHERE y = -1 GROUP BY y) d
mat_having|SELECT a*100000000 FROM (SELECT y/3 a FROM t WHERE y = -1 HAVING a < 0) d
mat_literal|SELECT a*100000000 FROM (SELECT -1/3 a) d
mat_order|SELECT a*100000000 FROM (SELECT y/3 a FROM t WHERE y = -1 ORDER BY y) d
mat_ties|SELECT x, a*100000000 FROM (SELECT x, x/20000 a FROM u LIMIT 9) d
mat_cte_merged|WITH c AS (SELECT y/3 a FROM t WHERE y = -1) SELECT a*100000000 FROM c
mat_cte_distinct|WITH c AS (SELECT DISTINCT y/3 a FROM t WHERE y = -1) SELECT a*100000000 FROM c
mat_recursive|WITH RECURSIVE c(a, n) AS (SELECT y/3, 1 FROM t WHERE y = -1 UNION ALL SELECT a, n+1 FROM c WHERE n < 2) SELECT a*100000000, n FROM c
mat_recursive_distinct|WITH RECURSIVE c(a, n) AS (SELECT y/3, 1 FROM t WHERE y = -1 UNION SELECT a, n+1 FROM c WHERE n < 2) SELECT a*100000000, n FROM c
mat_const_subquery|SELECT a*100000000 FROM (SELECT y/3 a, (SELECT MAX(x) FROM u) b FROM t WHERE y = -1) d
mat_dependent_subquery|SELECT a*100000000 FROM (SELECT y/3 a, (SELECT MAX(x) FROM u WHERE x > y) b FROM t WHERE y = -1) d
mat_order_subquery|SELECT a*100000000 FROM (SELECT y/3 a FROM t WHERE y = -1 ORDER BY (SELECT MAX(x) FROM u)) d
mat_scalar_distinct|SELECT (SELECT DISTINCT y/3 FROM t WHERE y = -1)*100000000
mat_scalar_union|SELECT (SELECT y/3 FROM t WHERE y = -1 UNION SELECT 7 ORDER BY 1 LIMIT 1)*100000000
mat_scalar_limit|SELECT (SELECT y/3 FROM t WHERE y = -1 ORDER BY 1 LIMIT 1)*100000000
mat_product|SELECT a*1000000000000000000000000000000 FROM (SELECT y*0.0000000000000003*0.000000000000005 a FROM t WHERE y = -1) d
mat_product_distinct|SELECT a*1000000000000000000000000000000 FROM (SELECT DISTINCT y*0.0000000000000003*0.000000000000005 a FROM t WHERE y = -1) d
mat_product_limit|SELECT a*1000000000000000000000000000000 FROM (SELECT y*0.0000000000000003*0.000000000000005 a FROM t WHERE y = -1 LIMIT 5) d
mat_product_group|SELECT a*1000000000000000000000000000000 FROM (SELECT y*0.0000000000000003*0.000000000000005 a FROM t WHERE y = -1 GROUP BY y) d
mat_product_union_all|SELECT a*1000000000000000000000000000000 FROM (SELECT y*0.0000000000000003*0.000000000000005 a FROM t WHERE y = -1 UNION ALL SELECT 0) d
mat_product_except|SELECT a*1000000000000000000000000000000 FROM (SELECT y*0.0000000000000003*0.000000000000005 a FROM t WHERE y = -1 EXCEPT SELECT 0) d
mat_product_scalar_distinct|SELECT (SELECT DISTINCT y*0.0000000000000003*0.000000000000005 FROM t WHERE y = -1)*1000000000000000000000000000000
# recorded in Test_Materialize.v as not modelled; re-checked on 8.5.3
nm_union_all_cast|SELECT a*100000000 FROM (SELECT y/3 a FROM t WHERE y = -1 UNION ALL SELECT 0) d
nm_wide_union|SELECT count(*) FROM (SELECT y*0.0000000000000003*0.000000000000005 a FROM t WHERE y = 0 UNION SELECT 0) d
nm_wide_intersect|SELECT y*0.0000000000000003*0.000000000000005 a FROM t WHERE y = 0 INTERSECT SELECT 0
#
# 6. Functions that the closeout of TiDB lists as not modelled yet (do they exist in v8.5.3?)
f_translate|SELECT translate('abc', 'ab', 'xy')
f_get_format|SELECT get_format(DATE, 'ISO')
f_timestampadd|SELECT timestampadd(DAY, 1, '2026-01-01')
f_to_seconds|SELECT to_seconds('2026-01-01')
f_yearweek|SELECT yearweek('2026-01-01')
f_json_memberof|SELECT 1 MEMBER OF ('[1, 2]')
f_json_schema_valid|SELECT json_schema_valid('{"type": "integer"}', '1')
f_format_bytes|SELECT format_bytes(1024)
f_format_nano_time|SELECT format_nano_time(1000)
f_mask_full|SELECT mask_full('abc')
f_uuid_v7|SELECT uuid_v7() IS NOT NULL
f_json_sum_crc32|SELECT json_sum_crc32('[1]')
f_vec|SELECT vec_dims('[1, 2]')

