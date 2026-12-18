# Generates the corpus of random queries (the grammar of live_diff.py, plus windows, CTEs, LATERAL, ROLLUP, set
# operations, JSON_TABLE, VALUES, decimals) for run.sh; deterministic (fixed seeds).
import random, sys
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__file__), '..'))
from live_diff import Gen
out = ["SET NAMES utf8mb4", "CREATE DATABASE IF NOT EXISTS q", "USE q"]
for rd in range(40):
    g = Gen(random.Random(1000 + rd), 'mariadb')
    out += ["DROP TABLE IF EXISTS t1", "DROP TABLE IF EXISTS t2"] + [s.rstrip(';') for s in g.tables()]
    out += [g.query() for _ in range(150)]
    # constructs beyond live_diff's grammar
    r = g.r
    for _ in range(30):
        c = g.cond(['a', 'b']); e = g.iexpr(['a', 'b'])
        out += [
          "SELECT a, b, row_number() OVER (PARTITION BY a ORDER BY b, c) rn, sum(%s) OVER (ORDER BY a, b, c ROWS BETWEEN 1 PRECEDING AND CURRENT ROW) s FROM t1 ORDER BY a, b, c" % e,
          "SELECT a, rank() OVER w, dense_rank() OVER w, lag(b) OVER w, first_value(c) OVER w FROM t1 WINDOW w AS (ORDER BY a) ORDER BY a, b, c",
          "WITH RECURSIVE r(n) AS (SELECT 1 UNION ALL SELECT n + 1 FROM r WHERE n < %d) SELECT n, (SELECT count(*) FROM t1 WHERE a <= n) FROM r" % r.randint(1, 6),
          "SELECT t1.a, x.m FROM t1, LATERAL (SELECT max(d) m FROM t2 WHERE t2.a = t1.a AND %s) x ORDER BY 1, 2" % g.cond(['t1.b', 'd']),
          "SELECT a, b, count(*), sum(b), GROUPING(a) FROM t1 WHERE %s GROUP BY a, b WITH ROLLUP" % c,
          "SELECT %s / %s, %s DIV 2, %s %% 3, avg(%s), sum(%s / 3) FROM t1 GROUP BY a ORDER BY 1" % (e, g.iexpr(['a', 'b']), e, e, e, e),
          "SELECT DISTINCT c, upper(c), concat(c, '_'), c = 'A', c < 'b', c LIKE 'A%%' FROM t1 ORDER BY c",
          "SELECT group_concat(c ORDER BY c SEPARATOR '|'), group_concat(DISTINCT b) FROM t1 WHERE %s" % c,
          "SELECT a FROM t1 INTERSECT ALL SELECT a FROM t2",
          "SELECT b FROM t1 EXCEPT ALL SELECT d FROM t2",
          "(SELECT a, b FROM t1 ORDER BY b LIMIT 2) UNION (SELECT a, d FROM t2) ORDER BY 1, 2 LIMIT 3 OFFSET 1",
          "SELECT * FROM t1 NATURAL JOIN t2 ORDER BY 1, 2, 3, 4",
          "SELECT t1.a, t2.d FROM t1 RIGHT JOIN t2 ON t1.a = t2.a AND %s ORDER BY 1, 2" % c,
          "SELECT a, b FROM t1 WHERE b > ANY (SELECT d FROM t2) OR a = ALL (SELECT a FROM t2 WHERE d > %d) ORDER BY 1, 2" % r.randint(-1, 4),
          "SELECT jt.v FROM JSON_TABLE(CONCAT('[', (SELECT group_concat(coalesce(a, 0)) FROM t1), ']'), '$[*]' COLUMNS (v INT PATH '$')) jt ORDER BY 1",
          "VALUES ROW(%s, 'x'), ROW(2, 'y')" % g.int_lit(),
          "TABLE t2 ORDER BY a, d",
          "SELECT c, regexp_like(c, '^a'), regexp_replace(c, 'b', 'X'), c REGEXP 'B' FROM t1 ORDER BY c",
          "SELECT cast(a AS DECIMAL(5,2)) * 1.005, cast(b AS CHAR), cast(c AS SIGNED), cast(a / 7 AS DOUBLE) FROM t1 ORDER BY a, b, c",
          "SELECT a, b, ntile(2) OVER (ORDER BY a, b, c), percent_rank() OVER (ORDER BY a), cume_dist() OVER (ORDER BY b) FROM t1 ORDER BY a, b, c",
        ]
print('\n'.join(s + ';' for s in out))
