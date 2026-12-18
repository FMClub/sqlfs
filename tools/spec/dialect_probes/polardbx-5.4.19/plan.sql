-- the plans: what is pushed down to the data node, what the compute node evaluates (EXPLAIN)
explain select count(*) filter (where a > 1) from t;
explain select a from t order by a nulls last;
explain select sum(a) from t group by grouping sets ((b), ());
explain select a from t intersect select a from t;
explain select a from t minus select a from t;
explain select a, row_number() over (order by a) from t;
explain select a/3 from t where a in (select a from t);
explain select (select max(a) from t) / 3;
explain select x.a / 3 from t x join t y on x.a = y.a;
explain with recursive r(n) as (select 1 union all select n+1 from r where n<3) select n/3 from r;
explain select a/3 from t;
explain select a, b from t group by b;
explain with recursive r(n) as (select 1 union all select n+1 from r where n<3) select n/3 from r;
-- constant folding by the compute node, and the same expressions computed by the data node
select 7/2, 1/7, 1/3, 1.5/3, 1.25/3, 1.2345678/3, 100000000000/3;
select 7/2 from dual;
select x.v / 3 from (select 7 v) x;
select 7/2 from t limit 1;
select a/3, 7/2 from t order by a;
select c/3 from t order by a;
with recursive r(n) as (select 1 union all select n+1 from r where n<3) select n/3 from r;
select 9223372036854775807 + 1, -9223372036854775808 - 1;
select a + 9223372036854775807 from t where a = 1;
select 'abc' regexp 'B', 'a' like 'a ', 'abc' like 'ABC';
select b regexp 'A' from t order by a;
select b like 'A' from t where b = 'a';
-- the text of doubles: those of the data node in Java's notation, those of the compute node as MySQL prints them
select b + 1, d, d*1e-4 from t order by a;
select stddev(a), variance(a), sum(d), avg(d) from t;
select percent_rank() over (order by a), cume_dist() over (order by a) from t order by a;
select '12abc' + 1, '1e2' + 0, round(2.5e0), 1e0/3, pow(2,0.5);
select 1e20, 1e-5, 12345678e0, 1e7;
