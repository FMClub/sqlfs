# Generates the corpus of calls of the modelled MySQL functions (docs/closeouts/MySQL.md, "Modelled") for run.sh.
import random, re, sys
md = open(__import__('os').path.join(__import__('os').path.dirname(__file__), '../../../docs/closeouts/MySQL.md')).read()
sec = md.split('## Modelled\n')[1].split('\n## ')[0]
names = re.findall(r'`([a-z_0-9]+)`', sec)
skip = {'rand','connection_id','version','user','database','row_count','last_insert_id','found_rows','unix_timestamp'}
aggs = {'avg','bit_and','bit_or','bit_xor','count','group_concat','json_arrayagg','json_objectagg','max','min','std','stddev_samp','sum','var_samp','variance','any_value'}
syntax = {'extract','position','trim','timestamp_diff','interval','substring'}  # partly special syntax
pool = ["1","-2","0","2.5","'-1.25'","'abc'","'aBc '","NULL","'2024-02-29'","'2024-02-29 13:45:10.5'","'12:30:00'","'[1, {\"a\": 2}]'","3","1e2","'$.a'","'%Y-%m-%d'"]
r = random.Random(7)
out = []
for f in names:
    if f in skip or f in aggs: continue
    calls = [f+'()'] + ['%s(%s)'%(f,a) for a in pool]
    calls += ['%s(%s, %s)'%(f,a,b) for a in pool for b in pool]
    calls += ['%s(%s)'%(f, ', '.join(r.choice(pool) for _ in range(3))) for _ in range(40)]
    calls += ['%s(%s)'%(f, ', '.join(r.choice(pool) for _ in range(4))) for _ in range(15)]
    for c in calls: out.append("SELECT %s;" % c)
# aggregates over a table
for f in sorted(aggs):
    for col in ['i','d','s','j','n']:
        out.append("SELECT %s(%s) FROM ta;" % (f, col))
        out.append("SELECT %s(DISTINCT %s) FROM ta;" % (f, col))
        out.append("SELECT g, %s(%s) FROM ta GROUP BY g ORDER BY g;" % (f, col))
    out.append("SELECT %s(i, s) FROM ta;" % f)
for st in ["SET NAMES utf8mb4;", "CREATE DATABASE IF NOT EXISTS p;", "USE p;", "DROP TABLE IF EXISTS ta;"]:
    print(st)
print("CREATE TABLE ta (g INT, i INT, d DECIMAL(6,2), s VARCHAR(10), j JSON, n INT);")
print("INSERT INTO ta VALUES (1,1,1.50,'a','[1]',NULL),(1,NULL,-2.25,'B','{\"k\":1}',NULL),(2,3,NULL,NULL,NULL,NULL),(2,3,0.10,'a ','2',NULL),(3,-7,9.99,'',NULL,NULL);")
for q in out: print(q)
print(len(out), file=sys.stderr)
