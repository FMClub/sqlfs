#!/usr/bin/env python3
"""Run a SQL file statement by statement on a MySQL server; print one JSON line per statement:
the statement, its rows as text (or the error code and message), and the warning codes."""
import json, sys, pymysql
import pymysql.converters
host, path = sys.argv[1], sys.argv[2]
# no conversion of the values of the result: each is the text the server sends, as the mysql client prints it
raw = {k: v for k, v in pymysql.converters.conversions.items() if not isinstance(k, int)}
con = pymysql.connect(host=host, user='root', charset='utf8mb4', autocommit=True, conv=raw)
cur = con.cursor()
def txt(v):
    if v is None: return None
    if isinstance(v, bytes): return 'x:' + v.hex()
    return str(v)
for line in open(path, encoding='utf-8'):
    for st in [line.strip()]:
        if not st: continue
        rec = {'q': st}
        try:
            cur.execute(st)
            rows = cur.fetchall() if cur.description else []
            rec['rows'] = [[txt(v) for v in r] for r in rows]
            if cur.description: rec['types'] = [d[1] for d in cur.description]
            cur.execute('SHOW WARNINGS'); rec['warn'] = [w[1] for w in cur.fetchall()]
        except pymysql.MySQLError as e:
            rec['err'] = e.args[0]; rec['msg'] = str(e.args[1])[:200]
        print(json.dumps(rec, ensure_ascii=False))
