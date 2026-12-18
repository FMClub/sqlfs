#!/usr/bin/env python3
"""Runs the probes of a dialect record on a live TiDB server and records the outputs.

Each line of the probe file is `id|SQL` (a line starting with `#` is a comment, `@setup|SQL` runs a statement
of the setup and records nothing). The session is opened with `SET NAMES utf8mb4` and nothing else, so
the defaults of the server apply. Each output line is `id|rows` (rows separated by `;`, columns by a space,
NULL printed as `NULL`) or `id|ERROR code: message`.

  tools/spec/tidb/probe.py --host 127.0.0.1 --port 4000 --result probes_v8.5.3.result probes_v8.5.3.sql \
      > results_v8.5.3.txt

With --result, the run is also written in the format of TiDB's own recorded tests (tests/integrationtest/r:
the statement, then the column names and the rows separated by tabs, or `Error CODE: message`), which
tools/spec/sql2coq.py --dialect TiDB translates into cases of the model (tools/spec/tidb/check.sh).

Needs `pymysql`. The recorded server: `docker run -d -p 4000:4000 pingcap/tidb:v8.5.3`.
"""
import argparse
import sys

import pymysql


def cell(v):
    if v is None:
        return 'NULL'
    if isinstance(v, bytes):
        return v.decode('utf8', 'replace')
    return str(v)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--host', default='127.0.0.1')
    ap.add_argument('--port', type=int, default=4000)
    ap.add_argument('--user', default='root')
    ap.add_argument('--result')
    ap.add_argument('probes')
    a = ap.parse_args()
    # conv={}: every value is the text the server sends, not a Python number
    con = pymysql.connect(host=a.host, port=a.port, user=a.user, autocommit=True, conv={})
    cur = con.cursor()
    cur.execute('SET NAMES utf8mb4')
    res = ['SET NAMES utf8mb4;']
    for line in open(a.probes, encoding='utf8'):
        line = line.rstrip('\n')
        if not line.strip() or line.startswith('#'):
            continue
        pid, sql = line.split('|', 1)
        res.append(sql + ';')
        try:
            cur.execute(sql)
            rows = cur.fetchall() if cur.description else []
            out = ';'.join(' '.join(cell(v) for v in r) for r in rows)
            if cur.description:
                res.append('\t'.join(d[0] for d in cur.description))
                res.extend('\t'.join(cell(v) for v in r) for r in rows)
        except pymysql.MySQLError as e:
            code, msg = (e.args + ('',))[:2]
            out = 'ERROR %s: %s' % (code, ' '.join(str(msg).split()))
            res.append('Error %s: %s' % (code, ' '.join(str(msg).split())))
        if pid != '@setup':
            print('%s|%s' % (pid, out))
        elif out.startswith('ERROR'):
            sys.exit('setup failed: %s: %s' % (sql, out))
    if a.result:
        with open(a.result, 'w', encoding='utf8') as f:
            f.write('\n'.join(res) + '\n')


if __name__ == '__main__':
    main()
