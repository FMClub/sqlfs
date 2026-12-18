#!/usr/bin/env python3
"""Runs the probes of the PolarDB-X dialect record (src/data/dialects/PolarDBX.v) on a server and writes, for each
NAME.sql of this directory, NAME.out: one line per statement, the statement, a tab, then its rows (columns separated
by a space, rows by ';', NULL for NULL) or ERROR and the error, without the request id and address that PolarDB-X
puts in its messages. The values are the text the server sends (no conversion by the driver).

Server: the Docker image polardbx/polardb-x (CN 5.6.29-PXC-5.4.19-SNAPSHOT, DN 8.0.32-X-Cluster-8.4.19):
  docker run -d --name pdx -p 8527:8527 polardbx/polardb-x:latest
Usage: run_probes.py [--host 127.0.0.1] [--port 8527] [NAME.sql ...]      (needs pymysql)
The statements of setup.sql run first, in database p (created by it), as ValScope's campaigns do (CREATE DATABASE,
mode drds by default)."""
import re
import sys
from pathlib import Path

import pymysql

HERE = Path(__file__).resolve().parent


def connect(host, port, db=None):
    return pymysql.connect(host=host, port=port, user='polardbx_root', password='123456', autocommit=True,
                           database=db, conv={})


def text(v):
    return 'NULL' if v is None else (v.decode('utf-8', 'replace') if isinstance(v, bytes) else str(v))


def run(cur, sql):
    out = []
    for q in sql.split(';\n'):
        q = '\n'.join(l for l in q.strip().split('\n') if not l.startswith('--')).strip()
        if not q:
            continue
        try:
            cur.execute(q)
            rows = cur.fetchall() if cur.description else ()
            res = ';'.join(' '.join(text(v) for v in r) for r in rows)
        except Exception as e:  # the error of the server is the result
            msg = re.sub(r'\[[0-9a-f]{16}\]\[[0-9.:]+\]\[\w+\]', '', str(e)).replace('\n', ' ')
            res = 'ERROR ' + msg[:240]
        out.append('%s\t%s' % (q.replace('\n', ' '), res))
    return out


def main():
    args, host, port = sys.argv[1:], '127.0.0.1', 8527
    while args and args[0].startswith('--'):
        if args[0] == '--host':
            host = args[1]
        elif args[0] == '--port':
            port = int(args[1])
        args = args[2:]
    c = connect(host, port)
    c.cursor().execute('CREATE DATABASE IF NOT EXISTS p')
    cur = connect(host, port, 'p').cursor()
    files = [Path(a) for a in args] or sorted(HERE.glob('*.sql'))
    files = sorted(files, key=lambda f: f.name != 'setup.sql')
    for f in files:
        lines = run(cur, f.read_text())
        (HERE / (f.stem + '.out')).write_text('\n'.join(lines) + '\n')
        print('%s: %d statements' % (f.name, len(lines)))


if __name__ == '__main__':
    main()
