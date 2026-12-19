#!/usr/bin/env python3
"""Run the probes of the OceanBase MySQL mode on a live server and record what it answers.

  tools/spec/oceanbase/probe.py --host 127.0.0.1 --port 2881 --user root@test --out tools/spec/oceanbase/4.4.2.1

Three inputs, all in this directory:
- constructs.tsv: one query per construct of [SqlFull.feature] (id, feature, query); the output constructs.out says
  for each one whether the server accepts it (the first row) or the error it raises; Test_OceanBase442.v checks that
  [ob_my_supports] agrees;
- values.test: statements and queries on values (collation, arithmetic, conversions, NULLs, functions); the output
  values.result is in the format of the result files of mysqltest (the statement, a header, the rows, or
  `ERROR code (state): message`), which tools/spec/sql2coq.py translates to conformance cases;
- server.sql: the version, the build and the defaults of the session; the output is server.txt;
- the other scripts NAME.test of this directory (the collections: collections-*.test, docs/COLLECTIONS.md): in
  the format of values.test, each in a new session of its own database; the output is NAME.result, which
  gen_cases.py translates to src/testing/Test_OB442_NAME.v.
`--scripts NAME.test ...` runs only those scripts (a group of functions records its own answers).

The values are the text which the server sends (no conversion by the client). The session is the default one of a
new connection: nothing is set, so the recorded results are those of the default [sql_mode] and collation.
"""
import argparse
from pathlib import Path

import pymysql

HERE = Path(__file__).resolve().parent


def connect(a, db=None):
    # no decoders: every value is returned as the text which the server sent
    conv = {k: v for k, v in pymysql.converters.conversions.items() if not isinstance(k, int)}
    return pymysql.connect(host=a.host, port=a.port, user=a.user, password=a.password, database=db, conv=conv,
                           charset='utf8mb4', autocommit=True)


def text(v):
    if v is None:
        return 'NULL'
    if isinstance(v, bytes):
        return v.decode('utf-8', 'replace')
    return str(v)


def run(cur, sql):
    """(header, rows) of a statement, or the line of its error"""
    try:
        cur.execute(sql)
    except pymysql.MySQLError as e:
        code, msg = (e.args + ('',))[:2]
        return 'ERROR %s: %s' % (code, ' '.join(str(msg).split('\n')[0].split()))
    if cur.description is None:
        return None
    return [d[0] for d in cur.description], [[text(v) for v in r] for r in cur.fetchall()]


def statements(src):
    """the statements of a script: separated by ';' at the end of a line; lines starting with '#' or '--' are
    comments"""
    out, cur = [], []
    for line in src.split('\n'):
        s = line.strip()
        if not cur and (not s or s.startswith('#') or s.startswith('-- ')):
            continue
        cur.append(line.rstrip())
        if s.endswith(';'):
            out.append('\n'.join(cur))
            cur = []
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--host', default='127.0.0.1')
    ap.add_argument('--port', type=int, default=2881)
    ap.add_argument('--user', default='root@test')
    ap.add_argument('--password', default='')
    ap.add_argument('--db', default='probe')
    ap.add_argument('--out', required=True)
    ap.add_argument('--scripts', nargs='*', help='only these scripts of this directory (NAME.test)')
    a = ap.parse_args()
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)

    if a.scripts is not None:
        for name in a.scripts:
            run_script(a, HERE / name, out / (Path(name).stem + '.result'))
        return

    con = connect(a)
    cur = con.cursor()
    cur.execute('DROP DATABASE IF EXISTS %s' % a.db)
    cur.execute('CREATE DATABASE %s' % a.db)
    con.close()

    # the server
    con = connect(a, a.db)
    cur = con.cursor()
    lines = []
    for st in statements((HERE / 'server.sql').read_text()):
        r = run(cur, st.rstrip(';'))
        if isinstance(r, tuple):
            for row in r[1]:
                lines.append('\t'.join(row))
        else:
            lines.append(str(r))
    (out / 'server.txt').write_text('\n'.join(lines) + '\n')
    con.close()

    # the constructs: each in a new session
    lines = ['id\tfeature\taccepted\tanswer']
    for row in (HERE / 'constructs.tsv').read_text().split('\n'):
        if not row.strip() or row.startswith('#'):
            continue
        pid, feat, sql = row.split('\t')
        con = connect(a, a.db)
        cur = con.cursor()
        for st in ('CREATE TABLE IF NOT EXISTS t (a INT, b INT)',
                   'DELETE FROM t', 'INSERT INTO t VALUES (1, 1), (1, 2), (2, NULL), (NULL, 3)'):
            cur.execute(st)
        r = run(cur, sql)
        con.close()
        if isinstance(r, tuple):
            ans = '; '.join(' '.join(x) for x in r[1])
            lines.append('%s\t%s\tyes\t%s' % (pid, feat, ans))
        else:
            lines.append('%s\t%s\tno\t%s' % (pid, feat, r))
    (out / 'constructs.out').write_text('\n'.join(lines) + '\n')

    # the values: one session for the whole script, as mysqltest
    con = connect(a, a.db)
    cur = con.cursor()
    lines = []
    for st in statements((HERE / 'values.test').read_text()):
        lines.append(st)
        r = run(cur, st.rstrip().rstrip(';'))
        if isinstance(r, tuple):
            lines.append('\t'.join(r[0]))
            lines += ['\t'.join(x) for x in r[1]]
        elif r is not None:
            lines.append(r)
    (out / 'values.result').write_text('\n'.join(lines) + '\n')
    con.close()

    for script in sorted(HERE.glob('*.test')):
        if script.name != 'values.test':
            run_script(a, script, out / (script.stem + '.result'))


def run_script(a, script, result):
    """a script NAME.test in a new database of its own, in one session; its answers in result"""
    db = a.db + '_' + ''.join(c if c.isalnum() else '_' for c in script.stem)
    con = connect(a)
    cur = con.cursor()
    cur.execute('DROP DATABASE IF EXISTS %s' % db)
    cur.execute('CREATE DATABASE %s' % db)
    con.close()
    con = connect(a, db)
    cur = con.cursor()
    lines = []
    for st in statements(script.read_text()):
        lines.append(st)
        r = run(cur, st.rstrip().rstrip(';'))
        if isinstance(r, tuple):
            lines.append('\t'.join(r[0]))
            lines += ['\t'.join(x) for x in r[1]]
        elif r is not None:
            lines.append(r)
    result.write_text('\n'.join(lines) + '\n')
    con.close()


if __name__ == '__main__':
    main()
