#!/usr/bin/env python3
"""The differences of two outputs of drive.py, grouped by the head of the statement, with one example each:
   summarize.py A B"""
import json, sys, re, collections
a = [json.loads(l) for l in open(sys.argv[1])]; b = [json.loads(l) for l in open(sys.argv[2])]
c = collections.Counter(); ex = {}
for x, y in zip(a, b):
    sx = {k: v for k, v in x.items() if k != 'msg'}; sy = {k: v for k, v in y.items() if k != 'msg'}
    if sx != sy:
        key = re.sub(r"\(.*", "", x['q'])[:60] if 'ROLLUP' not in x['q'] else 'ROLLUP'
        key = 'CAST_DOUBLE' if 'AS DOUBLE' in x['q'] else key
        c[key] += 1; ex.setdefault(key, (x, y))
for k, n in c.most_common(): print(n, k); print('   ', ex[k][0]['q'][:200]); print('    A ', str({k2:v for k2,v in ex[k][0].items() if k2!='q'})[:300]); print('    B ', str({k2:v for k2,v in ex[k][1].items() if k2!='q'})[:300])
