#!/usr/bin/env python3
"""Compare two outputs of drive.py statement by statement (the message of an error is ignored): cmp.py A B [N]"""
import json, sys
a = [json.loads(l) for l in open(sys.argv[1])]; b = [json.loads(l) for l in open(sys.argv[2])]
assert len(a) == len(b)
ok = sum(1 for x in a if 'err' not in x); diff = []
for x, y in zip(a, b):
    assert x['q'] == y['q']
    if {k: v for k, v in x.items() if k != 'msg'} != {k: v for k, v in y.items() if k != 'msg'}:
        diff.append((x, y))
print('statements', len(a), 'accepted on first', ok, 'differences', len(diff))
for x, y in diff[: int(sys.argv[3]) if len(sys.argv) > 3 else 50]:
    print('Q ', x['q']); print('  84:', {k: v for k, v in x.items() if k != 'q'}); print('  94:', {k: v for k, v in y.items() if k != 'q'})
