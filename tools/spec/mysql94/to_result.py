#!/usr/bin/env python3
"""An output of drive.py as a result file of the conformance harness (the format of ../live_diff.py: each statement,
then for a query a header of its columns and its rows, tab separated); the statements which failed are left out.

  to_result.py RUN.jsonl > NAME.result      then   tools/spec/suite_run.sh MySQL94 NAME NAME.result
"""
import json
import sys

out = []
for line in open(sys.argv[1], encoding='utf-8'):
    r = json.loads(line)
    if 'err' in r:
        continue
    out.append(r['q'])
    if r.get('types'):
        out.append('\t'.join('c%d' % i for i in range(len(r['types']))))
        out += ['\t'.join('NULL' if v is None else v for v in row) for row in r['rows']]
print('\n'.join(out))
