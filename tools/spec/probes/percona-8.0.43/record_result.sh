#!/bin/sh
# Write the probes as a result file of the conformance format (the statement; the header and the rows, separated
# by tabs; or the error line), for tools/spec/sql2coq.py:
#   tools/spec/probes/percona-8.0.43/record_result.sh CLIENT... > probes.result
# The setup statements are written first (sql2coq.py replays them); the queries which read no table run in the
# same database.
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
"$@" < "$HERE/setup.sql" 2>/dev/null
grep -v '^DROP DATABASE\|^CREATE DATABASE\|^USE ' "$HERE/setup.sql"
grep -v '^#' "$HERE/probes.txt" | grep -v '^$' | while IFS='|' read -r label query; do
  case "$query" in *@@*|*mysql.func*|*version*) continue ;; esac
  printf '%s;\n' "$query"
  printf 'SET NAMES utf8mb4;\nUSE probe;\n%s;\n' "$query" | "$@" --batch 2>&1 \
    | grep -v 'Using a password on the command line' | sed -E 's/^(ERROR [0-9]+ \([0-9A-Z]+\)) at line [0-9]+:/\1:/'
done
