#!/bin/sh
# Runs probes.txt and materialize.txt on a MariaDB server and writes results.txt and materialize_results.txt
# next to them.
#   tools/spec/dialect_probes/mariadb-12.0.2/run.sh CONTAINER [PASSWORD]
# CONTAINER is a Docker container of the image mariadb:12.0.2, started with
#   docker run -d --name mdb12 -e MARIADB_ROOT_PASSWORD=pw mariadb:12.0.2
# The client is the one of the image (mariadb 12.0.2). Each probe runs in a new connection, after SET NAMES utf8mb4.
set -e
HERE="$(cd "$(dirname "$0")" && pwd)"
C="${1:?container}"; PW="${2:-pw}"
OUT="$HERE/results.txt"
{
  echo "# $(docker exec "$C" mariadb -uroot -p"$PW" -N -B -e 'select version()') ($(docker inspect --format '{{.Image}}' "$C"))"
  grep -v '^#' "$HERE/probes.txt" | grep -v '^$' | while IFS='|' read -r id q; do
    r=$(printf 'SET NAMES utf8mb4;\n%s;\n' "$q" | docker exec -i "$C" mariadb -uroot -p"$PW" -N -B 2>&1 | tr '\t' ' ' | tr '\n' ';' || true)
    case "$r" in *ERROR*) r=$(echo "$r" | sed -E 's/^.*ERROR ([0-9]+) \(([0-9A-Z]+)\)[^:]*: ([^;]{0,70}).*$/ERROR \1 (\2): \3/');; esac
    echo "$id|$r"
  done
} > "$OUT"
# the cases of Test_Materialize.v, on the tables of that file
docker exec "$C" mariadb -uroot -p"$PW" -e "create or replace database m; create table m.t(y int); insert into m.t values (-1),(0),(0); create table m.u(x int); insert into m.u values (1),(2),(-1),(3);"
grep -v '^#' "$HERE/materialize.txt" | grep -v '^$' | while IFS='|' read -r id q; do
  r=$(printf 'SET NAMES utf8mb4;\n%s;\n' "$q" | docker exec -i "$C" mariadb -uroot -p"$PW" -N -B m 2>&1 | tr '\t' ' ' | tr '\n' ';' || true)
  echo "$id|$r"
done > "$HERE/materialize_results.txt"
