# Probes of Percona Server 8.0.43-34

The evidence for `src/data/dialects/Percona.v` (see [docs/closeouts/Percona.md](../../../../docs/closeouts/Percona.md)).
Recorded on 2026-12-18 on the Docker images `percona/percona-server:8.0.43` (`8.0.43-34`, revision `e2841f91`),
`mysql:8.0.43` and `mysql:8.4.7`, with the `mysql` client of each image.

| File | Content |
|---|---|
| `probes.txt` | the probes: `label\|query` |
| `setup.sql` | the table `probe.t` which the probes read |
| `run_probes.sh` | runs every probe in its own connection (after `SET NAMES utf8mb4`) and prints `label\|output` |
| `out-ps80.txt`, `out-my80.txt`, `out-my84.txt` | the outputs on Percona 8.0.43-34, MySQL 8.0.43 and MySQL 8.4.7 |
| `record_result.sh`, `probes-ps80.result` | the probes and Percona's outputs in the format of the conformance results, for `tools/spec/sql2coq.py` |
| `model-check.txt` | the cases of `probes-ps80.result` on which the model (`Percona`) differs from the server |

To record again:

```sh
docker run -d --name ps80 -e MYSQL_ROOT_PASSWORD=pw percona/percona-server:8.0.43
tools/spec/probes/percona-8.0.43/run_probes.sh docker exec -i ps80 mysql -uroot -ppw > out-ps80.txt
tools/spec/probes/percona-8.0.43/record_result.sh docker exec -i ps80 mysql -uroot -ppw > probes-ps80.result
python3 tools/spec/sql2coq.py --dialect Percona --lenient --outdir /tmp/spec probes-ps80.result
cp /tmp/spec/Spec_probes_ps80.v src/ && (cd src && sh ../tools/spec/compile_spec.sh Spec_probes_ps80.v)
```
