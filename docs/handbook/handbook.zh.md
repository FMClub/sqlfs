# SQLFormalSemantics 手册

[English](handbook.en.md) · [网页](../site/index.zh.html) · [幻灯片](../slides/slides.zh.html)

本手册讲解 SQLFormalSemantics（简称 sqlfs）的代码：各部分做什么、彼此如何衔接、主要的定义与定理及其所在文件、如何构建、测试和运行一致性测试，以及哪些部分是被信任的。下文提到的每个文件或目录都是指向仓库内的相对链接，本地检出后可以直接点开。

本手册描述的是 `feature/pipeline-dev` 分支的提交 `9773c5f`（2026 年 11 月），即 pull request #80 和 #81 的合并，它们加入了本手册、网页和幻灯片；代码和其余文档与 `79e0829` 相同。文中关于 SQLMRLab 的说法以 SQLMRLab 的 `feature/pipeline-dev` 分支、提交 `3167ef9` 为准。文中引用的数字都来自仓库中的文件，并在引用处注明出处。第 15 节列出正在进行的工作和接下来会变化的内容。

## 目录

1. [这个库是什么](#1-这个库是什么)
2. [仓库结构](#2-仓库结构)
3. [构建与检查](#3-构建与检查)
4. [基础层：集合、项、三值逻辑、元组](#4-基础层集合项三值逻辑元组)
5. [论文片段：Sql.v 与关系代数](#5-论文片段sqlv-与关系代数)
6. [SqlFull.v：查询语言的语义](#6-sqlfullv查询语言的语义)
7. [值与具体实例](#7-值与具体实例)
8. [方言](#8-方言)
9. [定理](#9-定理)
10. [构建中的测试](#10-构建中的测试)
11. [与真实数据库的一致性测试](#11-与真实数据库的一致性测试)
12. [工具](#12-工具)
13. [其他文档](#13-其他文档)
14. [信任基础](#14-信任基础)
15. [现状与后续变化](#15-现状与后续变化)

---

## 1. 这个库是什么

SQLFormalSemantics 是用 Coq（8.15 版；Coq 现已更名为 Rocq）写成的、机械化且可执行的 SQL 查询形式语义。它分三层。

- **论文片段。** Véronique Benzaken 与 Évelyne Contejean 的原始开发（[AUTHORS](../../AUTHORS)），是 CPP 2019 论文 *A Coq mechanised formal semantics for realistic SQL queries: formally reconciling SQL and bag relational algebra* 的配套代码（见 [README](../../README.md)）。它形式化了带包（bag）集合运算的 `SELECT ... FROM ... WHERE ... GROUP BY ... HAVING` 查询块，并证明其与扩展关系代数等价（[Sql.v](../../src/data/sql/Sql.v)、[SqlAlgebra.v](../../src/data/sql/SqlAlgebra.v)）。
- **SqlFull.v。** 面向真实数据库完整查询语言的扩展（[SqlFull.v](../../src/data/sql/SqlFull.v)）：外连接与 lateral 连接、带或不带 `ALL` 的集合运算、标量子查询、`IN`/`EXISTS`/量词子查询、`CASE`、带 `FILTER`/`DISTINCT`/`ORDER BY` 的聚合、分组集、窗口函数、`ORDER BY`/`OFFSET`/`LIMIT`/`FETCH`、`WITH [RECURSIVE]`、表函数，以及把执行失败当作值处理。语义本身是一个 Coq 函数：查询通过计算（`vm_compute`）求值，定理也针对同一个函数证明。
- **方言。** SQL 是一族语言。`SqlFull.v` 的核心是通用的，各引擎之间的差异集中在一个记录（record）里。库中有 PostgreSQL、MySQL、MariaDB、TiDB、Percona Server、PolarDB、SQLite 以及 OceanBase（MySQL 模式与 Oracle 模式）的记录（[src/data/dialects](../../src/data/dialects/)）。

语义之外还有：把真实数据库录制下来的测试套件放到模型中重放的一致性测试框架（[tools/spec](../../tools/spec/)），抽取得到的 OCaml 解释器（[tools/extraction](../../tools/extraction/)），以及函数表文档的生成与检查工具（[tools/functions](../../tools/functions/)、[tools/docs](../../tools/docs/)）。

本库作为 SQLMRLab 的子模块开发。SQLMRLab 把它构建为名为 `sqlfs` 的库（不含 `src/testing/`），并在自己的仓库里用 `SqlFull.v` 做三件事：在 MySQL 8.4 记录（[Versions.v](../../src/data/dialects/Versions.v) 中的 `MySQL84`）上证明查询之间的蜕变关系；证明它测试的每条规范文本（查询，或带聚合、`GROUP BY`、`HAVING` 的值查询）都与其翻译结果经 `eval_squery` 求得的行相同，前提是数据库只含整数、NULL 和二进制排序规则 `utf8mb4_0900_bin` 下的字符串（算术中不出现字符串，结果不超出 BIGINT），这一结论在 MySQL 8.4 记录上成立，并借助"两条记录在所用值上一致时求值结果相同"的合同性，也在 MariaDB 记录（[MariaDB.v](../../src/data/dialects/MariaDB.v) 中的 `MariaDB`）上成立；运行时用一个更快的求值器计算这些行，该求值器借助 [SqlInduction.v](../../src/data/sql/SqlInduction.v) 的归纳原理被证明与 `eval_squery` 相等。它遇到的与本库有关的 MySQL 8.4.13 行为记录在 [OPEN_ISSUES.md](../OPEN_ISSUES.md) 的 I12 中。本手册只讨论本库。

## 2. 仓库结构

| 路径 | 内容 |
|---|---|
| [src/_CoqProject](../../src/_CoqProject) | 构建要编译的文件列表，按顺序排列（逻辑根为 `SQLFS`） |
| [src/common](../../src/common/) | 有序集合、列表、置换、排序、划分、有限集与有限包、树、单子 |
| [src/terms](../../src/terms/) | 一阶项、代换、匹配、合一 |
| [src/logic](../../src/logic/) | 三值逻辑（[Bool3.v](../../src/logic/Bool3.v)）与带量词的公式（[Formula.v](../../src/logic/Formula.v)） |
| [src/data/flat](../../src/data/flat/) | 元组（`Tuple.Rcd`）、环境、项与聚合的解释、论文语言的良构性 |
| [src/data/sql](../../src/data/sql/) | 两套语义（`Sql.v`、`SqlFull.v`）、关系代数及相关定理 |
| [src/data/proof_of_concept](../../src/data/proof_of_concept/) | 具体的值（[Values.v](../../src/data/proof_of_concept/Values.v)）、IEEE 浮点数、日期、JSON、哈希、元组实例、语法的便捷构造子 |
| [src/data/dialects](../../src/data/dialects/) | 方言记录及其函数表、排序规则（collation）、正则表达式、版本、类型、结果文本 |
| [src/testing](../../src/testing/) | 构建时用计算检查的示例、一致性测试框架的运行器、假设检查；[slt/](../../src/testing/slt/) 是 sqllogictest 样本；[legacy/](../../src/testing/legacy/) 是不参与构建的原始开发文件 |
| [tools/spec](../../tools/spec/) | SQL 前端（`sql2coq.py`、`slt2coq.py`、`sqlprint.py`）与一致性测试运行脚本 |
| [tools/extraction](../../tools/extraction/)、[tools/sqlfs_run.py](../../tools/sqlfs_run.py) | 抽取的 OCaml 解释器与命令行运行器 |
| [tools/functions](../../tools/functions/)、[tools/docs](../../tools/docs/)、[tools/collation](../../tools/collation/) | 函数目录与出处、生成的方言表、排序规则权重生成器 |
| [tools/check_hygiene.py](../../tools/check_hygiene.py)、[tools/check_axioms.py](../../tools/check_axioms.py) | 对 Coq 源码和定理假设的检查 |
| [docs](../) | 设计与状态文档（第 13 节）以及本文档集 |
| [.github/workflows/build.yml](../../.github/workflows/build.yml) | 持续集成 |

## 3. 构建与检查

### 环境与构建

本库用 Coq 8.15 编译（在 8.15.2 上验证；[opam 文件](../../coq-sqlformalsemantics.opam) 要求 `>= 8.15` 且 `< 8.16~`）。顶层 [Makefile](../../Makefile) 先用 `coq_makefile` 从 [src/_CoqProject](../../src/_CoqProject) 生成 `src/Makefile`，再进行构建：

```
make            # 库本身以及 _CoqProject 中列出的 src/testing 下的全部示例
make install
make clean
```

构建本身就是主要的测试集：`src/testing` 中的 `Test_*.v` 文件和 sqllogictest 样本都在 `_CoqProject` 里，其中每个示例都用 `vm_compute; reflexivity` 检查（第 10 节）。语义的改动一旦破坏了已记录的行为，构建就会失败。

### 持续集成中的检查

[.github/workflows/build.yml](../../.github/workflows/build.yml) 在每次推送到 `main` 以及每个拉取请求上运行以下步骤，每一步都可以在仓库根目录下本地运行：

| 步骤 | 命令 | 检查内容 |
|---|---|---|
| 构建 | `make -j2` | 库与示例（Coq 8.15 的 Docker 镜像） |
| 无公理 | `(cd src && coqc -R . SQLFS testing/Assumptions.v)` 的输出中不能有 `Axioms:` | [Assumptions.v](../../src/testing/Assumptions.v) 中的 60 个结果都是封闭的 |
| 只用函数外延性 | `(cd src && coqc -R . SQLFS testing/AssumptionsExt.v) \| python3 tools/check_axioms.py` | [AssumptionsExt.v](../../src/testing/AssumptionsExt.v) 中的 6 个结果除 `functional_extensionality_dep` 外不用任何公理 |
| 出处 | `python3 tools/functions/check_provenance.py` | 函数表中的每个名字都在 [docs/functions](../functions/) 中有描述并注明来源 |
| 卫生检查 | `python3 tools/check_hygiene.py` | 参与构建的文件中没有 `Admitted`、`admit` 或 `Axiom`；核心（`src/data/sql`）不导入任何方言；方言之间互不导入（MySQL 家族导入 `MySQL.v` 除外） |
| 往返 | `python3 tools/spec/sqlprint.py --dialect MySQL tools/spec/roundtrip_samples.sql` | 解析、打印、再解析得到同一棵树 |
| 翻译器测试 | `python3 tools/spec/test_sql2coq.py` | 一致性翻译器的回归测试（27 个，即文件中 `@test` 标注的函数） |
| 样本（单独的任务） | `sh tools/spec/gen_slt_regression.sh /tmp/sqllogictest` 后执行 `git diff --exit-code src/testing/slt` | 从记录的 sqllogictest 提交 `c93ac41` 重新生成的样本与仓库中完全一致 |

贡献规则见 [AGENTS.md](../../AGENTS.md)：写入仓库的一切内容都用英文；发布的每个提交都必须通过上述 CI；拉取请求的分支在合并后删除。

## 4. 基础层：集合、项、三值逻辑、元组

这几层来自原始开发，上面的所有代码都依赖它们。

- **集合**（[src/common](../../src/common/)）。[OrderedSet.v](../../src/common/comparison/OrderedSet.v) 定义 `Oset.Rcd`（带可判定全序的类型）和 `Oeset.Rcd`。有限集和有限包分别是 [FiniteSet.v](../../src/common/sets/FiniteSet.v)（`Fset`）、[FiniteBag.v](../../src/common/sets/FiniteBag.v)（`Febag`）和 [FiniteCollection.v](../../src/common/sets/FiniteCollection.v)（`Fecol`），由 [FiniteSetImpl.v](../../src/common/sets/FiniteSetImpl.v) 中的平衡树实现。列表、置换、排序和划分在 [src/common/lists](../../src/common/lists/)。
- **项**（[src/terms](../../src/terms/)）：一阶项、代换、匹配与合一，供关系代数及其优化器使用。
- **三值逻辑**（[Bool3.v](../../src/logic/Bool3.v)）。`Bool.Rcd` 是真值的抽象记录（`true`、`false`、`andb`、`orb`、`negb` 及其定律）；`Bool3` 是取值为 `true3`、`false3`、`unknown3` 的实例，即 SQL 的逻辑。[Formula.v](../../src/logic/Formula.v) 提供在包上量化的公式（`interp_quant`、`interp_conj`）以及 `IN` 的逐分量比较（`in_match`）。
- **元组**（[src/data/flat](../../src/data/flat/)）。[FTuples.v](../../src/data/flat/FTuples.v) 定义记录 `Tuple.Rcd`：属性、值和元组的类型，元组是从一个属性集合到值的有限映射（`labels`、`dot`、`mk_tuple`、`join_tuple`），以及谓词、函数符号、聚合与它们的默认解释。`src/data/sql` 中的一切都对任意 `Tuple.Rcd` 通用。[FlatData.v](../../src/data/flat/FlatData.v) 汇总了这一层（环境、项的解释、投影、论文语言的良构性）。

## 5. 论文片段：Sql.v 与关系代数

- [Sql.v](../../src/data/sql/Sql.v)：论文语言的语法与包语义（`eval_sql_query`），`WHERE` 是三值的，`GROUP BY` 按集合分组（`make_groups`）。
- [SqlAlgebra.v](../../src/data/sql/SqlAlgebra.v)：扩展关系代数、从 `Sql.v` 到代数的翻译，以及可靠性定理 `sql_query_to_alg_is_sound`：查询与其翻译得到相同的包。
- [SqlExt.v](../../src/data/sql/SqlExt.v)、[SqlAlgebraExt.v](../../src/data/sql/SqlAlgebraExt.v)：论文语言加上连接的扩展。

`Sql.v` 有两处已记录的与 SQL 的偏差，目前保持不变（[SQL_COVERAGE.md](../SQL_COVERAGE.md) 的 A4、A6；[OPEN_ISSUES.md](../OPEN_ISSUES.md) 的 I1）：没有 `GROUP BY` 的聚合查询在空输入上不返回行（SQL 返回一行），因为等价性证明依赖 `make_groups` 的现有定义；`FROM` 子句中同名属性的项会被合并，因为元组是按名字组织的。`SqlFull.v` 返回 SQL 规定的那一行，是参考语义；第 9.1 节的定理在两者一致的范围内把它们联系起来。

## 6. SqlFull.v：查询语言的语义

[SqlFull.v](../../src/data/sql/SqlFull.v) 是本库的核心。文件中的所有内容都在一个 `Section` 内，其假设为：

- `T : Tuple.Rcd`，值与元组的实例；
- `relname` 及其序 `ORN`，表名；
- `O : dialect T`，方言记录；
- `basesort : relname -> setA` 与 `instance : relname -> bagT`，数据库的模式与内容。

> 注意：文件头部注释仍写着“运行时错误用 NULL 表示”。那是 TODO 1.1 之前的状态；现在的代码把失败表示为一个值（第 6.6 节）。

### 6.1 语义的模块结构

```
            src/common   src/terms
                 \          /
                src/logic (Bool3, Formula)
                     |
                src/data/flat (Tuple.Rcd, FlatData)
                 /                     \
   Sql.v -- SqlAlgebra.v           SqlFull.v  <-- 记录 [dialect]
      \         |                 /    |    \
       SqlRelate*.v  ------------+  SqlFullFacts, SqlGroupFacts, Oracles,
                                    SqlSorts, SqlScoping, SqlScopeQuery,
                                    SqlInduction -> SqlCongruence, SqlRename,
                                    SqlPositional
                                       |
   proof_of_concept: Values.v (NullValues), IEEE, Temporal, Json, Hash,
                     TuplesImpl, GenericInstance (TNull), SqlSyntax, SqlFullSyntax
                                       |
   dialects: Dialects.v (vsem, dialect_of, TD, to_dialect)
             工具集: ValueKit, StringFuns, Collation(+Data), Regex(+Funs), Aggregates,
                     TemporalFuns, JsonFuns, SystemFuns, PgNumFormat, Arity
             方言记录: PostgreSQL, MySQL (mysql_vs) -> MariaDB, TiDB, Percona, PolarDB,
                       OceanBase（MySQL 与 Oracle 模式）, SQLite
             涉及全部方言: Versions, Refinement, Renaming, Typing, TypeOf,
                           ResultText, Positional
                                       |
   src/testing: Test_*.v, slt/, SpecRunner.v, SltRunner.v, Assumptions*.v
```

箭头对应各文件中的 `Require` 语句。核心（`src/data/sql`）不导入任何方言，这一点由 [check_hygiene.py](../../tools/check_hygiene.py) 检查。

### 6.2 方言记录

`dialect`（定义在 `SqlFull.v` 中）汇集了求值需要知道的引擎信息。各字段如下：

| 字段 | 作用 |
|---|---|
| `is_null`、`null` | 什么是 NULL；类型未知时使用的 NULL |
| `truth_of_value`、`value_of_truth` | 把值当作条件、把条件当作值（PostgreSQL 中是布尔值，MySQL 和 SQLite 中是 1/0） |
| `eq3` | `IN` 使用的三值相等 |
| `order`、`nulls_smallest` | `ORDER BY` 在非 NULL 值上的全序，以及 NULL 的默认位置 |
| `canon` | `GROUP BY`、`DISTINCT`、集合运算和 `DISTINCT` 聚合使用的值的键（例如大小写不敏感排序规则下的大小写折叠） |
| `value_of_Z`、`rat_of`、`value_of_rat` | 排名函数的整数、`RANGE` 窗口框架的数值键、`PERCENT_RANK`/`CUME_DIST` 的值 |
| `known_symbol`、`known_predicate`、`known_aggregate` | 方言具有哪些名字（用于接受性检查） |
| `is_error`、`error`、`err_attr` | 失败值，以及标记失败行的属性 |
| `lazy_symbol` | 不对全部参数求值的函数（`COALESCE`、`IF`、`NVL2`） |
| `pred_error` | 在给定参数上会失败的谓词 |
| `scalar_first_row` | 返回多行的标量子查询取第一行（SQLite），而不是报错 |
| `const_of`、`truth_error` | 字面量的值；不能当作条件的值（PostgreSQL） |
| `attr_affinity`、`cmp_coerce` | SQLite 的亲和性（affinity）及比较前的类型转换 |
| `unify_column` | 集合运算结果中某列的值按该列的类型统一（MySQL 的 `DECIMAL` 精度） |
| `window_arg`、`window_result` | 窗口函数的参数和结果在窗口计算时被方言保存成的值（MySQL 家族把 `DECIMAL` 参数舍入到它的 scale，MySQL 对结果也这样做） |
| `tmp_store`、`merge_subquery_items` | 临时表保存的值，以及决定派生表或公共表表达式被合并还是被物化的规则（`squery_merges`、`tmp_rows`：在 MySQL 家族中，被物化的派生表、公共表表达式、递归公共表表达式，以及作为标量子查询读取的集合运算，会把 `DECIMAL` 舍入到它的 scale；见 [Test_Materialize.v](../../src/testing/Test_Materialize.v)） |
| `table_fun` | 表函数（`generate_series`、`json_each`、`JSON_TABLE` 等） |
| `interp_fun`、`interp_pred`、`interp_agg` | 函数符号、谓词和聚合的含义 |

这些解释是记录的字段，而不是实例 `T` 的一部分：所有方言都在相同的类型上对查询求值，所以两个方言的求值结果可以直接比较（第 9.3 节）。

### 6.3 语法

语法是一个互递归的归纳类型族：

| 类型 | 构造子（含义） |
|---|---|
| `sexpr`（表达式） | `E_Const`、`E_Col`、`E_Fun`（函数符号作用于参数）、`E_Agg`（`agg([DISTINCT] e) FILTER (WHERE c)`）、`E_AggX`（带分隔符和 `ORDER BY` 的聚合：`string_agg`、`group_concat`、`listagg`）、`E_Case`、`E_Cond`（条件作为值）、`E_Sub`（标量子查询）、`E_Grouping` |
| `scond`（条件） | `C_Conj`（`AND`/`OR`）、`C_Not`、`C_True`、`C_Pred`（谓词：`=`、`<`、`IS NULL`、`LIKE` 等）、`C_Expr`（值作为条件）、`C_Quant`（`op ANY/ALL (q)`）、`C_In`（`(e1, ..., en) IN (q)`）、`C_Exists` |
| `squery`（查询） | `SQ_Table`、`SQ_Set`（带 `ALL` 或 `DISTINCT` 的 `UNION`/`INTERSECT`/`EXCEPT`）、`SQ_Select`、`SQ_Order`（`ORDER BY ... OFFSET ... LIMIT`）、`SQ_Fetch`（`FETCH FIRST ... ROWS ONLY / WITH TIES`、`PERCENT`）、`SQ_Window`、`SQ_With`、`SQ_WithRec` |
| `sspec`、`sselect`、`sitem` | `SELECT` 块 `Select sq s lf w g h`（量词、选择列表或 `*`、`FROM` 项、`WHERE`、分组、`HAVING`）；`S_As e a` 给选择项命名 |
| `sfrom` | `Fr_Query q rho`（对查询的属性重命名，即表别名）、`Fr_Join jt lateral f1 f2 c`、`Fr_Fun`（表函数） |
| `sgroup` | `G_Fine`（无 `GROUP BY`）、`G_By`、`G_Sets`、`G_Rollup`、`G_Cube` |
| `sorder`、`swindow`、`swfun` | `O_By e dir nulls`；`W_As f partition order a`；窗口函数（框架上的聚合、`ROW_NUMBER`、`RANK`、`DENSE_RANK`、`NTILE`、`PERCENT_RANK`、`CUME_DIST`、`LAG`、`LEAD`、`FIRST_VALUE`、`LAST_VALUE`、`NTH_VALUE`，以及表示 `IGNORE NULLS`/`FROM LAST` 的 `W_Opts`） |

框架（`frame`、`frame_bound`、`exclusion`）有 `ROWS`、`GROUPS`、`RANGE` 三种模式，并支持排除子句。元组按名字组织，因此 `FROM` 各项的属性应两两不同；前端按位置把结果列命名为 `c0`、`c1` 等。部分构造是派生形式：`C_And_N`、`E_Case_N`、`SQ_Row`、`SQ_Values`、`Fr_Cross`，更多见 [SqlFullSyntax.v](../../src/data/proof_of_concept/SqlFullSyntax.v)（第 7.3 节）。

### 6.4 构造与接受性

`feature` 列出并非所有方言都接受的构造（`F_Full_Join`、`F_Lateral`、`F_Intersect_All`、`F_Filter_Agg`、`F_Nulls_Order`、`F_Grouping_Sets`、`F_Bare_Column`、`F_Fetch_Ties`、`F_Range_Keys` 等，共 33 个构造子）。`use` 是查询可能需要方言提供的东西：一个构造（`U_Feature`）、一个带参数个数的函数（`U_Symbol`）、一个表函数、一个谓词或一个聚合。`squery_uses q` 列出这些需求，`accepted_by supports q` 检查方言是否全部具备；`accepted_mono` 说明支持更多构造的方言接受更多查询。接受性与求值是分开的：未知函数照样可以求值（得到一个错误值），一致性测试框架两者都检查。

### 6.5 环境

表达式在环境 `senv` 中求值。环境是一个切片（slice）栈，最内层的查询块在最前面。每个 `slice` 包含一个属性集合、一组元组（分组前是一个元组，分组后是该组的所有行），以及当前分组集隐藏的分组表达式（它们在该分组集中读作 NULL）。`lookup` 在绑定某列的最内层切片中查找该列。`cte_env` 保存当前作用域内的公用表表达式（CTE）及其行。

聚合属于某个查询块：`agg_env` 把聚合交给绑定其某一列的最内层切片，所以 `SELECT (SELECT sum(t.a) FROM u) FROM t` 聚合的是 `t` 的行，`HAVING ... EXISTS (...)` 中的相关聚合在外层块的各组上求值。若一个没有 `GROUP BY` 的块在 `SELECT`、`HAVING` 或 `ORDER BY` 中含有属于本块的聚合，`implicit_group` 就把它变成只有一组的聚合查询。

### 6.6 三值逻辑与失败

条件求值为 `bool3`（`eval_scond`）：`AND`、`OR`、`NOT` 遵循 `Bool3` 的逻辑；`WHERE`、`ON`、`HAVING` 和 `FILTER` 只保留条件为真（`is_true3`）的行。

失败（PostgreSQL 中的除零、无效转换、返回多行的标量子查询、不终止的递归）是一个值 `error k`，它永远不是 NULL（[OPEN_ISSUES.md](../OPEN_ISSUES.md) 的 I3）。求值过程从不丢失失败：

- `E_Fun` 返回第一个失败的参数（`first_error`），惰性函数不求值的参数除外；
- `scond_raises` 判断条件是否失败；连接词只有在另一个操作数不能决定结果时才失败（`FALSE AND error` 是 `FALSE`）。SQL 不规定求值顺序，这是唯一与求值顺序无关的选择；
- 所有会丢弃行的操作都保留失败行（`row_error`、`err_row`、`keep_errors`）；
- 若结果中有失败行，`eval_query_result` 返回 `QR_Error`，否则返回 `QR_Rows l`。

### 6.7 一个查询如何求值

```
  SQL 文本 ──(tools/spec/sql2coq.py，或手写)──▶ squery TNull              (SqlFullSyntax.v)
                                                  │ to_dialect d           (Dialects.v)
                                                  ▼
                                             squery (TD d)
  数据库: basesort, instance ─────────────┐       │
  vsem d ──dialect_of d──▶ dialect (TD d) ┼──▶ eval_squery nil nil q        (SqlFull.v)
                                          │       │  SQ_Select → eval_sspec:
                                          │       │    FROM   eval_sfrom, cross_product / eval_join
                                          │       │    WHERE  eval_scond（bool3），保留失败行
                                          │       │    GROUP  grouping_part（canon 键），隐式分组
                                          │       │    HAVING、选择项：在组环境中 eval_sexpr
                                          │       │    DISTINCT dedup_on（canon）
                                          │       │  E_Fun f l → interp_fun（方言函数表中的条目）
                                          ▼       ▼
                                 list tuple ──▶ eval_query_result: QR_Rows rows | QR_Error
                                                  │ vs_client / result_text   (Dialects.v, ResultText.v)
                                                  ▼
                                        与引擎客户端打印一致的单元格
```

求值由互递归不动点 `eval_sexpr`、`eval_scond`、`scond_raises`、`eval_squery`、`eval_sspec`、`eval_sfrom` 完成：

- **`SQ_Table r`**：若作用域中有名为 `r` 的 CTE，取其行，否则取 `Febag.elements (instance r)`。
- **`SQ_Select`**（`eval_sspec`）：对 `FROM` 各项求值并用 `cross_product` 组合；`WHERE` 过滤；`grouping_part` 按 `GROUP BY` 的键分组（隐式分组时只有一组，分组集时每个集合一次分组）；`HAVING` 过滤各组；选择列表在每组的环境中求值；`DISTINCT` 按 `canon` 去重。`eval_select` 把这一分解写成一个等式。
- **连接**（`eval_sfrom`、`eval_join`）：在组合后的元组上做内、左、右、全连接；lateral 连接在每个左侧行的环境中对右侧求值；外连接用 `null_tuple` 填充。
- **集合运算**（`eval_set_op`）：`UNION ALL` 直接拼接；`INTERSECT ALL` 取重数的最小值，`EXCEPT ALL` 取重数之差（在规范化元组上用 `filter_occ`、`tuple_count`）；`DISTINCT` 形式去重。两侧必须有相同的属性集合（sort），`unify_rows` 按方言为每列确定类型。
- **子查询**：`E_Sub` 无行时为 NULL，一行时为该值，多行时报错（除非 `scalar_first_row`）；`C_In` 用 `row_eq3` 逐分量比较行；`C_Quant` 在各行上量化一个谓词；`C_Exists` 判断是否有行。
- **聚合**（`E_Agg`、`E_AggX`）：取所属组中通过 `FILTER` 的行，计算参数值，按 `canon` 做 `DISTINCT`（`quantify`），再调用 `interp_agg`；`E_AggX` 先按其键排序并穿插分隔符。
- **排序**（`SQ_Order`、`SQ_Fetch`）：按键稳定排序（`sort_on`、`compare_value`，考虑 `nulls_smallest` 和 `NULLS FIRST/LAST`），然后 `offset_limit`，或带并列与百分比的 `FETCH`。排序键可以是输出列，也可以是本块中的任意表达式。
- **窗口**（`SQ_Window`、`eval_window`、`eval_wsem`）：对行分区、排序，在每行的框架上计算各窗口函数（`frame_rows`、`peer_groups`）。
- **`WITH`**：`SQ_With` 对 CTE 求值一次并绑定；`SQ_WithRec` 在工作表上迭代递归项（`rec_loop`），`UNION ALL` 追加，`UNION` 只保留新行，最多 `rec_fuel` = 1000 步；到那时仍未到达不动点的递归得到一个失败行。

结果有三种形式：`eval_query_list q`（行的列表）、`eval_query_bag q`（包）、`eval_query_result q`（行或失败）。对于有序查询，`order_groups` 给出按顺序排列的并列组，`allowed_ordered` 刻画引擎可能给出的顺序（同一并列组内顺序任意，`LIMIT` 可截断最后一组）；一致性运行器用到了它（`ties_ok`，第 11.3 节）。

[READING_A_RULE.md](../guides/READING_A_RULE.md) 跟踪了 `SELECT 1 / 0` 从文本到结果的全过程：在 MySQL 中得到一行 `NULL`，在 PostgreSQL 中得到错误 `division by zero`。

### 6.8 SqlFull.v 周边的静态检查

- [SqlWellFormed.v](../../src/data/sql/SqlWellFormed.v)、[SqlScoping.v](../../src/data/sql/SqlScoping.v)：查询的良构性以及表达式和条件的作用域。
- [SqlSorts.v](../../src/data/sql/SqlSorts.v)：查询及其行的属性集合（`eval_sorts`）。
- [Typing.v](../../src/data/dialects/Typing.v)、[TypeOf.v](../../src/data/dialects/TypeOf.v)：表达式和列的静态类型（`stype`），以及各数据库家族对 `UNION`、`CASE`、`COALESCE` 各分支计算公共类型的方式（`common_type_of`；`None` 表示引擎报错）。
- [SqlInduction.v](../../src/data/sql/SqlInduction.v)：互递归语法上的归纳原理（`ind_q`），合同性、作用域和重命名的证明都用到它（在本仓库之外，SQLMRLab 证明其更快的求值器等于 `eval_squery` 时也用到它）。

## 7. 值与具体实例

### 7.1 值

[Values.v](../../src/data/proof_of_concept/Values.v) 中的模块 `NullValues` 定义了各方言的值。每个值域都用 `option` 提升，`None` 是该值域的 NULL：

| 构造子 | 值域 |
|---|---|
| `Value_string` | `CHAR` / `VARCHAR` / `TEXT` |
| `Value_Z` | `BIGINT`；其他整数宽度和 `BIGINT UNSIGNED` 用 `Value_I (z, w)` |
| `Value_bool` | `BOOLEAN` |
| `Value_Q` | 精确的（规范化）有理数 |
| `Value_D` | 精确小数，记录保存的位数和显示精度（`1.50` 是 `(3/2, 2, 2)`） |
| `Value_F` | binary64 / binary32 浮点数及特殊值（[IEEE.v](../../src/data/proof_of_concept/IEEE.v)） |
| `Value_C` | 带显式排序规则的字符串 |
| `Value_T` | 日期、时间、带或不带时区的时间戳（[Temporal.v](../../src/data/proof_of_concept/Temporal.v)） |
| `Value_V` | PostgreSQL 的时间间隔 |
| `Value_J` | JSON 值（[Json.v](../../src/data/proof_of_concept/Json.v)） |
| `Value_Err` | 失败及其种类 |

`Values.v` 还包含以 PostgreSQL 为蓝本的谓词、函数和聚合基础表（`symbol_table_raw` 等）。谓词、函数符号和聚合都是语法上的名字（`Predicate s`、`Symbol s`、`Aggregate s`）；`DISTINCT` 聚合的名字带前缀 `"distinct "`。

### 7.2 元组实例

[TuplesImpl.v](../../src/data/proof_of_concept/TuplesImpl.v) 实现元组；[GenericInstance.v](../../src/data/proof_of_concept/GenericInstance.v) 构造实例 `TNull`，测试和翻译器都在这个实例上书写查询。[Hash.v](../../src/data/proof_of_concept/Hash.v) 提供消息摘要（MD5、SHA-1、SHA-2），[TemporalFacts.v](../../src/data/proof_of_concept/TemporalFacts.v) 是日历换算的证明，[FreshAttr.v](../../src/data/proof_of_concept/FreshAttr.v) 生成新鲜的属性名。

### 7.3 便捷构造子与派生形式

[SqlFullSyntax.v](../../src/data/proof_of_concept/SqlFullSyntax.v) 提供测试和翻译器输出时使用的构造子（`select_full`、`s_list`、`as_`、`fn`、`int`、`col`、`table`、`from_as`、`order_limit`、`with_rec`、`values_` 等），以及非原生构造的派生形式：`distinct_on`（PostgreSQL 的 `DISTINCT ON`，借助 `ROW_NUMBER`）、`from_natural_join`、`connect_by`（Oracle 的层次查询，化为递归 CTE）、`rownum_le`（`ROWNUM <= n`）、`pivot`、`unpivot`。[SqlSyntax.v](../../src/data/proof_of_concept/SqlSyntax.v) 是 `Sql.v` 对应的版本，[Naming.v](../../src/data/proof_of_concept/Naming.v) 是 PostgreSQL 推导输出列名的规则，[Movie.v](../../src/data/proof_of_concept/Movie.v) 是原始开发中的示例数据库。

## 8. 方言

从使用者角度对方言的说明见 [DIALECTS.md](../DIALECTS.md)（各项差异及其来源）和 [DIALECT_TABLES.md](../DIALECT_TABLES.md)（每个构造和函数名在各方言中的情况，由 [gen_dialect_tables.py](../../tools/docs/gen_dialect_tables.py) 从模型计算得出）。本节讲代码。

### 8.1 vsem 与 dialect_of

[Dialects.v](../../src/data/dialects/Dialects.v) 定义记录 `vsem`，即一个方言的值语义：名字；按名字索引的谓词、函数和聚合表（`vs_pred`、`vs_symb`、`vs_agg`）；会成为 `dialect` 字段的各项（`vs_truth`、`vs_eq3`、`vs_order`、`vs_canon`、`vs_nulls_smallest`、`vs_supports`、`vs_scalar_first`、`vs_pred_error`、`vs_const`、`vs_truth_error`、`vs_cmp_coerce`、`vs_unify`、`vs_window_arg`、`vs_window_result`、`vs_tmp_store`、`vs_merge_subquery_items`、`vs_table_fun`、`vs_of_rat`）；以及 `vs_client`，即客户端如何打印一个值（`Cell_Value`、`Cell_Number`、`Cell_Text`）。

- `vs_interp_symbol d` 按名字查找函数：未知函数，或参数个数不符合该函数的调用（[Arity.v](../../src/data/dialects/Arity.v)），结果是错误值；谓词也可以当作布尔函数使用。
- `vs_interp_aggregate d` 去掉前缀 `"distinct "` 并按 `vs_canon` 对值去重。
- `TD d` 是方言的 `Tuple.Rcd` 实例。它对所有 `d` 都相同：解释放在记录里，而不在实例里。
- `dialect_of d : dialect (TD d)` 由 `d` 构造 `SqlFull.v` 的记录。
- `to_dialect d q` 把在 `TNull` 上书写的查询搬到 `TD d` 上；除类型外它是恒等变换。

### 8.2 工具集

方言的表由共享的工具集拼装而成，每个条目形如 `("name", fun (l : list value) => ...)`：

| 文件 | 内容 |
|---|---|
| [ValueKit.v](../../src/data/dialects/ValueKit.v) | 类型转换、数值、比较辅助函数，数学与位运算表（`c_math_table`、`bit_table`） |
| [StringFuns.v](../../src/data/dialects/StringFuns.v) | 字符串工具集 `skit`（`LIKE`、填充、大小写、位置） |
| [Collation.v](../../src/data/dialects/Collation.v)、[CollationData.v](../../src/data/dialects/CollationData.v) | 排序规则（`Coll_Binary`、`Coll_General_CI`、`Coll_UCA900_AI_CI`、`Coll_UCA520_CI`、`Coll_UCA400_CI`、SQLite 的 `NOCASE` 等）及其 U+02FF 以内的权重，由 [gen_collations.py](../../tools/collation/gen_collations.py) 生成 |
| [Regex.v](../../src/data/dialects/Regex.v)、[RegexFuns.v](../../src/data/dialects/RegexFuns.v) | 正则表达式引擎，其 `flavor` 标志选择各库的规则（PostgreSQL 的 ARE、MySQL 的 ICU、MariaDB 的 PCRE、TiDB 的 RE2、Oracle），以及 `REGEXP_*` 函数 |
| [Aggregates.v](../../src/data/dialects/Aggregates.v) | 聚合、有序集聚合与假设集聚合、双变量统计 |
| [TemporalFuns.v](../../src/data/dialects/TemporalFuns.v) | 日期时间函数与格式 |
| [JsonFuns.v](../../src/data/dialects/JsonFuns.v) | JSON 函数与路径 |
| [SystemFuns.v](../../src/data/dialects/SystemFuns.v) | 系统函数（`version()`、`current_user` 等） |
| [PgNumFormat.v](../../src/data/dialects/PgNumFormat.v) | PostgreSQL 的 `to_char (number, format)`，对 `formatting.c` 的建模 |

这些表中的每个名字都在 [docs/functions](../functions/) 中有描述并注明来源（引擎的源文件或手册页面）；[INDEX.md](../functions/INDEX.md) 列出全部 468 个名字、定义它们的文件以及描述它们的文档。

### 8.3 方言记录

| 方言 | 文件 | 定义 |
|---|---|---|
| PostgreSQL | [PostgreSQL.v](../../src/data/dialects/PostgreSQL.v) | `PostgreSQL`；`PostgreSQL_regress`（回归测试数据库使用的 DateStyle `Postgres, MDY`） |
| MySQL 8 | [MySQL.v](../../src/data/dialects/MySQL.v) | `MySQL := mysql_vs my_default_session "MySQL" my_supports` |
| MariaDB | [MariaDB.v](../../src/data/dialects/MariaDB.v) | `mysql_vs maria_default_session "MariaDB" maria_supports` |
| TiDB | [TiDB.v](../../src/data/dialects/TiDB.v) | `mysql_vs tidb_default_session "TiDB" tidb_supports` |
| Percona Server | [Percona.v](../../src/data/dialects/Percona.v) | `mysql_vs my_default_session "Percona Server for MySQL" my_supports` |
| PolarDB for MySQL | [PolarDB.v](../../src/data/dialects/PolarDB.v) | 去掉 `INTERSECT` / `EXCEPT` 的 MySQL（`polar_supports`） |
| SQLite | [SQLite.v](../../src/data/dialects/SQLite.v) | `SQLite` |
| OceanBase | [OceanBase.v](../../src/data/dialects/OceanBase.v) | `OceanBaseMySQL`（基于 `mysql_vs`）、`OceanBaseOracle` |

**MySQL 家族。** `mysql_vs` 以会话 `my_session` 为参数：默认排序规则的填充方式与排序规则本身（`ms_pad`、`ms_coll`）、`div_precision_increment`、`sql_mode` 中的 `PIPES_AS_CONCAT` 与 `ONLY_FULL_GROUP_BY` 标志、`group_concat_max_len`，以及引擎（`ms_engine`：`Eng_MySQL`、`Eng_MariaDB`、`Eng_TiDB`，它决定正则表达式库和少数引擎特有的规则）。`my_with` 修改其中部分字段，测试框架正是借此跟随脚本中的 `SET sql_mode = ...`。`ONLY_FULL_GROUP_BY` 决定 `F_Bare_Column` 和 `F_Order_Not_Selected` 是否被接受。

**差异所在**（据 [DIALECTS.md](../DIALECTS.md)）：NULL 的默认排序位置、`NULLS FIRST/LAST`、字符串的排序规则（按字节、大小写不敏感且填充或不填充）、`FULL JOIN`、`LATERAL`、`INTERSECT ALL`、`GROUPS` 框架、`FILTER`、条件作为值、字符串与数字的比较、整数除法与除零、`||` 是拼接还是逻辑或、`CONCAT` 遇到 NULL、Oracle 模式中 `''` 即 NULL、`LIKE` 的大小写敏感性、起点为 0 的 `SUBSTR`、`GREATEST` 遇到 NULL、`avg` 与 `sum` 的类型、聚合名、裸列（bare column）、行数限制和分组集。每个构造的完整对照表见 [DIALECT_TABLES.md](../DIALECT_TABLES.md)。

### 8.4 涉及全部方言的文件

| 文件 | 内容 |
|---|---|
| [Versions.v](../../src/data/dialects/Versions.v) | 每个家族中各构造首次出现的版本（`introduced`）、`at_version d fam v`（限制到某个版本的方言）、具名版本（`MySQL57`、`MySQL80`、`MySQL84`、`PostgreSQL12`、`PostgreSQL17`、`SQLite3_24`、`SQLite3_45`、`MariaDB10_4`、`MariaDB10_6`、`TiDB4`） |
| [Refinement.v](../../src/data/dialects/Refinement.v) | 方言之间的精化（第 9.3 节） |
| [Renaming.v](../../src/data/dialects/Renaming.v) | 对每个方言实例化的 `eval_rename` |
| [Typing.v](../../src/data/dialects/Typing.v)、[TypeOf.v](../../src/data/dialects/TypeOf.v) | 静态类型（第 6.8 节） |
| [ResultText.v](../../src/data/dialects/ResultText.v) | `result_text d v`：`d` 的客户端（`psql`、`mysql`、`sqlite3`、SQL*Plus）打印出的文本 |
| [Positional.v](../../src/data/dialects/Positional.v) | 结果的按位置视图：选择项放在 `c0`、`c1` 等属性上，结果读作（可以重名的）列名加行 |

指南 [ADD_A_DIALECT.md](../guides/ADD_A_DIALECT.md) 列出了添加方言的步骤：在已有方言上做变体（`Percona.v` 只有一行），或用 `mk_vsem` 新建记录，并补上测试、每个表条目的出处、函数目录的收尾（closeout）以及一次一致性运行。

### 8.5 收尾（closeout）

收尾工作把引擎源码中注册的函数与模型的表逐一对照（[closeout.sh](../../tools/functions/closeout.sh)、[catalogue.py](../../tools/functions/catalogue.py)）：每个名字要么已建模，要么由语法构造建模，要么带理由排除，要么尚未建模。结果在 [docs/closeouts](../closeouts/)：

| 引擎（来源） | 注册的名字 | 已建模（函数表） | 尚未建模 |
|---|---|---|---|
| [PostgreSQL](../closeouts/PostgreSQL.md)（`pg_proc.dat`） | 2816 | 210 | 33 |
| [MySQL](../closeouts/MySQL.md) | 369 | 168 | 9 |
| [MariaDB](../closeouts/MariaDB.md) | 264 | 167 | 30 |
| [TiDB](../closeouts/TiDB.md) | 467 | 214 | 19 |
| [SQLite](../closeouts/SQLite.md) | 163 | 88 | 19 |
| [OceanBase MySQL 模式](../closeouts/OceanBaseMySQL.md) | 527 | 158 | 72 |
| [OceanBase Oracle 模式](../closeouts/OceanBaseOracle.md) | 275 | 48 | 62 |

其余名字都带理由排除（值域之外的类型、服务器状态、非确定性等）。收尾时新增的函数列在 [functions/closeout.md](../functions/closeout.md)。

## 9. 定理

[Assumptions.v](../../src/testing/Assumptions.v) 打印 60 个结果的假设，它们必须不依赖任何公理；[AssumptionsExt.v](../../src/testing/AssumptionsExt.v) 打印 6 个结果，它们只允许使用函数外延性。两者都由 CI 检查（第 3 节）。主要结果按主题列举如下。

### 9.1 与论文语义及关系代数的关系

| 定理 | 文件 | 内容 |
|---|---|---|
| `sql_query_to_alg_is_sound` | [SqlAlgebra.v](../../src/data/sql/SqlAlgebra.v) | `Sql.v` 的查询与其代数翻译得到相同的包 |
| `sql_full_agree` | [SqlRelate.v](../../src/data/sql/SqlRelate.v) | `Sql.v` 的表和集合运算经 `to_full` 翻译到 `SqlFull.v` 后得到相同的包 |
| `sql_full_agree2`、`sql_full_agree3`、`select_agree_grp` | [SqlRelateSelect.v](../../src/data/sql/SqlRelateSelect.v) | 对选择、积、重命名项、带聚合和 `HAVING` 的分组块以及公式中的子查询（`to_full3`）同样成立，前提是方言记录满足若干在实例上成立的假设（`Test_Relate.v` 实例化了 `sql_full_agree3`） |
| `sql_full_alg`、`sql_full_alg3` | [SqlRelateAlg.v](../../src/data/sql/SqlRelateAlg.v) | 在这一片段上 `SqlFull.v` 给出与关系代数相同的包 |

### 9.2 SqlFull.v 的元理论

| 定理 | 文件 | 内容 |
|---|---|---|
| `eval_select` | [SqlFull.v](../../src/data/sql/SqlFull.v) | 一个块等于先 `where_rows`，再 `grouping_part`，最后 `select_rest` |
| `eval_sorts` | [SqlSorts.v](../../src/data/sql/SqlSorts.v) | 查询的每一行都具有该查询属性集合中的属性 |
| `scope_e`、`scope_c`、`wf_set_op` | [SqlScoping.v](../../src/data/sql/SqlScoping.v) | 表达式和条件的作用域 |
| `scope_query`、`cols_atts` | [SqlScopeQuery.v](../../src/data/sql/SqlScopeQuery.v) | 查询只通过它引用的列依赖外层块（使用函数外延性） |
| `eval_rename`、`eval_result_rename` | [SqlRename.v](../../src/data/sql/SqlRename.v) | 用保持类型的双射对属性重命名，在重命名后的数据库上得到按相同顺序重命名的行；一侧失败当且仅当另一侧失败 |
| `eval_rename_names` | [Renaming.v](../../src/data/dialects/Renaming.v) | 对每个方言、对属性名的重命名成立的 `eval_rename` |
| `positional_agree`、`positional_rows` | [SqlPositional.v](../../src/data/sql/SqlPositional.v) | 一个小型按位置语言被编译到按名字的语义：编译后的行按位置读出即为按位置语义的行 |

`eval_rename` 需要一个假设：每个表的存储行在重命名前后按相同顺序读出。因为读取一个存储包的顺序依赖列名（[OPEN_ISSUES.md](../OPEN_ISSUES.md) 的 I11，决定保留并记录在案）。

### 9.3 方言之间的合同性与精化

| 定理 | 文件 | 内容 |
|---|---|---|
| `eval_congruence` | [SqlCongruence.v](../../src/data/sql/SqlCongruence.v) | 在记录 `O1` 下求值，与在只替换了函数、谓词、聚合和表函数解释的 `O1` 下求值，只要两者在查询用到的每一项上一致，结果就相同 |
| `dialect_refinement` | [Refinement.v](../../src/data/dialects/Refinement.v) | 核心字段相同（`same_core`）的两个方言，对它们在其用到的项上一致的每个查询给出相同的行 |
| `percona_refines_mysql` | [Refinement.v](../../src/data/dialects/Refinement.v) | 对所有不调用 `VERSION ()` 的查询，Percona 与 MySQL 给出相同的行（反例在 `Test_Refinement.v`） |
| `version_eval`、`version_accepted`、`at_version_sub` | [Versions.v](../../src/data/dialects/Versions.v) | 某个版本的求值与其方言相同，且只接受方言接受的查询 |

`eval_congruence`、`dialect_refinement`、`percona_refines_mysql` 和 `percona_known` 属于 `AssumptionsExt.v` 中的结果：它们借助函数外延性在约束变量下改写。

### 9.4 各构造的定律

[SqlFullFacts.v](../../src/data/sql/SqlFullFacts.v) 中有：`order_by_nothing`（没有键、偏移和上限的 `SQ_Order` 不改变结果）、`inner_join_spec` 与 `inner_join_where`（内连接是经过过滤的笛卡尔积，其 `ON` 条件可以移到 `WHERE`）、`union_all_comm`、`union_all_assoc`（作为包）、`dedup_idem`、各条框架定律（`frame_running`、`frame_whole_partition`、`frame_rows_bounded`、`frame_current_row`、`frame_to_end`、`frame_exclude_no_others`、`frame_range_whole`、`frame_groups_whole`、`frame_range_current_peers`、`frame_groups_current_peers`、`frame_range_zero_offsets`）、`rec_loop_fuel`、`msort_stable_sort`、`rollup_sets_length`、`cube_sets_length`。[SqlGroupFacts.v](../../src/data/sql/SqlGroupFacts.v) 中有：`group_on_spec`、`rollup_groupings`、`rollup_as_grouping_sets`（`ROLLUP` 等于其各前缀构成的分组集）。

### 9.5 测试工具的预言（蜕变关系）

逻辑缺陷检测工具的测试预言（oracle）是查询结果之间的关系。本库证明了其中由三值逻辑推出的那些：

| 定理 | 文件 | 内容 |
|---|---|---|
| `tlp_partition`、`tlp_sum` | [Oracles.v](../../src/data/sql/Oracles.v) | TLP：`p` 为真、`NOT p` 为真、`p` 为未知的三部分行构成全部行的划分（作为包）；对全部行的求和等于三部分之和 |
| `norec` | [Oracles.v](../../src/data/sql/Oracles.v) | NoREC：`p` 为真的行数等于 `CASE WHEN p THEN 1 ELSE 0 END` 之和 |
| `max_filter_le`、`min_filter_ge`、`sum_filter_le` | [Oracles.v](../../src/data/sql/Oracles.v) | ValScope 的值规则：在过滤后的子集上，`MAX` 不增大，`MIN` 不减小，非负值之和不增大 |
| `tlp_join`、`norec_join`、`pqs_join` | [SqlFullFacts.v](../../src/data/sql/SqlFullFacts.v) | 在 `SqlFull.v` 内连接的行上的同一结论，以及 PQS：使条件为真的枢轴行一定在结果中 |
| `containment_and`、`containment_or`、`containment_distinct` | [SqlFullFacts.v](../../src/data/sql/SqlFullFacts.v) | 更强的条件保留行的一个过滤，更弱的条件保留超集（Pinolo 的包含关系） |

SQLMRLab 的蜕变关系是在 SQLMRLab 中基于本语义证明的，不在本库。

### 9.6 日历

`civil_round_trip`、`days_round_trip`、`civil_valid`（[TemporalFacts.v](../../src/data/proof_of_concept/TemporalFacts.v)）：天数与外推格里高利历日期之间的换算对每个天数（包括负年份）互为逆运算，且得到的日期都合法。

## 10. 构建中的测试

[src/testing](../../src/testing/) 存放构建时用计算检查的示例。`_CoqProject` 列出 48 个 `Test_*.v` 文件和 37 个 sqllogictest 样本。举例：

| 文件 | 检查内容 |
|---|---|
| [Test_SqlFull.v](../../src/testing/Test_SqlFull.v)、[Test_Audit.v](../../src/testing/Test_Audit.v) | `SqlFull.v` 的各构造，以及 [SQL_COVERAGE.md](../SQL_COVERAGE.md) 的审计 |
| [Test_Dialect.v](../../src/testing/Test_Dialect.v)、[Test_Dialects.v](../../src/testing/Test_Dialects.v) | 引擎层字段，以及同一查询在各方言下的期望结果（例如 `div_zero`） |
| `Test_Decimal.v`、`Test_Float.v`、`Test_Integer.v`、`Test_String.v`、`Test_Collation.v`、`Test_Date.v`、`Test_DateTime.v`、`Test_Json.v`、`Test_JsonFuns.v`、`Test_Regex.v`、`Test_Math.v`、`Test_NumFormat.v` 等 | 值层面的模型，逐个行为检查 |
| `Test_Grouping.v`、`Test_Recursive.v`、`Test_Range.v`、`Test_Window2.v`、`Test_Joins.v`、`Test_SetOps.v`、`Test_Subqueries.v`、`Test_Fetch.v`、`Test_TableFuns.v`、`Test_Rows.v`、`Test_OracleForms.v` | 各构造 |
| `Test_Relate.v`、`Test_Rename.v`、`Test_Refinement.v`、`Test_Versions.v`、`Test_Typing.v`、`Test_TypeOf.v` | 定理的实例与反例 |
| [slt/](../../src/testing/slt/) | 每个方言（SQLite、PostgreSQL、MySQL、OceanBaseMySQL）取 sqllogictest 中 `test/evidence` 与 `random/expr` 六个脚本的 150 个查询，附带引擎记录的结果 |

[SpecRunner.v](../../src/testing/SpecRunner.v) 和 [SltRunner.v](../../src/testing/SltRunner.v) 是一致性测试框架的运行器（第 11 节）。[legacy/](../../src/testing/legacy/) 保存不参与构建的原始开发文件。

## 11. 与真实数据库的一致性测试

方言并不只依据文档论证，还要与真实引擎记录的结果对照检查（[CONFORMANCE.md](../CONFORMANCE.md)）。

### 11.1 流程

```
 录制的测试套件 (.result / .out / .test)   如 mysql-test/r、tests/integrationtest/r、
          │                                    src/test/regress/expected、sqllogictest
          │ pg2result.py、oradoc2result.py、engine_bugs/to_result.py（其他格式 → .result）
          ▼
 sql2coq.py --dialect D [--lenient]        重放脚本：CREATE / INSERT 建表；
   (sqllogictest 用 slt2coq.py)            片段之外的语句被跳过，它修改的表被标记为
          │                                 不可靠；SET 语句更新会话
          ▼
 Spec_*.v : list spec_case                 mk_case id ordered tables query expected sql
          │                                 (mk_case_limit、mk_case_error、with_dialect)
          ▼
 compile_spec.sh：coqc → Eval vm_compute in (diagnose D cases)      SpecRunner.v
          │   check_case：build_db，在 dialect_of D 下 eval_query_list，vs_client 单元格，
          │   有序 / 无序 / ties_ok / LIMIT 的子包 / error_ok
          │   超过 FILE_TIMEOUT 的文件被拆开（split_cases.py）逐个编译
          ▼
 日志：失败用例 "id | sql | expected ... | got ..."  ──summary.py──▶ CONFORMANCE_SUMMARY.md
```

原则是：片段之外的语句（模型没有的函数、不支持的类型、未形式化的构造）**一律跳过，绝不近似**；被跳过的语句修改过的表标记为不可靠，读取它的查询也一并跳过。因此失败意味着模型与引擎确有分歧，通过意味着模型重现了该查询的结果。同样的用例换一个方言运行就会失败（例如 OceanBase 前 71 个用例中有 21 个在 PostgreSQL 方言下失败），说明该框架具有区分能力。

### 11.2 组成部分

| 文件 | 作用 |
|---|---|
| [sql2coq.py](../../tools/spec/sql2coq.py) | SQL 的词法分析、语法分析，翻译到 `SqlFullSyntax.v` 的构造子，以及脚本重放（`--dialect`、`--eval-dialect`、`--lenient`、`--outdir`）；用例标识为 `file:hash`（语句的 SHA-1，TODO 9.20） |
| [slt2coq.py](../../tools/spec/slt2coq.py) | sqllogictest 的对应工具（`skipif` / `onlyif` 指令，`I` / `R` / `T` 结果类型，只给出哈希的结果被跳过） |
| [SpecRunner.v](../../src/testing/SpecRunner.v) | `spec_case`、`build_db`、`run_rows`、`check_case`、`failures`、`diagnose` |
| [SltRunner.v](../../src/testing/SltRunner.v) | `slt_case`、`slt_ok`、`slt_diagnose` |
| [compile_spec.sh](../../tools/spec/compile_spec.sh)、[split_cases.py](../../tools/spec/split_cases.py) | 编译一个用例文件；超过 `FILE_TIMEOUT` 时按用例拆分（每个用例受 `CASE_TIMEOUT` 限制） |
| [run.sh](../../tools/spec/run.sh)、[suite_run.sh](../../tools/spec/suite_run.sh)、[pg_run.sh](../../tools/spec/pg_run.sh)、[run_slt.sh](../../tools/spec/run_slt.sh) | 各套件的运行脚本 |
| [pg2result.py](../../tools/spec/pg2result.py)、[oradoc2result.py](../../tools/spec/oradoc2result.py) | 把 PostgreSQL 的 `expected/*.out` 和 OceanBase 文档中 Oracle 模式的示例转成结果文件格式 |
| [summary.py](../../tools/spec/summary.py) | 从日志生成 [CONFORMANCE_SUMMARY.md](../CONFORMANCE_SUMMARY.md) 中的表 |
| [engine_bugs/](../../tools/spec/engine_bugs/) | 把已确认的引擎逻辑缺陷作为回归用例（[ENGINE_BUGS.md](../ENGINE_BUGS.md)） |
| [live_diff.py](../../tools/spec/live_diff.py) | 与运行中的引擎做差分测试（随机表和随机查询，由抽取的解释器检查） |
| [test_sql2coq.py](../../tools/spec/test_sql2coq.py) | 翻译器的回归测试（在 CI 中运行） |

### 11.3 用例如何判定

`check_case`（[SpecRunner.v](../../src/testing/SpecRunner.v)）构建用例的数据库，在用例的方言下对查询求值（若脚本修改过会话，`with_dialect` 会设置 `sc_dialect`），把每个值转成客户端显示的单元格（`vs_client`），然后比较：

- 无序结果按包比较（`match_unordered`）；
- 有序结果逐行比较，不一致时再看是否是 `allowed_ordered` 允许的某种顺序（`ties_ok`：排序并列的行顺序任意，`LIMIT` 可截断最后一组）；
- 没有 `ORDER BY` 的 `LIMIT` 视为大小正确的任意子包（`sub_bag`）；
- 引擎报错的用例，在模型中必须被 `accepted_by` 拒绝或求值失败（`error_ok`）。

单元格与其文本通过 `value_ok` 匹配：NULL 对 NULL，数字按数值比较，小数及其他值按文本比较。

### 11.4 运行测试套件

各引擎的测试套件不在仓库中（许可证不允许复制，或体积过大）；生成的 Coq 文件放在 `src/testing/` 下不受版本控制的目录中（`spec/`、`suite_NAME/`、`pgspec/`、`spec_slt/`）。运行前需先构建库（`make`）。

```
tools/spec/run.sh      /path/to/oceanbase OceanBaseMySQL                  # OceanBase mysql_test
tools/spec/suite_run.sh MySQL   mysql   /path/to/mysql-server/mysql-test/r/*.result
tools/spec/suite_run.sh MariaDB mariadb /path/to/server/mysql-test/main/*.result
tools/spec/suite_run.sh TiDB    tidb    /path/to/tidb/tests/integrationtest/r/*.result
tools/spec/pg_run.sh   /path/to/postgres [select union ...]               # PostgreSQL 回归测试
tools/spec/run_slt.sh  /path/to/sqllogictest mysql MySQL 300 FILES...      # sqllogictest
tools/spec/engine_bugs/run.sh                                             # 引擎缺陷
python3 tools/spec/summary.py LABEL:DIALECT:LOG[:seq] ...                 # 汇总表
```

环境变量：`JOBS`（并行文件数）、`FILE_TIMEOUT`、`CASE_TIMEOUT`、`MEM_KB`（`suite_run.sh` 中每个文件的内存上限）、`LINES_MAX`。

### 11.5 结果

据 [CONFORMANCE_SUMMARY.md](../CONFORMANCE_SUMMARY.md)（由 `summary.py` 生成，PR 76 的各次运行）：

| 套件 | 方言 | 已翻译 | 失败 | 未运行 | 通过 |
|---|---|---|---|---|---|
| OceanBase 测试套件（第 25 次运行） | `OceanBaseMySQL` | 773 | 0 | 0 | 773 |
| PostgreSQL 回归测试（第 18 次） | `PostgreSQL` | 524 | 1 | 1 | 522 |
| MariaDB mysql-test，44 个文件（第 11 次） | `MariaDB` | 447 | 2 | 36 | 409 |
| TiDB integrationtest（第 8 次） | `TiDB` | 2739 | 86 | 14 | 2639 |
| MySQL mysql-test（第 9 次） | `MySQL` | 1591 | 59 | 0 | 1532 |

“未运行”统计的是编译因时间或内存上限而中止的用例。剩余失败的解释见 [CONFORMANCE.md](../CONFORMANCE.md) 与 [TODO.md](../TODO.md) 的 9.9、9.25：PostgreSQL 的 `numeric:996`（131072 位的数）；MariaDB 的 `win_avg`、`win_sum`（MariaDB 在移动框架上增量计算聚合，舍入不同）；TiDB 和 MySQL 中主要是新跟随的会话变更所暴露的构造（`STR_TO_DATE` 的格式、TiDB 的 `TIMESTAMP` 字面量、会话状态）。

其他证据（据 [CONFORMANCE.md](../CONFORMANCE.md)）：

- **sqllogictest**：`test/evidence`（SQLite 128 个查询，其余方言各 88 个）、`random/expr` 的 24 个脚本（每个方言 9600 个查询），以及 `random/select`、`aggregates`、`groupby`、`index/*` 的 15 个脚本（每个方言 7200 个，OceanBase 未运行），覆盖 SQLite、PostgreSQL、MySQL 和 OceanBase MySQL 模式：每一格都是 0 失败。
- **OceanBase Oracle 模式**，其文档中的示例：翻译 172 个，通过 122 个；其余 50 个逐一给出了原因（无理数结果的 `NUMBER` 精度、`TO_CHAR` 格式模型、并非单一脚本的页面）。
- **运行中的引擎**（`live_diff.py`）：PostgreSQL 16.15、SQLite 3.45 和 MariaDB 10.11 各 1000 个查询，分别翻译 915、906、909 个，0 个差异。
- **引擎缺陷**（[ENGINE_BUGS.md](../ENGINE_BUGS.md)）：TiDB、MariaDB、MySQL 的 6 个已确认逻辑缺陷，其正确结果由修复或开发者给出；被重放的 4 个，模型都给出了正确结果（另外 2 个用到了未建模的列类型）。

这些运行发现并修复了手写示例未能发现的模型缺陷，清单见 [CONFORMANCE.md](../CONFORMANCE.md) 末尾（“What this found”）和 [ITERATIONS.md](../ITERATIONS.md)。

## 12. 工具

- **抽取**（[tools/extraction](../../tools/extraction/)）。[build.sh](../../tools/extraction/build.sh) 把语义、方言和 `SpecRunner.diagnose` 连同 `src/testing/spec` 中已编译的用例一起抽取为 OCaml，用 `ocamlopt` 编译并运行：失败用例必须与 `vm_compute` 给出的一致。[build_lib.sh](../../tools/extraction/build_lib.sh) 抽取一个库（`run_rows`、`result_text`、`diagnose`、按名字取方言、[vocab.txt](../../tools/extraction/vocab.txt) 中的构造子）；[term2ml.py](../../tools/extraction/term2ml.py) 把翻译器输出的项翻译成调用该库的 OCaml；[check_terms.py](../../tools/extraction/check_terms.py) 在已编译的一致性文件上检查这一翻译；[fix_weak.py](../../tools/extraction/fix_weak.py) 为抽取代码中的弱类型补上类型标注。
- **命令行运行器**（[sqlfs_run.py](../../tools/sqlfs_run.py)）：`tools/sqlfs_run.py --dialect MySQL --table t=data/t.csv "SELECT ..."` 在模型中对 CSV 表运行查询，并按方言客户端的格式打印结果行（加 `--extracted LIBDIR` 则通过抽取的库原生运行）。
- **打印器与往返测试**（[sqlprint.py](../../tools/spec/sqlprint.py)）：把语法分析树打印回 SQL，并在 [roundtrip_samples.sql](../../tools/spec/roundtrip_samples.sql) 上检查 parse(print(parse(s))) = parse(s)。
- **函数目录与出处**（[tools/functions](../../tools/functions/)）：`catalogue.py` 与 `closeout.sh`（第 8.5 节）；`check_provenance.py`（第 3 节；`--write` 重新生成 [INDEX.md](../functions/INDEX.md)）。
- **生成的文档**：[gen_dialect_tables.py](../../tools/docs/gen_dialect_tables.py) 通过询问 Coq 每个名字和构造属于哪些方言来生成 [DIALECT_TABLES.md](../DIALECT_TABLES.md)；[gen_collations.py](../../tools/collation/gen_collations.py) 从 MariaDB 和 MySQL 的排序规则表生成 `CollationData.v`。

## 13. 其他文档

| 文档 | 内容 |
|---|---|
| [README.md](../../README.md) | 概述、主要结果、仓库结构、检查 |
| [SQL_COVERAGE.md](../SQL_COVERAGE.md) | 对原始形式化的审计（A1 至 A8）以及 `SqlFull.v` 新增的内容 |
| [DIALECTS.md](../DIALECTS.md)、[DIALECT_TABLES.md](../DIALECT_TABLES.md) | 各方言及其差异与来源；计算得到的对照表 |
| [CONFORMANCE.md](../CONFORMANCE.md)、[CONFORMANCE_SUMMARY.md](../CONFORMANCE_SUMMARY.md) | 一致性测试方法、每次运行及其失败；汇总表 |
| [ENGINE_BUGS.md](../ENGINE_BUGS.md) | 作为回归用例的引擎逻辑缺陷 |
| [OPEN_ISSUES.md](../OPEN_ISSUES.md) | 设计问题及其决议（I1 至 I12、D1） |
| [CHECKLIST.md](../CHECKLIST.md) | 完整的 SQL 查询语义所需内容的清单 |
| [TODO.md](../TODO.md) | 分阶段（1 至 9）的计划及各项状态 |
| [ITERATIONS.md](../ITERATIONS.md) | 审计迭代日志（27 条） |
| [guides/](../guides/) | 如何添加方言；如何阅读一条语义规则 |
| [closeouts/](../closeouts/) | 各引擎函数目录与模型的对照 |
| [functions/](../functions/) | 每个函数、谓词、聚合的出处，按类别组织 |

有些较早的段落在后来的工作改变事实后没有同步更新，以代码为准。已知的有：`SqlFull.v` 的文件头（TODO 1.1 之前的“错误即 NULL”）；`DIALECTS.md` 末尾的 “What the value-level models do not do” 和 “Plan”（写于浮点数、整数范围、错误和日期建模之前）；`SQL_COVERAGE.md` 的 “Not covered”；`CHECKLIST.md` 第 F 节中未勾选、但 `OPEN_ISSUES.md` 标记为已解决的条目（I2、I4、I5）；`OPEN_ISSUES.md` 的 I7 说超出 `rec_fuel` 的递归返回前若干步的行，而 `rec_loop` 现在会加上一个失败行。

## 14. 信任基础

- **Coq 内核**（8.15）负责定理；`Assumptions.v` 中的 60 个结果不使用公理，`AssumptionsExt.v` 中的 6 个只使用函数外延性。
- **计算**（`vm_compute`）负责示例和一致性运行；抽取的解释器额外依赖抽取机制和 OCaml 编译器，并经检查与 `vm_compute` 给出相同的失败用例。
- **方言模型**是定义而非定理：表中每个条目都注明来源（`docs/functions`），一致性运行是其忠实性的证据而非证明。对于源码不公开的部分（Percona、PolarDB、OceanBase Oracle 模式的解析器），模型依据文档建立，[DIALECTS.md](../DIALECTS.md) 对此有说明。
- **翻译器**（`sql2coq.py`）未经验证。其设计限制了可能的危害：凡是它不理解的都跳过而不近似；`test_sql2coq.py` 和 `sqlprint.py` 的往返测试也覆盖它。
- **未建模的部分**（有意为之或尚未完成）：存储表的读取顺序依赖列名（I11）；SQLite、MariaDB、OceanBase 中裸列的取值；UTC 以外的时区；排序规则中 U+02FF 以上的字符；131072 位的数；修改数据的语句，只有测试框架的重放会执行它们。

## 15. 现状与后续变化

**本提交（`9773c5f`，即 pull request #80 和 #81 在 `79e0829` 的代码之上合并的文档）的状态**：最近合并的代码工作是 PR 76（TODO 第 9 阶段：测试框架跟随会话变更、翻译器支持 `WITH RECURSIVE`、MySQL 函数、静态错误、稳定的用例标识、U+02FF 以内的 UTF-8 字符串），以及对 [OPEN_ISSUES.md](../OPEN_ISSUES.md) I12（SQLMRLab 桥接层遇到的 MySQL 8.4.13 行为）和 [AGENTS.md](../../AGENTS.md) 的补充。此后 I12 还列出了 SQLMRLab 后来在其规范文本路径上发现的 MySQL 8.4.13 疑似缺陷（第 4 组）。本仓库没有正在进行中的工作。

**SQLMRLab 的使用**（以 SQLMRLab `3167ef9` 为准；见第 [1](#1-这个库是什么) 节）：它与 `SqlFull.v` 的一致性证明现已覆盖二进制排序规则下的字符串和值查询，并同时用于 MySQL 8.4 记录和 MariaDB 记录；它在运行中用一个借助 `ind_q` 证明与 `eval_squery` 相等的更快求值器来计算 `SqlFull.v` 的结果。本库并未为此改动。若修改 `eval_squery`、`MySQL84` 和 `MariaDB` 两条记录或 `ind_q`，SQLMRLab 中的这些证明也须随之跟进。

**接下来**，据 [TODO.md](../TODO.md) 第 9 阶段和 [OPEN_ISSUES.md](../OPEN_ISSUES.md)：

- 运行覆盖面：其他字符集（`SET NAMES latin1`，9.1b）、重放中的事务和表修改（9.3、9.4）、解析器的缺口（9.5）、翻译器尚未输出的构造（9.6）、超出内存上限的文件（9.8）；
- 模型可以修复的失败：数值上下文中的 `GREATEST`、`STR_TO_DATE`（9.9b）、静态错误（9.10）、TiDB 的双精度数（9.12）、9.1 暴露出的 TiDB 用例（9.25）；
- 模型与证明：关系定理中带类型的 NULL（9.14）、MariaDB 的增量聚合（9.15）、长数字（9.16）、I9 台账中的缺口（9.17）、先 DuckDB 后 CockroachDB（9.18、D1）；
- 维护：特殊 `numeric` 值的显式表示（9.19）、CI 中的一致性冒烟测试（9.22）、拆分 `sql2coq.py`（9.23）；
- I12：把 MySQL 方言与 SQLMRLab 发现的 MySQL 8.4.13 行为对照（集合运算结果列的类型、语法、其桥接层遇到的八个疑似引擎缺陷，以及后来在其规范文本路径上遇到的四个）。

当 SQLMRLab 把子模块指针移到本仓库的新工作之后，应依据上面列出的文档的新状态更新本手册、网页和幻灯片。
