# 语义审计登记簿

> 英文版：[`docs/SEMANTIC_AUDIT.md`](../SEMANTIC_AUDIT.md)。英文页为准。

<!-- generated:coverage:begin -->
**自动生成的覆盖统计** —— [`formalization.yaml`](../../formalization.yaml) 中的活跃 `proved` 条目与本登记簿最新 `catalog_entry` 记录的对照：

- 已审活跃 `proved` 条目：**268 / 268**（100.0%）
- 登记簿共 **379** 个条目，其中 **268** 个活跃，**111** 个已移至上游。
- 活跃条目审计结论：`verified_faithful`：**45**，`verified_with_caveats`：**223**，`needs_revision`：**0**
- 已审声明：**5,865 / 5,865**（100.0%）
- 压缩基线：`SA-BASELINE-COMPACT-v1`，锚定 `588c7f89163edf6151b4032ed2d89b0ca8a24887`（承接 362 条记录）
<!-- generated:coverage:end -->

## 概览

本页是 FormalChem 面向 [`formalization.yaml`](../../formalization.yaml) 中 `proved` 条目的中文语义审计说明。逐条审计记录以英文页 [`../SEMANTIC_AUDIT.md`](../SEMANTIC_AUDIT.md) 为准；本页不重复存放 YAML 记录。

## 方法

- 每条 `proved` 条目由两个不同模型家族的审稿人独立盲审，联合结论取较严者（`needs_revision` > `verified_with_caveats` > `verified_faithful`）。
- `scripts/audit.py` 在每次 `scripts/check_repo.py` 运行时校验登记簿：基线块 `SA-BASELINE-COMPACT-v1` 与归档账本逐字段做密码学校对；`docs/audit_archive/` 中的历史归档分片须与英文页末尾 `## Shard Manifest` 的 SHA-256 摘要逐字节一致；基线之后新增或更新的记录必须带完整的 `caveats` 与 `provenance`（`independent_of_author: true`、`review_commit == audited_commit`），并满足两个互异的非作者审稿家族。
- 监听文件集合覆盖条目自身及传递依赖的本地 `FormalChem/**/*.lean`、上游 `Chemlib/**/*.lean`，以及 `lean-toolchain` 与 `lake-manifest.json`。
- 依赖升级通过前向迁移记录 `SA-MIGRATION-DEPS-v{n}` 声明并校验；受影响的本地 `FormalChem/` 文件必须伴随新的基线后审计记录。

## 历史归档

| 项目 | 值 |
|---|---|
| 归档锚点（`COMPACT_BASELINE`） | `588c7f89163edf6151b4032ed2d89b0ca8a24887` |
| 归档账本 SHA-256 | `02a50d915642b7eb018ae9579630d456f71a4b5e74a5908bd779681943a08d98` |
| 归档内容 | 完整的 `v0.5.0`–`v0.19.0` 审计账本，包含 174 条非目录的拆分前/迁移历史记录、`SA-INFRA-Premises` 基础设施记录、全部 629 条已被替代的版本与 15 个历史迁移块 |

| 压缩后归档分片 | `docs/audit_archive/SEMANTIC_AUDIT_001.md`–`SEMANTIC_AUDIT_005.md`（1,642 条承接、被替代、已晋升及 `v1`–`v14` 依赖迁移记录，由英文页 `## Shard Manifest` 按 SHA-256 校验） |

完整归档账本永久保存在上述提交的 `docs/SEMANTIC_AUDIT.md` 中，可通过 `git show 588c7f89163edf6151b4032ed2d89b0ca8a24887:docs/SEMANTIC_AUDIT.md` 查看。当前活跃的 268 条双盲审计记录（含 266 条 `v0.12.0` 记录与 2 条新增 `v1` 记录），其中 196 条已作为 `SA-MIGRATION-DEPS-v16`（`chemlib@v0.38.0`）之后的迁移后复审记录锚定于 `111edbb1d716f6f9523d688f16beaa92c6454605`（`2027-01-02`）并保留原裁决与适用边界；随后依赖版本在 `SA-MIGRATION-DEPS-v17`（`00d76cce`）下推进至 `chemlib@v0.39.0`，本地与被监视上游 `.lean` 文件变更数均为 **0**，所有记录保持有效且 `stale` 为 **0**；`SA-MIGRATION-DEPS-v15`、`SA-MIGRATION-DEPS-v16`、`SA-MIGRATION-DEPS-v17`、基线块及分片清单见英文页 [`../SEMANTIC_AUDIT.md`](../SEMANTIC_AUDIT.md)。
