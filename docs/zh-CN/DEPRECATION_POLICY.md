# API 稳定性与弃用政策

> 中文译本，对应英文 [`DEPRECATION_POLICY.md`](../DEPRECATION_POLICY.md)，以英文版为准。
> 同步标记：与英文页同提交维护。

本文件界定 FormalChem 多仓生态中的 API 稳定性等级、破坏性变更规则与弃用窗口，确保下游 Lean 形式化项目、AI Agent 与基准对照使用者能够安全依赖 FormalChem 公开声明。

## 1. 四仓稳定性等级矩阵

| 仓库 | 稳定性等级 | 机器强制锁 | 允许的破坏性变更节奏 |
|---|---|---|---|
| `FormalChem/chemlib` | 严审稳定核心（语义化版本） | `scripts/check_repo.py` + `scripts/kernel.py` + `scripts/audit.py` + `warningAsError = true` | 仅在次/主版本经弃用公告与 FQN 迁移映射表后变更 |
| `FormalChem/FormalChem` | 开放核心库 | `scripts/statement_fingerprints.json`（全量登记声明 `lean_expr_ast_v1` SHA-256 类型锁）+ `scripts/audit.py` Schema v2 | 须经显式陈述修订 PR，在同一变更序列内同步更新指纹、目录与双盲语义审计 |
| `FormalChem/FormalChem-Research` | 冻结伴随研究套件 | 论文、猜想与对比挑战陈述文件的整文件 SHA-256 `statement_hashes.json` | 发布后冻结；修订须附正式勘误说明并重新完成独立语义审查 |
| `FormalChem/FormalChem-PDE` | 里程碑冻结连续 PDE 核心 | `scripts/AxiomAudit.lean`（全 Π-type `Meta.isDefEq` + 外层 `BinderInfo` 契约 + 传递 `import all` 公理审计） | 已接受里程碑契约不可变；加强性结果以新增模块或新定理方式叠加 |

## 2. 声明变更分类

1. **证明体优化（非破坏性）**：
   - 仅修改证明体（`by ...`）或 `private` 辅助引理，保持全部已登记声明的内核 `Expr` 类型在 alpha 等价意义下不变。
   - `scripts/statement_fingerprints.json` 保持零变更（`~0 changed`），按常规代码审查流程合入。
2. **保守扩展（非破坏性）**：
   - 新增模块、`Quantity d` 外层包装或新公开定理，不修改任何既有已登记定理签名或领域语义前提结构体字段。
   - 同步更新 `formalization.yaml`、`docs/PROOFS.md`、`catalog/semantic_metadata.yaml`、`scripts/statement_fingerprints.json`（`+N added, ~0 changed, -0 removed`），并只在 `docs/SEMANTIC_AUDIT.md` 中追加新的 Schema v2 双盲审计记录。中文说明页 `docs/zh-CN/SEMANTIC_AUDIT.md` 不含 YAML 记录，其覆盖率摘要由 `python3 -B scripts/docs_build.py` 刷新。
3. **破坏性陈述变更（重命名、改签名或删除）**：
   - 凡改变已登记声明规范 `Expr` AST 指纹（系数、符号、前提、结论、宇宙层级或 binder-info 区分）或删除/重命名已登记 FQN 的改动。
   - 仅在同时满足以下四项条件时允许：
     1. 明确披露为“陈述变更”，严禁伪装为证明修复；
     2. 涉及批量迁移或重命名时，提供机器可读的 FQN/模块映射表；
     3. 在 CI 外显式运行 `--update-fingerprints` 更新 `scripts/statement_fingerprints.json`；
     4. 只在 `docs/SEMANTIC_AUDIT.md` 中追加新的 Schema v2 独立双盲审计记录（`v<n+1>`，含 `supersedes`、`caveats` 与 `provenance`）；`docs/zh-CN/SEMANTIC_AUDIT.md` 不含 YAML 块，其覆盖率摘要由 `python3 -B scripts/docs_build.py` 刷新。

## 3. 弃用窗口与审计不可变性

- **弃用保留窗口**：在 `FormalChem/chemlib` 与 `FormalChem/FormalChem` 中，若以更强或带量纲类型的声明替代既有公开声明，除非原陈述存在经确认的数学或物理错误（`needs_revision`），否则应保留原声明（必要时标注 `@[deprecated new_name (since := "YYYY-MM-DD")]`）至少 **一个 minor release** 后再移除。
- **审计账本不可变性**：`docs/SEMANTIC_AUDIT.md` 中已发布的 YAML 记录只增不改，永不原地编辑或删除；已被替代的历史记录可在 `docs/SEMANTIC_AUDIT.md` 的 `## Shard Manifest` 表中绑定 SHA-256 摘要并由 `scripts/audit.py` 失败即报错校验的前提下，按时间顺序逐字节迁入 `docs/audit_archive/` 归档分片。模块移除或跨仓迁移通过新版本记录或固定前向 `SA-MIGRATION-DEPS-v{n}` 块记录；压缩前账本永久归档于提交 `588c7f89163edf6151b4032ed2d89b0ca8a24887`。
- **双语文档校验**：本政策文件由 `scripts/check_repo.py`（`check_policy`）随 `docs/AI-POLICY.md` 与 `docs/zh-CN/AI-POLICY.md` 一并校验；中英文页在同一提交内维护（且不属于 `scripts/docs_build.py` 的自动生成表格页）。
