# 已形式化论文与前沿猜想

<sub>English: [`docs/PAPERS.md`](../PAPERS.md) · 英文页为规范版，两页在同一提交中同步维护。</sub>

伴随论文、原生推导指南、前沿公开猜想套件与经典硬定理挑战已从本核心库拆出，迁入独立的伴随成果仓库：

> **`FormalChem/FormalChem-Research`** —— 伴随论文（已发布 PDF，含 Zenodo DOI 与仓内 LaTeX 源）、`DERIVATION.md` 推导指南、前沿公开猜想套件与 comparator 挑战。

本仓库 `FormalChem/FormalChem` 是开放的**核心**化学形式化库：全部登记条目均为 `kind: core_library`、`status: proved`，在 `standard_only` 档位经内核审计，并在 [`PROOFS.md`](../PROOFS.md) 中逐定理列出。

## 现在各部分的位置

- **核心库证明**（本仓）：逐定理索引见 [`PROOFS.md`](../PROOFS.md)；各学科域范围与假设见 [`docs/domains/README.md`](../domains/README.md)。
- **论文、猜想、comparator 挑战**：伴随仓库 `FormalChem-Research`（独立伴随仓库，其公开 URL 在该仓发布 —— 预计为 `https://github.com/FormalChem/FormalChem-Research`）。
- **拆分的冻结审计记录**：[`SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md) 中的 `SA-MIGRATION-RESEARCH-v1` 记录列出全部被迁出条目与记录，并锁定拆分前状态。被迁出工作的完整逐条审计历史在该文件中逐字保留。

## 三层结构

1. **`FormalChem/chemlib`** —— 严审稳定的上游核心库。
2. **`FormalChem/FormalChem`**（本仓库）—— 开放的核心化学形式化库。
3. **`FormalChem/FormalChem-Research`** —— 伴随论文与前沿公开猜想成果的伴随仓库。
