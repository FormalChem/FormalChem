# 域目录

> 英文版：[`README.md`](../../domains/README.md)（本页为域目录索引）。中英两页在同一次提交内维护，英文页为准；逐域页面为英文单语，双语范围见 [`../README.md`](../README.md)。

登记域——各科学域，加 `Composition` 接口域与 `Megatheorems`、`Meta` 两个基础设施命名空间——界定了化学在本仓中的位置。本页给出登记簿总量与覆盖矩阵；每个域各有单独页面，记录该域已验证的内容、结果所依赖的前提，以及下一步的深度所在。

本页与各域页面上的所有数字都由 [`scripts/docs_build.py`](../../../scripts/docs_build.py) 从 [`formalization.yaml`](../../../formalization.yaml) 生成，不会与登记簿脱节。逐域页面为英文单语；[`../ASSUMPTION_LEDGER.md`](../ASSUMPTION_LEDGER.md) 逐结构回答互补的问题：每条结果在哪些前提下成立，前提被违反时什么会失效。

## 状态摘要

<!-- generated:stats:begin -->
- **5,920** 条内核验证定理
- **274** 个已证条目，共 **274** 条登记
- **0** 个已审陈述条目 (**0** 条哈希锁定的已审声明)
- **22** 个登记命名空间（其中 20 个非基础设施域）
<!-- generated:stats:end -->

<!-- generated:bykind:begin -->
按条目类型（已验证定理）： `core_library` **5,920** (274 条已证).
<!-- generated:bykind:end -->

<!-- generated:bylayer:begin -->
按层： 第 1 层 —— 44 条已证条目 / 989 条定理；第 2 层 —— 82 条已证条目 / 2,061 条定理；第 3 层 —— 77 条已证条目 / 1,297 条定理；第 4 层 —— 71 条已证条目 / 1,573 条定理.
<!-- generated:bylayer:end -->

两点数字之外的事实。第一，第一版地基目录已关闭：范围内模块均已并入 `ChemPaperLib/`，未并入的少数模块标为超出范围，目录中不再有待做目标。第二，`Megatheorems` 未登记任何公理，因此全部已证条目都处于 `standard_only` 公理配置（`propext`、`Classical.choice`、`Quot.sound`）。

## 域矩阵

<!-- generated:matrix:begin -->
| 学科域 | 层 | 已证条目 | 已审条目 | 已验证定理 | 已审声明 |
|---|:---:|---:|---:|---:|---:|
| `Foundations` | 1 | 17 | 0 | 252 | 0 |
| `Dynamics` | 1 | 13 | 0 | 349 | 0 |
| `Composition` | 1 | 14 | 0 | 388 | 0 |
| `Megatheorems` | 1 | 0 | 0 | 0 | 0 |
| `Meta` | 1 | 0 | 0 | 0 | 0 |
| `Structure` | 2 | 18 | 0 | 356 | 0 |
| `QuantumChemistry` | 2 | 16 | 0 | 484 | 0 |
| `Thermodynamics` | 2 | 10 | 0 | 209 | 0 |
| `StatisticalMechanics` | 2 | 10 | 0 | 274 | 0 |
| `Kinetics` | 2 | 14 | 0 | 369 | 0 |
| `SpectroscopyAndPhotochemistry` | 2 | 14 | 0 | 369 | 0 |
| `OrganicAndInorganic` | 3 | 18 | 0 | 279 | 0 |
| `Biochemistry` | 3 | 14 | 0 | 237 | 0 |
| `AnalyticalChemistry` | 3 | 15 | 0 | 282 | 0 |
| `NuclearAndRadiochemistry` | 3 | 14 | 0 | 243 | 0 |
| `ComputationalChemistry` | 3 | 16 | 0 | 256 | 0 |
| `SurfaceAndCatalysis` | 4 | 9 | 0 | 149 | 0 |
| `Electrochemistry` | 4 | 11 | 0 | 261 | 0 |
| `MaterialsAndSolidState` | 4 | 13 | 0 | 264 | 0 |
| `PolymerAndSoftMatter` | 4 | 12 | 0 | 321 | 0 |
| `ChemicalEngineering` | 4 | 13 | 0 | 287 | 0 |
| `EnvironmentalAndGeochemistry` | 4 | 13 | 0 | 291 | 0 |
| **合计** | | **274** | **0** | **5,920** | **0** |
<!-- generated:matrix:end -->

## 逐域页面（英文）

### 第 1 层 —— 数学与系统基础

- [`Foundations`](../../domains/Foundations.md)
- [`Dynamics`](../../domains/Dynamics.md)
- [`Composition`](../../domains/Composition.md)
- [`Megatheorems`](../../domains/Megatheorems.md)
- [`Meta`](../../domains/Meta.md)

### 第 2 层 —— 核心物理与理论化学

- [`Structure`](../../domains/Structure.md)
- [`QuantumChemistry`](../../domains/QuantumChemistry.md)
- [`Thermodynamics`](../../domains/Thermodynamics.md)
- [`StatisticalMechanics`](../../domains/StatisticalMechanics.md)
- [`Kinetics`](../../domains/Kinetics.md)
- [`SpectroscopyAndPhotochemistry`](../../domains/SpectroscopyAndPhotochemistry.md)

### 第 3 层 —— 化学分支与计算

- [`OrganicAndInorganic`](../../domains/OrganicAndInorganic.md)
- [`Biochemistry`](../../domains/Biochemistry.md)
- [`AnalyticalChemistry`](../../domains/AnalyticalChemistry.md)
- [`NuclearAndRadiochemistry`](../../domains/NuclearAndRadiochemistry.md)
- [`ComputationalChemistry`](../../domains/ComputationalChemistry.md)

### 第 4 层 —— 材料、界面与应用化学

- [`SurfaceAndCatalysis`](../../domains/SurfaceAndCatalysis.md)
- [`Electrochemistry`](../../domains/Electrochemistry.md)
- [`MaterialsAndSolidState`](../../domains/MaterialsAndSolidState.md)
- [`PolymerAndSoftMatter`](../../domains/PolymerAndSoftMatter.md)
- [`ChemicalEngineering`](../../domains/ChemicalEngineering.md)
- [`EnvironmentalAndGeochemistry`](../../domains/EnvironmentalAndGeochemistry.md)
