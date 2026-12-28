# 域目录

> 英文版：[`README.md`](../../domains/README.md)（本页为域目录索引）。中英两页在同一次提交内维护，英文页为准；逐域页面为英文单语，双语范围见 [`../README.md`](../README.md)。

登记域——各科学域，加 `Composition` 接口域与 `Megatheorems`、`Meta` 两个基础设施命名空间——界定了化学在本仓中的位置。本页给出登记簿总量与覆盖矩阵；每个域各有单独页面，记录该域已验证的内容、结果所依赖的前提，以及下一步的深度所在。

本页与各域页面上的所有数字都由 [`scripts/docs_build.py`](../../../scripts/docs_build.py) 从 [`formalization.yaml`](../../../formalization.yaml) 生成，不会与登记簿脱节。逐域页面为英文单语；[`../ASSUMPTION_LEDGER.md`](../ASSUMPTION_LEDGER.md) 逐结构回答互补的问题：每条结果在哪些前提下成立，前提被违反时什么会失效。

## 状态摘要

<!-- generated:stats:begin -->
- **5,835** 条内核验证定理
- **266** 个已证条目，共 **267** 条登记
- **0** 个已审陈述条目 (**0** 条哈希锁定的已审声明)
- **22** 个登记命名空间（其中 20 个非基础设施域）
<!-- generated:stats:end -->

<!-- generated:bykind:begin -->
按条目类型（已验证定理）： `core_library` **5,835** (266 条已证 + 1 条已审陈述).
<!-- generated:bykind:end -->

<!-- generated:bylayer:begin -->
按层： 第 1 层 —— 44 条已证条目 / 1,001 条定理；第 2 层 —— 75 条已证条目 / 1,960 条定理；第 3 层 —— 75 条已证条目 / 1,265 条定理；第 4 层 —— 72 条已证 + 1 条已审条目 / 1,609 条定理.
<!-- generated:bylayer:end -->

两点数字之外的事实。第一，第一版地基目录已关闭：范围内模块均已并入 `ChemPaperLib/`，未并入的少数模块标为超出范围，目录中不再有待做目标。第二，`Megatheorems` 未登记任何公理，因此全部已证条目都处于 `standard_only` 公理配置（`propext`、`Classical.choice`、`Quot.sound`）。

## 域矩阵

<!-- generated:matrix:begin -->
| 学科域 | 层 | 已证条目 | 已审条目 | 已验证定理 | 已审声明 |
|---|:---:|---:|---:|---:|---:|
| `Foundations` | 1 | 19 | 0 | 288 | 0 |
| `Dynamics` | 1 | 11 | 0 | 313 | 0 |
| `Composition` | 1 | 14 | 0 | 400 | 0 |
| `Megatheorems` | 1 | 0 | 0 | 0 | 0 |
| `Meta` | 1 | 0 | 0 | 0 | 0 |
| `Structure` | 2 | 15 | 0 | 308 | 0 |
| `QuantumChemistry` | 2 | 15 | 0 | 484 | 0 |
| `Thermodynamics` | 2 | 9 | 0 | 213 | 0 |
| `StatisticalMechanics` | 2 | 11 | 0 | 284 | 0 |
| `Kinetics` | 2 | 11 | 0 | 300 | 0 |
| `SpectroscopyAndPhotochemistry` | 2 | 14 | 0 | 371 | 0 |
| `OrganicAndInorganic` | 3 | 19 | 0 | 286 | 0 |
| `Biochemistry` | 3 | 8 | 0 | 149 | 0 |
| `AnalyticalChemistry` | 3 | 16 | 0 | 287 | 0 |
| `NuclearAndRadiochemistry` | 3 | 15 | 0 | 266 | 0 |
| `ComputationalChemistry` | 3 | 17 | 0 | 277 | 0 |
| `SurfaceAndCatalysis` | 4 | 7 | 0 | 125 | 0 |
| `Electrochemistry` | 4 | 11 | 0 | 266 | 0 |
| `MaterialsAndSolidState` | 4 | 13 | 0 | 269 | 0 |
| `PolymerAndSoftMatter` | 4 | 13 | 0 | 342 | 0 |
| `ChemicalEngineering` | 4 | 14 | 1 | 310 | 0 |
| `EnvironmentalAndGeochemistry` | 4 | 14 | 0 | 297 | 0 |
| **合计** | | **266** | **1** | **5,835** | **0** |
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
