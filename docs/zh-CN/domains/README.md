# 域目录

> 英文版：[`README.md`](../../domains/README.md)（本页为域目录索引）。中英两页在同一次提交内维护，英文页为准；逐域页面为英文单语，双语范围见 [`../README.md`](../README.md)。

登记域——各科学域，加 `Composition` 接口域与 `Megatheorems`、`Meta` 两个基础设施命名空间——界定了化学在本仓中的位置。本页给出登记簿总量与覆盖矩阵；每个域各有单独页面，记录该域已验证的内容、结果所依赖的前提，以及下一步的深度所在。

本页与各域页面上的所有数字都由 [`scripts/docs_build.py`](../../../scripts/docs_build.py) 从 [`formalization.yaml`](../../../formalization.yaml) 生成，不会与登记簿脱节。逐域页面为英文单语；[`../ASSUMPTION_LEDGER.md`](../ASSUMPTION_LEDGER.md) 逐结构回答互补的问题：每条结果在哪些前提下成立，前提被违反时什么会失效。

## 状态摘要

<!-- generated:stats:begin -->
- **8,779** 条内核验证定理
- **400** 个已证条目，共 **408** 条登记
- **8** 个已审陈述条目 (**18** 条哈希锁定的已审声明)
- **22** 个登记命名空间（其中 20 个非基础设施域）
<!-- generated:stats:end -->

<!-- generated:bykind:begin -->
按条目类型（已验证定理）： `core_library` **7,661** (377 条已证)；`paper` **151** (8 条已证)；`conjecture` **966** (14 条已证 + 1 条已审陈述)；`comparator` **1** (1 条已证 + 7 条已审陈述).
<!-- generated:bykind:end -->

<!-- generated:bylayer:begin -->
按层： 第 1 层 —— 42 条已证条目 / 914 条定理；第 2 层 —— 140 条已证 + 5 条已审条目 / 3,806 条定理 / 10 条已审声明；第 3 层 —— 111 条已证条目 / 1,810 条定理；第 4 层 —— 107 条已证 + 3 条已审条目 / 2,249 条定理 / 8 条已审声明.
<!-- generated:bylayer:end -->

两点数字之外的事实。第一，第一版地基目录已关闭：范围内模块均已并入 `ChemPaperLib/`，未并入的少数模块标为超出范围，目录中不再有待做目标。第二，`Megatheorems` 未登记任何公理，因此全部已证条目都处于 `standard_only` 公理配置（`propext`、`Classical.choice`、`Quot.sound`）。

## 域矩阵

<!-- generated:matrix:begin -->
| 学科域 | 层 | 已证条目 | 已审条目 | 已验证定理 | 已审声明 |
|---|:---:|---:|---:|---:|---:|
| `Foundations` | 1 | 16 | 0 | 245 | 0 |
| `Dynamics` | 1 | 15 | 0 | 340 | 0 |
| `Composition` | 1 | 11 | 0 | 329 | 0 |
| `Megatheorems` | 1 | 0 | 0 | 0 | 0 |
| `Meta` | 1 | 0 | 0 | 0 | 0 |
| `Structure` | 2 | 25 | 1 | 693 | 2 |
| `QuantumChemistry` | 2 | 25 | 1 | 845 | 2 |
| `Thermodynamics` | 2 | 22 | 1 | 532 | 2 |
| `StatisticalMechanics` | 2 | 24 | 1 | 652 | 2 |
| `Kinetics` | 2 | 25 | 1 | 583 | 2 |
| `SpectroscopyAndPhotochemistry` | 2 | 19 | 0 | 501 | 0 |
| `OrganicAndInorganic` | 3 | 24 | 0 | 435 | 0 |
| `Biochemistry` | 3 | 24 | 0 | 387 | 0 |
| `AnalyticalChemistry` | 3 | 22 | 0 | 363 | 0 |
| `NuclearAndRadiochemistry` | 3 | 17 | 0 | 267 | 0 |
| `ComputationalChemistry` | 3 | 24 | 0 | 358 | 0 |
| `SurfaceAndCatalysis` | 4 | 13 | 0 | 262 | 0 |
| `Electrochemistry` | 4 | 19 | 1 | 417 | 2 |
| `MaterialsAndSolidState` | 4 | 19 | 0 | 361 | 0 |
| `PolymerAndSoftMatter` | 4 | 18 | 2 | 436 | 6 |
| `ChemicalEngineering` | 4 | 17 | 0 | 351 | 0 |
| `EnvironmentalAndGeochemistry` | 4 | 21 | 0 | 422 | 0 |
| **合计** | | **400** | **8** | **8,779** | **18** |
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
