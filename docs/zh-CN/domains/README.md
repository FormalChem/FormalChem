# 域目录

> 英文版：[`README.md`](../../domains/README.md)（本页为域目录索引）。中英两页在同一次提交内维护，英文页为准；逐域页面为英文单语，双语范围见 [`../README.md`](../README.md)。

登记域——各科学域，加 `Composition` 接口域与 `Megatheorems`、`Meta` 两个基础设施命名空间——界定了化学在本仓中的位置。本页给出登记簿总量与覆盖矩阵；每个域各有单独页面，记录该域已验证的内容、结果所依赖的前提，以及下一步的深度所在。

本页与各域页面上的所有数字都由 [`scripts/docs_build.py`](../../../scripts/docs_build.py) 从 [`formalization.yaml`](../../../formalization.yaml) 生成，不会与登记簿脱节。逐域页面为英文单语；[`../ASSUMPTION_LEDGER.md`](../ASSUMPTION_LEDGER.md) 逐结构回答互补的问题：每条结果在哪些前提下成立，前提被违反时什么会失效。

## 状态摘要

<!-- generated:stats:begin -->
- **11,026** 条内核验证定理
- **525** 个已证条目，共 **533** 条登记
- **8** 个已审陈述条目 (**18** 条哈希锁定的已审声明)
- **22** 个登记命名空间（其中 20 个非基础设施域）
<!-- generated:stats:end -->

<!-- generated:bykind:begin -->
按条目类型（已验证定理）： `core_library` **9,944** (503 条已证)；`paper` **115** (7 条已证)；`conjecture` **966** (14 条已证 + 1 条已审陈述)；`comparator` **1** (1 条已证 + 7 条已审陈述).
<!-- generated:bykind:end -->

<!-- generated:bylayer:begin -->
按层： 第 1 层 —— 66 条已证条目 / 1,263 条定理；第 2 层 —— 189 条已证 + 5 条已审条目 / 4,618 条定理 / 10 条已审声明；第 3 层 —— 126 条已证条目 / 2,067 条定理；第 4 层 —— 144 条已证 + 3 条已审条目 / 3,078 条定理 / 8 条已审声明.
<!-- generated:bylayer:end -->

两点数字之外的事实。第一，第一版地基目录已关闭：范围内模块均已并入 `ChemPaperLib/`，未并入的少数模块标为超出范围，目录中不再有待做目标。第二，`Megatheorems` 未登记任何公理，因此全部已证条目都处于 `standard_only` 公理配置（`propext`、`Classical.choice`、`Quot.sound`）。

## 域矩阵

<!-- generated:matrix:begin -->
| 学科域 | 层 | 已证条目 | 已审条目 | 已验证定理 | 已审声明 |
|---|:---:|---:|---:|---:|---:|
| `Foundations` | 1 | 25 | 0 | 376 | 0 |
| `Dynamics` | 1 | 22 | 0 | 440 | 0 |
| `Composition` | 1 | 18 | 0 | 445 | 0 |
| `Megatheorems` | 1 | 0 | 0 | 0 | 0 |
| `Meta` | 1 | 1 | 0 | 2 | 0 |
| `Structure` | 2 | 30 | 1 | 798 | 2 |
| `QuantumChemistry` | 2 | 33 | 1 | 981 | 2 |
| `Thermodynamics` | 2 | 34 | 1 | 720 | 2 |
| `StatisticalMechanics` | 2 | 30 | 1 | 746 | 2 |
| `Kinetics` | 2 | 36 | 1 | 748 | 2 |
| `SpectroscopyAndPhotochemistry` | 2 | 26 | 0 | 625 | 0 |
| `OrganicAndInorganic` | 3 | 27 | 0 | 482 | 0 |
| `Biochemistry` | 3 | 26 | 0 | 417 | 0 |
| `AnalyticalChemistry` | 3 | 25 | 0 | 422 | 0 |
| `NuclearAndRadiochemistry` | 3 | 21 | 0 | 340 | 0 |
| `ComputationalChemistry` | 3 | 27 | 0 | 406 | 0 |
| `SurfaceAndCatalysis` | 4 | 24 | 0 | 428 | 0 |
| `Electrochemistry` | 4 | 27 | 1 | 772 | 2 |
| `MaterialsAndSolidState` | 4 | 23 | 0 | 423 | 0 |
| `PolymerAndSoftMatter` | 4 | 23 | 2 | 530 | 6 |
| `ChemicalEngineering` | 4 | 24 | 0 | 471 | 0 |
| `EnvironmentalAndGeochemistry` | 4 | 23 | 0 | 454 | 0 |
| **合计** | | **525** | **8** | **11,026** | **18** |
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
