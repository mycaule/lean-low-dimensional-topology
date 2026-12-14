# Tau Ceti 的射影直线三点唯一性

`LowDimensionalTopology/External/TauCeti/Topology/Compactification/OnePoint/PGLTriples.lean` 选取 The Tau Ceti contributors 在 2026 年发表的两个模块，提交为 `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`。原作及选段均采用 Apache-2.0 许可，文件保留原版权、作者与许可头。完整许可已经存放在 `LowDimensionalTopology/External/TauCeti/LICENSE`。[上游许可](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/LICENSE) · [固定工具链](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/lean-toolchain)

- 从 `TauCeti/Topology/Compactification/OnePoint/ProjectiveLine.lean` 选取 `TauCeti.scalar_smul_onePoint_eq_self`、`TauCeti.mem_center_of_smul_zero_one_infty_eq_self`、`OnePoint.instMulActionPGL`、`OnePoint.pglMk_smul`、`OnePoint.equivProjectivization_symm_toGL_smul` 与 `OnePoint.instIsMultiplyPretransitiveGL`。[原文件](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Topology/Compactification/OnePoint/ProjectiveLine.lean#L139)
- 从 `TauCeti/Topology/Compactification/OnePoint/MultipleTransitivity.lean` 选取 `OnePoint.exists_smul_zero_one_infty_eq` 与 `OnePoint.existsUnique_pgl_smul_zero_one_infty_eq`。[原文件](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Topology/Compactification/OnePoint/MultipleTransitivity.lean#L88)

选段将八个声明合并成一个模块，保留声明名、证明正文、属性与变量条件。模块导入只引用所用的 Mathlib 4.36.0 接口，其中显式导入 `Mathlib.Tactic.FinCases`。第 3 章的任意三点判同、交点计数和可数分支推论由本项目编写。

2026-12-08：为与 PaperLib 的实际依赖合用，旧 `PGLTriples.lean` 入口改为重导出上述同提交的完整 `ProjectiveLine.lean` 与 `MultipleTransitivity.lean`。八个原声明仍由其原模块提供，避免重复声明；原作者、许可与固定来源不变。
