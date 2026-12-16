# 来源与致谢

2026-11-26 的 Lean／Mathlib v4.36.0 迁移对下述已保留的第三方代码作兼容适配：更新 Mathlib 公开 API 名称、显式标注所需的 `noncomputable`，并调整受新版接口影响的证明步骤。各组件的来源记录列出原作者、来源提交、许可证和适配说明。

## Mathlib4

本项目以 [Mathlib4](https://github.com/leanprover-community/mathlib4) 为必需依赖。
[Lake 配置](lakefile.toml)指定 Mathlib v4.36.0，[依赖清单](lake-manifest.json)固定对应提交及传递依赖。Mathlib 按 Apache License 2.0 发布，
版权归相应贡献者所有；Lake 管理的外部依赖不被重新署名为本项目原创代码。
群、矩阵、四元数、分析、拓扑、度量和流形等基础广泛复用其公开 API，感谢相应上游贡献者。

## Takhtajan–Teo WP 形式化

拟共形解变分与调和 Beltrami 微分的部分声明和证明复用
[xiaodaonaoyangyang-prog/takhtajan_teo_wp](https://github.com/xiaodaonaoyangyang-prog/takhtajan_teo_wp/tree/8f343944cb72613d5e5b76e23e6717ee06079637)，
固定版本 `8f343944cb72613d5e5b76e23e6717ee06079637`，Apache-2.0。
感谢原仓库贡献者；所选原始文件、实际内容及本地适配见
[来源说明](LowDimensionalTopology/External/TakhtajanTeo/NOTICE.md)，
[完整许可证](LowDimensionalTopology/External/TakhtajanTeo/LICENSE)随源码保留。

## Historical Archon tooling

The previous development workflow used [frenzymath/Archon](https://github.com/frenzymath/Archon),
version `0.3.3`, commit `3fe2618870808d8c20912ab8b5aff80af275a1de` (Apache-2.0,
Copyright 2026 FrenzyMath). Its bundled lean4-skills and lean-lsp-mcp carried
MIT notices for their respective contributors and Oliver Dressler.
The legacy tool/runtime implementation is not included in this mathematical project.
Subsequent development used Archon Horizon. Building this library requires neither tool.

## Tau Ceti、LeanPool 与 Stacks

三个依赖按 [Lake 配置](lakefile.toml) 和[锁定版本](lake-manifest.json)使用，均采用 Apache-2.0 许可。感谢以下项目的作者和贡献者。

- [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti/tree/aa3cfad1274c06cff25f2b58848498b3c3f68d0f) 提供曲面的 Euler 特征、基本群、局部同调、定向、领圈及其他基础工具。项目直接导入官方模块，沿用 LeanPool 的版本。
- [LeanPool/lean-pool](https://github.com/LeanPool/lean-pool/tree/v4.36.0) 提供曲面分类、Jordan 曲线与 Schoenflies 定理、复曲面及 GraphMinor 的圆盘匹配等工具。感谢 Álvaro Begué、Rado Kirov、Ryan McCorvie、Jack McCarthy、MohammadTaghi Hajiaghayi、Mahdi JafariRaviz 及相关贡献者。
- [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/tree/ea58435651f8d008abd1b5ec5e534e75a56957bb) 已列为直接依赖，当前没有导入其模块。

本库保留以下与依赖版本有关的补充。源文件保留原作者及版权头，完整许可见 [Apache License 2.0](LICENSE)。

- [Collar](LowDimensionalTopology/Geometry/Auxiliary/TauCeti/Collar.lean) 和 [CollarComplement](LowDimensionalTopology/Geometry/Auxiliary/TauCeti/CollarComplement.lean) 选自 The Tau Ceti contributors 在 [d5573ad 的领圈证明](https://github.com/TauCetiProject/TauCeti/tree/d5573ad059a8028aea4cb19c15fa53e5197803b2/TauCeti/Geometry/Manifold/Boundary/Collar) 中的补充结果，按锁定版的领圈接口调整。它们给出紧边界的领圈性质和去掉边界后的同伦等价。
- [PolygonalDiskDeletion](LowDimensionalTopology/Geometry/Auxiliary/LeanPool/PolygonalDiskDeletion.lean) 从 [PolygonalSchoenflies](https://github.com/LeanPool/lean-pool/blob/v4.36.0/LeanPool/ClassificationOfSurfaces/Moise/PolygonalSchoenflies.lean) 的局部移动定理推出删除具有一条自由边的三角形后仍为多边形圆盘。
- [AnalysisImports](LowDimensionalTopology/External/AnalysisImports.lean) 集中列出 LiZhongQC 与 Jacobians 等证明需要的 Mathlib 模块，避免同时导入 Mathlib 与 LeanPool 对 `Graph.IsBridge` 的两个不同定义。这一改动只涉及导入。

### 从旧副本迁移

旧版曾调整导入路径、声明可见性和部分名称，还补过锁定版本中没有的证明。当前保留以上补充，移除两套副本。
旧的 `LowDimensionalTopology.External.LeanPool.*` 和 `LowDimensionalTopology.External.TauCeti.*` 路径已停用。
多数导入可去掉 `LowDimensionalTopology.External.` 前缀，若上游只在证明内部导入某个模块，调用者需要显式导入它。

| 原接口 | 现用接口 |
| --- | --- |
| `TauCeti.Topology.MetricSpace.Orbit.Quotient` | `TauCeti.Topology.MetricSpace.OrbitQuotient` |
| `TauCeti.Topology.Compactification.OnePoint.PGLTriples` | 同目录的 `ProjectiveLine` 和 `MultipleTransitivity` |
| `TauCeti.FundamentalGroup` 下旧版补出的 `mapOfEq_*`、`homeomorphMulEquiv*` 别名 | 根命名空间 `FundamentalGroup` 下相应的上游声明 |
| 旧 `Small.Homotopy` 中的 `smallSingularSubdivisionHomotopy` | `TauCeti.AlgebraicTopology.Singular.Subdivision.Subcomplex` 中的 `subcomplexSubdivisionHomotopy`，取 `S = X.smallSingularSubcomplex U` |
| 本地命名 `Graph.SchoenfliesIsBridge` | LeanPool 原名 `Graph.IsBridge`，使用时避免引入 Mathlib 中的同名定义 |

## Uniformization 依赖

一般一致化证明依赖适配
[LR-UK/Bounded-orbit-wandering-domains](https://github.com/LR-UK/Bounded-orbit-wandering-domains)，
固定提交 `6e306deb8169e834e9cc6662160c70231a7e2a83`，Apache-2.0。
保留 Will (Ziang) Li、Geoffrey Irving、Yury Kudryashov 等原作者的真实归属和版权声明，
其中次级来源、固定提交及完整许可证见 [NOTICE](LowDimensionalTopology/External/Uniformization/NOTICE.md)
与 [UPSTREAM](LowDimensionalTopology/External/Uniformization/UPSTREAM.json)。

## Quasiconformal analysis

本库的 [GenusOnePeriodicAffineQC](LowDimensionalTopology/Geometry/Teichmuller/GenusOnePeriodicAffineQC.lean)
沿用已有 LiZhongQC 固定来源的周期误差界、仿射复合与可注入QC极限定理，
将原 `TorusAffineSharpDistortion` 的缩放论证提为公共接口；新增有界误差推出线性部分可注入的证明。
没有引入新的依赖版本或额外第三方代码副本，原作者及许可证继续保留。


拟共形分析与可测黎曼映射定理复用 Wu Xiaobin 的
[Li-Zhong-QC-formalization](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/tree/1c0d5473c020b66ed5106331a38a61536760b9b2)，
固定提交 `1c0d5473c020b66ed5106331a38a61536760b9b2`，Apache-2.0。
基础选取该定理实际依赖的 84 个模块，另选取 Teichmüller 与 Hurwitz 依赖的 67 个模块，
其中含 11 个 Jacobians、8 个 LiZhongExternal 与 2 个 DouadyEarle 模块；保留原数学命名空间，
不移入上游 `References` 目录。扩展的逐文件来源和验证状态见
[扩展来源记录](LowDimensionalTopology/External/LiZhongQC/PROVENANCE_EXTENSION.md)。
感谢 harfe、Kai Lam 及 Douady–Earle 源码贡献者；次级固定提交与完整许可证随目录保留。
同一固定来源另选取 Bers 复流形与全纯族所需的 6 个模块，精确来源及待验证状态见
[Bers 来源记录](LowDimensionalTopology/External/LiZhongQC/BERS_UPSTREAM.json)。
其中 Jordan 曲线代码的次级来源为
[epfl-lara/jordan-curve-theorem](https://github.com/epfl-lara/jordan-curve-theorem/tree/e442525a662e9e3beb8205b9fa1fc99509076ded/HOLLight-Lean)，
固定提交 `e442525a662e9e3beb8205b9fa1fc99509076ded`，Apache-2.0；
感谢其对 T. C. Hales 的 HOL Light 证明的 Lean 形式化贡献者。
原始文件、本地文件、哈希、兼容修改和次级来源见
[UPSTREAM](LowDimensionalTopology/External/LiZhongQC/UPSTREAM.json) 与
[PROVENANCE](LowDimensionalTopology/External/LiZhongQC/PROVENANCE.md)，完整许可随目录保留。

下列本地适配也基于 Wu Xiaobin（Copyright 2026）的
[Li-Zhong-QC-formalization](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/tree/1c0d5473c020b66ed5106331a38a61536760b9b2)，
固定提交 `1c0d5473c020b66ed5106331a38a61536760b9b2`，Apache-2.0：

- [OffSupportCauchyKernels.lean](LowDimensionalTopology/Geometry/Quasiconformal/OffSupportCauchyKernels.lean)
  适配上游 [LiZhongQC/Ch11/S36_Hamilton.lean](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/blob/1c0d5473c020b66ed5106331a38a61536760b9b2/LiZhongQC/Ch11/S36_Hamilton.lean)
  的核估计与支配微分证明，并复用
  [LiZhongQC/Ch02/S13_Representation.lean](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/blob/1c0d5473c020b66ed5106331a38a61536760b9b2/LiZhongQC/Ch02/S13_Representation.lean)
  的归一化第一变分核。将半平面几何改为实际距离分离条件，推广到任意可测支撑域的开外部；
  推导核的绝对可积性，并通过归一化核的抵消证明同一第一变分的三阶空间导数公式。
- [SchwarzianIdentityVariation.lean](LowDimensionalTopology/Geometry/Quasiconformal/SchwarzianIdentityVariation.lean)
  适配同一 `S36_Hamilton.lean` 的三阶导数与恒等映射处 Schwarzian 变分证明，并复用
  [LiZhongQC/Ch05/S21_UniversalTeichmuller.lean](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/blob/1c0d5473c020b66ed5106331a38a61536760b9b2/LiZhongQC/Ch05/S21_UniversalTeichmuller.lean)
  的参数 Taylor、Cauchy 估计及导数全纯性结果。空间域推广为任意实际固定开域，
  从真实全纯族、局部一致界及第一变分导出导数交换与 Schwarzian 参数导数。

- [PoincareKernelSeries.lean](LowDimensionalTopology/Geometry/Teichmuller/PoincareKernelSeries.lean)
  适配同一 `S36_Hamilton.lean` 的 Poincaré 级数局部可求和界、核积分与展开证明。
  求和保留原矩阵群的完整 Möbius 像，并证明 ±I 的真实重复计数；
  原紧黎曼面的每个二次微分使用未缩放的基本域核种子，得到绝对与紧集一致收敛。

- [SourceFundamentalIntegrability.lean](LowDimensionalTopology/Geometry/Teichmuller/SourceFundamentalIntegrability.lean)
  适配同一 `S36_Hamilton.lean` 的紧轨道集展开与 Möbius 高度估计。
  对同一原紧黎曼面的任意给定基本域，证明原可测加权有界系数的非加权可积性；
  不要求系数全纯或自守，保留原矩阵群及 ±I 的真实计数。

- [MeasurablePoincareSeed.lean](LowDimensionalTopology/Geometry/Teichmuller/MeasurablePoincareSeed.lean)、
  [RawAutomorphicKernelInvariant.lean](LowDimensionalTopology/Geometry/Teichmuller/RawAutomorphicKernelInvariant.lean) 与
  [RawSeedBergmanSeries.lean](LowDimensionalTopology/Geometry/Teichmuller/RawSeedBergmanSeries.lean)
  适配同一 `S36_Hamilton.lean` 的支配微分、核面积、核变换与展开证明。
  将原连续全纯系数的分析步骤推广到真实可测可积输入；原函数及给定基本域不变，
  全矩阵群展开保留真实 ±I 重数，再对实际投影群级数严格消去该重数。

- [AhlforsWeillRealAnalytic.lean](LowDimensionalTopology/Geometry/Teichmuller/AhlforsWeillRealAnalytic.lean)
  适配上游 `LiZhongQC/Ch10/S33_BersEmbedding.lean` 的 `l333_core` 有界组装，
  并复用 `LiZhongQC/Ch05/S20_SchwarzDomains.lean` 的配对比值接口。
  本地保留真实规范化配对公式，新证实标量限制与有理组合下的实解析性，
  经既有原生自守参数接口给出同一非对称规范化解及准确 Bers 逆类；
  不复制原长 ODE、规范化或亚纯延拓证明。

- [DERealAnalyticRepresentatives.lean](LowDimensionalTopology/Geometry/Teichmuller/DERealAnalyticRepresentatives.lean)
  适配上游 `LiZhongQC/Ch06/S24_QuasiFuchsian.lean` 的 `s24q_genus_ge_two` 代表／同伦组装，
  复用同一固定归档所分发的 `LiZhongQC/Lemmas/DEDescent.lean` 与 `DouadyEarle/Extension.lean`。
  本地显式证明实际 Cayley 共轭的实解析性，通过既有全纯覆盖分支在全部原图册中下降，
  保留同一原目标及真实标记商类；解析前向下降证明为新作，未复制 Douady–Earle 的证明，
  也未补造该归档未记录的独立仓库、提交或作者。

- [CanonicalFrickeComparisonLift.lean](LowDimensionalTopology/Geometry/Teichmuller/CanonicalFrickeComparisonLift.lean)、
  [CanonicalFrickeMatrixConvergence.lean](LowDimensionalTopology/Geometry/Teichmuller/CanonicalFrickeMatrixConvergence.lean) 与
  [CanonicalFrickeBoundaryNormalization.lean](LowDimensionalTopology/Geometry/Teichmuller/CanonicalFrickeBoundaryNormalization.lean)、
  [NativeFrickeCoordinateContinuityProof.lean](LowDimensionalTopology/Geometry/Teichmuller/NativeFrickeCoordinateContinuityProof.lean)
  复用上游 `LiZhongQC/Ch06/S23_QCOnSurfaces.lean` 的实际 QC 提升与标记同伦判据，
  以及 `LiZhongQC/Ch07/S27_TeichmullerExistence.lean` 的共轭矩阵收敛证明。
  本地适配保留给定多边形端点标记，推导共同甲板修正及全部原矩阵交织关系，
  再由原正 c 规范消去代表元正负号，得到原有序坐标的收敛；边界适配复用
  `LiZhongQC/Ch02/S13_Representation.lean` 的边界对应，以原动态标记的轨道极限
  推导比较提升在 0、1、∞ 的规范化，保留同一个 K 及全部原矩阵交织关系。
  最终连续性证明还复用同一 S27 的实际一致化运输及 `normalizedLift_unique`，
  将原标记比较提升识别为已有规范解，再由原矩阵收敛取得同一 QC 度量商上的连续性。

- [AngularTwistCauchyPolar.lean](LowDimensionalTopology/Geometry/Teichmuller/AngularTwistCauchyPolar.lean)
  适配 Wu Xiaobin 的
  [LiZhongQC/Lemmas/GreenPolar.lean](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/blob/1c0d5473c020b66ed5106331a38a61536760b9b2/LiZhongQC/Lemmas/GreenPolar.lean)，
  固定提交 `1c0d5473c020b66ed5106331a38a61536760b9b2`，Apache-2.0。
  本地改动将有限圆盘上的极坐标范数可积性运输用于全平面角锥系数的实际积分，
  从原三极点核的全局绝对可积性取得半无限半径与角区间乘积上的
  Jacobian 加权联合绝对可积性，随后应用 Fubini；保留原半径 Jacobian、
  角区间与评价点因子，不扩建一般极坐标或奇异核理论。

- [InjectiveHolomorphicJacobian.lean](LowDimensionalTopology/Geometry/SeveralComplexVariables/InjectiveHolomorphicJacobian.lean)
  的一维步骤复用同一固定归档 `LiZhongQC/Lemmas/Conformal.lean` 的
  `deriv_ne_zero_of_injOn`。高维归纳使用本项目已有的原坐标与解析纤维证明，
  保留独立的解析零集圆盘前提；没有复制外部 Weierstrass preparation 证明。

- [NativeLiftedHorizontalArcNoClosure.lean](LowDimensionalTopology/Geometry/Teichmuller/NativeLiftedHorizontalArcNoClosure.lean) 与
  [QuadraticSubintervalLiftLength.lean](LowDimensionalTopology/Geometry/Teichmuller/QuadraticSubintervalLiftLength.lean)
  分别适配上游 [LiZhongQC/Ch11/S35_DiscTeichmullerMaps.lean](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/blob/1c0d5473c020b66ed5106331a38a61536760b9b2/LiZhongQC/Ch11/S35_DiscTeichmullerMaps.lean)
  的 `a35_rayLength_pos` 正积分论证与
  [LiZhongQC/Lemmas/UniformizedUniqueness.lean](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/blob/1c0d5473c020b66ed5106331a38a61536760b9b2/LiZhongQC/Lemmas/UniformizedUniqueness.lean)
  的 `utm_length_lift` 分区积分论证。第一项用于原二次微分的实际上半平面提升及
  任意非退化有限参数区间，两端允许为零点，不增加有限长度或圆盘可积性前提。
  第二项将真实分区的端点从0、1推广为给定子区间，利用有限原生长度取得可容许分区，
  再由定义下确界的两向不等式识别提升积分；不增加 C1 或微分非零前提。

- [QuadraticProjectionDistance.lean](LowDimensionalTopology/Geometry/Teichmuller/QuadraticProjectionDistance.lean)
  适配 Wu Xiaobin 同一固定提交 `1c0d5473c020b66ed5106331a38a61536760b9b2`（Apache-2.0）的
  [LiZhongQC/Lemmas/UniformizedUniqueness.lean](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/blob/1c0d5473c020b66ed5106331a38a61536760b9b2/LiZhongQC/Lemmas/UniformizedUniqueness.lean)
  中 `utm_length_lift` 的有限分区 Lipschitz 拼接步骤，用于同一原生上半平面路径。
  本地再以现有全纯投影与有限开覆盖细分构造实际投影分区，由原密度积分和路径下确界证明距离不增；不增加微分非零或有限长度前提。
- [ActualQuadraticGeodesicLift.lean](LowDimensionalTopology/Geometry/Teichmuller/ActualQuadraticGeodesicLift.lean)
  适配 Wu Xiaobin 同一固定提交 `1c0d5473c020b66ed5106331a38a61536760b9b2`（Apache-2.0）的
  [LiZhongQC/Lemmas/UniformizedUniqueness.lean](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/blob/1c0d5473c020b66ed5106331a38a61536760b9b2/LiZhongQC/Lemmas/UniformizedUniqueness.lean)
  中 `utm_length_lift` 的有限分区提升 Lipschitz 论证，将端点从0、1改为实际子区间。
  本地由源测地性与已有局部有限距离自动导出该区间有限性，再接合原提升积分、投影距离界及实际仿射子路径，未增加公开有限长度或正则性前提。
- [NativeMaximalHorizontalTrajectory.lean](LowDimensionalTopology/Geometry/Teichmuller/NativeMaximalHorizontalTrajectory.lean)
  适配同一固定提交的 [LiZhongQC/Ch07/S26_TeichmullerUniqueness.lean](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/blob/1c0d5473c020b66ed5106331a38a61536760b9b2/LiZhongQC/Ch07/S26_TeichmullerUniqueness.lean)
  中 `s26v_mem_critArc` 的实际自然坐标流盒、有限可继续区间重叠唯一性与曲线拼接构造；
  保留原紧黎曼面及同一二次微分，将区间并显式保存为含0的最大开区间，并复用有限端趋于原微分零点的定理。

- [NativeFiniteQuadraticMinimum.lean](LowDimensionalTopology/Geometry/Teichmuller/NativeFiniteQuadraticMinimum.lean)
  适配同一固定提交的 [LiZhongQC/Ch07/S25_QuadraticDifferentials.lean](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/blob/1c0d5473c020b66ed5106331a38a61536760b9b2/LiZhongQC/Ch07/S25_QuadraticDifferentials.lean)
  中 `shortest_isPhiGeodesicRS` 的局部最短连接、图册内拼接及有限长度消去证明；
  保留实际原生上半平面的同一提升微分、原曲线与全部道路竞争者，抽去局部证明中未使用的紧致前提。

- [NativeRootHorizontalFlowAction.lean](LowDimensionalTopology/Geometry/Teichmuller/NativeRootHorizontalFlowAction.lean)
  适配同一固定提交的 [LiZhongQC/Ch07/S26_TeichmullerUniqueness.lean](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/blob/1c0d5473c020b66ed5106331a38a61536760b9b2/LiZhongQC/Ch07/S26_TeichmullerUniqueness.lean)
  中 `s26v_trajAt_chart` 的实际坐标转移、邻域恒等式及链式求导，将全局 (1,0) 根与原轨线切向量的乘积运输到固定图；
  其余部分通过既有流盒、根比值常数与轨线唯一性接口，证明同一具体时间映射的全时定向及零元、加法规律。

- [NativeRootHorizontalFlowContinuity.lean](LowDimensionalTopology/Geometry/Teichmuller/NativeRootHorizontalFlowContinuity.lean)
  适配同一固定提交的 [LiZhongQC/Ch07/S26_TeichmullerUniqueness.lean](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/blob/1c0d5473c020b66ed5106331a38a61536760b9b2/LiZhongQC/Ch07/S26_TeichmullerUniqueness.lean)
  中 `s26v_a_natAt_chart` 的实际坐标转移、邻域恒等式及链式求导，以及 `s26v_flowBox_line` 的局部逆函数计算；
  用于固定自然管上的全局 (1,0) 根收缩和同一具体时间映射的联合连续性，其余部分通过现成自然管及轨线唯一性接口组合。

- [NativeRootHorizontalFlowArea.lean](LowDimensionalTopology/Geometry/Teichmuller/NativeRootHorizontalFlowArea.lean)
  适配同一固定提交的 [LiZhongQC/Ch07/S26_TeichmullerUniqueness.lean](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/blob/1c0d5473c020b66ed5106331a38a61536760b9b2/LiZhongQC/Ch07/S26_TeichmullerUniqueness.lean)
  中 `s26v_a_pair_core` 的自然坐标分片积分计算，以及 `s26v_pair_average` 的临界集零测拉回、a.e. 指标替换步骤；
  用实际根定向双射与固定管符号证明单次覆盖，再组合现成积分接口与 Borel 子空间迹，得到同一时间映射的单向面积不变性。

- [HorizontalZeroJoinProngSeparation.lean](LowDimensionalTopology/Geometry/Teichmuller/HorizontalZeroJoinProngSeparation.lean)
  适配 Wu Xiaobin（Copyright 2026）同一固定提交
  [LiZhongQC/Ch07/S25_QuadraticDifferentials.lean](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/blob/1c0d5473c020b66ed5106331a38a61536760b9b2/LiZhongQC/Ch07/S25_QuadraticDifferentials.lean)
  中 `zero_critical_trajectories` 的正实系数分解及单位相位判别，并复用其公共相位接口；
  从标准线性射线改用于同一实际曲线的非恒定径向参数，随后组合现成连续单射单调性、
  单位根及余弦接口得到两条实际水平射线的分离。上游许可证 Apache-2.0 已完整保留。

- [SensePreservingLocalWinding.lean](LowDimensionalTopology/Geometry/Auxiliary/Analysis/SensePreservingLocalWinding.lean)
  适配 Wu Xiaobin（Copyright 2026）同一固定提交
  [LiZhongQC/Ch01/S08_Compactness.lean](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/blob/1c0d5473c020b66ed5106331a38a61536760b9b2/LiZhongQC/Ch01/S08_Compactness.lean)
  的像四边形构造及任意闭曲线绕数运输，沿用 Apache-2.0 许可。
  本地以已证局部绕数与共形运输取代收敛论证，用于同一拟共形映射下原规范切割的保向性。

- [PositiveLocalWindingInverse.lean](LowDimensionalTopology/Geometry/Auxiliary/Analysis/PositiveLocalWindingInverse.lean) 与 [SensePreservingDenseLocalWinding.lean](LowDimensionalTopology/Geometry/Auxiliary/Analysis/SensePreservingDenseLocalWinding.lean)
  适配 Wu Xiaobin（Copyright 2026）同一固定提交
  [LiZhongQC/Ch01/S08_Compactness.lean](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/blob/1c0d5473c020b66ed5106331a38a61536760b9b2/LiZhongQC/Ch01/S08_Compactness.lean)
  的对数同伦与像四边形论证，沿用 Apache-2.0；本地补出实际逆映射的正绕数及稠密正绕数点判据，
  用于原正环带完整扭曲的保向性，包括两条固定边界圆。

- 本批原 Jordan 边界次序与有限边界 Green 公式的适配使用同一 Wu Xiaobin 固定版本
  `1c0d5473c020b66ed5106331a38a61536760b9b2`（Apache-2.0）的实际绕数、
  Carathéodory 边界延拓、Cauchy–Pompeiu 与紧支局部化证明。
  [ConformalClosedDiscLogIncrement.lean](LowDimensionalTopology/Geometry/Auxiliary/Analysis/ConformalClosedDiscLogIncrement.lean)、
  [JordanUniformizerDiscCoordinates.lean](LowDimensionalTopology/Geometry/Quasiconformal/JordanUniformizerDiscCoordinates.lean)
  及 [FiniteBoundaryLocalization.lean](LowDimensionalTopology/Geometry/Quasiconformal/FiniteBoundaryLocalization.lean)
  保留原始来源；有限边界的 Fubini／零面积装配和原端点射线论证由本项目给出。
- [OriginalMirrorReferenceMobius.lean](LowDimensionalTopology/Geometry/Teichmuller/OriginalMirrorReferenceMobius.lean)
  使用同一版本的实际拟共形提升和共形半平面自同构识别，保持给定反射与实际所选覆盖；
  未假设原 WP 等距性。

- [HolomorphicParameterZeroPersistence.lean](LowDimensionalTopology/Geometry/SeveralComplexVariables/HolomorphicParameterZeroPersistence.lean)
  适配同一 Wu Xiaobin 固定版本的 `RiemannMapping.hurwitz_injOn` 中倒数最大模论证；
  后续横向导数与原零集解析圆盘使用 Mathlib 及已保留归属的原局部解析图册，未移入 Weierstrass 预备定理。
  相关单射全纯 Jacobian 消费者沿用原域、原函数及原坐标，保留 Apache-2.0 来源。

- [CanonicalAxisJordanClosure.lean](LowDimensionalTopology/Geometry/Teichmuller/CanonicalAxisJordanClosure.lean)
  和 [CanonicalAxisSeparationCore.lean](LowDimensionalTopology/Geometry/Teichmuller/CanonicalAxisSeparationCore.lean)
  适配同一 Wu Xiaobin 固定版本的 `StdGenLink2.lean` 中实际直线的 Jordan 闭合与端点分离证明；
  保留原作者与 Apache-2.0 许可，Cayley 连续性及边界接口改用本项目已有证明。
  原标记的弦、共同径向基路与覆盖变换词另由本项目原曲面接口追踪，没有替换给定标记。

- [CanonicalHandleChordSimplicity.lean](LowDimensionalTopology/Geometry/Teichmuller/CanonicalHandleChordSimplicity.lean)
  适配同一 Wu Xiaobin 固定版本 `StdGenChordLoops.lean` 的径向路径与边界纤维论证，
  保留 Apache-2.0 归属；本地使用原多边形商的既有边界纤维接口，保持给定弦及完整周期。

- 本轮原弦交叉与单纯提升的适配使用同一固定版本（Apache-2.0）：
  `CanonicalHandleChordGerms.lean` 对应 `StdGenChordLoops.s83sg_chord_chart`，
  `CanonicalChordCoveringCrossing.lean` 对应 `StdGenLift.s83sg_lift_cross`，
  `CanonicalChordLiftSimplicity.lean` 使用 `StdGenGroup` 的整数特征与原覆盖提升论证。
  `QuadraticFiniteMinimumFibers.lean` 复用 `S25_QuadraticDifferentials` 的拼接与有限长度消去证明；
  `SmoothQuasiconformalGenusZero.lean` 保留 `LowGenusQC` 的实际 Möbius 同伦代表及其共形性。
  本地适配保持原曲面、原标记、原迹与实际伸缩常数，出处同时保留在对应源码中。

感谢 Wu Xiaobin；完整许可继续保留于
[LiZhongQC/LICENSE](LowDimensionalTopology/External/LiZhongQC/LICENSE)。

## Riemann–Roch

紧黎曼曲面的 Riemann–Roch 分析基础复用 Rado Kirov 的
[jacobian-claude](https://github.com/rkirov/jacobian-claude/tree/73212f7ef2bb46a7884710b18fe1e18b8509e3e5)，
固定提交 `73212f7ef2bb46a7884710b18fe1e18b8509e3e5`，Apache-2.0。
基础移入源为上述固定 QC 仓库中的 183 模块集成版本，原始 Git、集成版本与本地哈希分别记录。
Teichmüller 扩展另含 11 个模块，其归属和独立来源核验范围见
[扩展记录](LowDimensionalTopology/External/Jacobians/PROVENANCE_EXTENSION.md)。
历史 Stokes 来源保留 Michal J Wallace 的 MIT 许可与固定参考版本。
感谢 Rado Kirov、Wu Xiaobin、Michal J Wallace；完整来源及局部图册适配见
[PROVENANCE](LowDimensionalTopology/External/Jacobians/PROVENANCE.md) 与
[UPSTREAM](LowDimensionalTopology/External/Jacobians/UPSTREAM.json)，完整许可随目录保留。

后续移入代码继续记录准确上游 URL、提交、文件、许可和本地改动，并保留原版权及作者信息。
本项目许可证不替代各第三方组件的权利与许可。

- [HorizontalZeroJoinModelCost.lean](LowDimensionalTopology/Geometry/Teichmuller/HorizontalZeroJoinModelCost.lean)
  适配 Wu Xiaobin（Copyright 2026）同一固定提交
  [LiZhongQC/Ch07/S25_QuadraticDifferentials.lean](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/blob/1c0d5473c020b66ed5106331a38a61536760b9b2/LiZhongQC/Ch07/S25_QuadraticDifferentials.lean)
  中 `s25g_segLen_add` 的相邻区间积分分解，以及 `s25e_cone_case_apex` 的具体锥势与端点值计算；
  对同一实际 Lipschitz 参数保留两个径向积分，再用实际水平射线的扇形界及现成锥势下界、折径竞争曲线，
  证明其加权长度等于该模型距离。上游 Apache-2.0 许可证已完整保留。

- [NativeHorizontalSideSegment.lean](LowDimensionalTopology/Geometry/Teichmuller/NativeHorizontalSideSegment.lean)
  适配 Wu Xiaobin（Copyright 2026）同一固定提交
  [LiZhongQC/Ch07/S25_QuadraticDifferentials.lean](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/blob/1c0d5473c020b66ed5106331a38a61536760b9b2/LiZhongQC/Ch07/S25_QuadraticDifferentials.lean)
  中 `s25g_straight_seg` 的虚部均值定理论证；保留同一实际参数，配合连续单射的实部单调性证明局部线段像等式。
  自然坐标与逆映射直接复用现成公共接口，未重证其存在性。上游 Apache-2.0 许可证已完整保留。

## Elliptic interior regularity

光滑 Beltrami 正则性复用 Alejandro Soto Franco 的
[EllipticPDE](https://github.com/alejandro-soto-franco/EllipticPDE)，固定提交
`0ccb4cf910ea8f14c63247869d2f640203e03a4f`，Apache-2.0。
选取 `Regularity.Local.Evans` 的 123 个直接及传递证明依赖模块，保留原作者、版权头和完整许可；
本地调整 import 前缀并移除五处全局 unusedSectionVars 诊断关闭选项。
原始文件与实际修改见 [UPSTREAM](LowDimensionalTopology/External/EllipticPdes/UPSTREAM.json)，
致谢与完整许可见 [NOTICE](LowDimensionalTopology/External/EllipticPdes/NOTICE.md)
及 [LICENSE](LowDimensionalTopology/External/EllipticPdes/LICENSE)。
本项目另证原 Beltrami 系数的真实椭圆矩阵、任意原 C1 解的弱方程，以及几乎处处光滑代表与该同一连续函数的逐点一致性。

## ReasLib / optpku stacks

[AnalyticOpenMapping](LowDimensionalTopology/Geometry/Surfaces/Riemann/AnalyticOpenMapping.lean)
的一维局部开映射二分论证适配自 Zichen Wang、Zaiwen Wen 的 ReasLib，
[固定提交](https://github.com/optpku/stacks/tree/e2299cf97f975b08e7b5b59202ed00adc80ff6b7)
`e2299cf97f975b08e7b5b59202ed00adc80ff6b7`，Apache-2.0。
源码保留作者与许可证头；本地将结论连接到本项目原黎曼图册、已有恒等定理及真实亚纯球面映射。
未引入该仓库为依赖，也未复制其依赖或构建产物。

## Kähler geodesic rigidity

本项目引入 [qinz1yang/differential-geometry](https://github.com/qinz1yang/differential-geometry/tree/fd2f07fba4c6c102ba626c59153ad98da8f0d442)
中度量、张量丛、Levi–Civita 联络、曲率及测地线所需的模块，按 Apache-2.0 发布。
保留原 [NOTICE](LowDimensionalTopology/External/DifferentialGeometry/NOTICE)
与 [LICENSE](LowDimensionalTopology/External/DifferentialGeometry/LICENSE)。
模块范围、原始版本与Lean 4.36 适配见
[移植说明](LowDimensionalTopology/External/DifferentialGeometry/GEODESIC_RIGIDITY_SOURCE.md)。
下方早先采用的紧空间基本群代码仍使用原先登记的版本。

## Compact fundamental groups

[CompactFundamentalGroup](LowDimensionalTopology/External/DifferentialGeometry/CompactFundamentalGroup.lean)
复用 Bennett Chow、OpenAI 的 [qinz1yang/differential-geometry](https://github.com/qinz1yang/differential-geometry)，
固定提交 `13c41a632efb8fbf93101c8a20f2a9214ab33240`，Apache-2.0。
仅合并五个实际有限生成证明模块及四个必要路径辅助模块中的选定定义；原作者、版权头与完整
[LICENSE](LowDimensionalTopology/External/DifferentialGeometry/LICENSE)均保留。
具体来源路径与本地 Mathlib 4.36／可见性／局部 transparency 适配见
[归属说明](LowDimensionalTopology/External/DifferentialGeometry/README.md)。
此处仅使用移植的证明。原有限穿孔载体不要求紧致。


## PaperLib: standard pants and Baer isotopy (2026-12-08)

复用 [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers)
固定提交 `e40841e338ca701766205118b02a9f4339ceef94` 的标准双曲 pants、Baer 同痕和所需曲面模型代码，
原作者为 The PaperLib contributors，采用 Apache-2.0 许可。保留原始版权、作者、数学参考文献，
以及各模块的参考文献标注。
[来源、适配说明和完整许可](LowDimensionalTopology/External/PaperLib/NOTICE.md) ·
[固定模块清单](LowDimensionalTopology/External/PaperLib/UPSTREAM.json)。

该批 PaperLib 原始清单记录当时的 Tau Ceti 版本和移植过程。现在所有 PaperLib 模块都直接使用上列官方 Tau Ceti 依赖。
后续的 simple-curve intersection、切割领圈及局部同调定向证明沿用相应作者、参考文献和 Apache-2.0 许可。
有关本原周期的证明见 [OriginalFreeLoopPrimitivePeriod](LowDimensionalTopology/Geometry/Surfaces/Hyperbolic/OriginalFreeLoopPrimitivePeriod.lean)。

## PaperLib 闭可定向曲面分类（2026-12-10 续轮）

本轮复用 [Google DeepMind formal-papers](https://github.com/google-deepmind/formal-papers/tree/4573418837ba257bb7b870b5536c64527b803642)
的21个胞腔构造与曲面分类模块，固定版本 `4573418837ba257bb7b870b5536c64527b803642`。
感谢 PaperLib 贡献者；原 Apache-2.0 许可、源码署名与全部对应次级文献 annotations 均保留。
实际依赖闭包、版本区别、本地导入适配及只读来源政策见
[分类来源说明](LowDimensionalTopology/External/PaperLib/NOTICE.CELLULAR_CLASSIFICATION.md)
和[逐文件清单](LowDimensionalTopology/External/PaperLib/UPSTREAM.CELLULAR_CLASSIFICATION.json)。
验证使用本库的移植副本。

## OpenAI math: local quotient topology（2026-12-11）

有限边界商的局部同胚构造复用 [OpenAI math](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68)，
固定提交 `231fff3d84657fd4e36282e32c099d048bbe6b68`，Apache-2.0。
仅移植 `OAI/Yamabe/Manifolds/AtlasLocalHomeomorphism.lean` 与
`OAI/Yamabe/Surgery/BlockQuotientTopology.lean`，保留上游完整许可证及实际来源记录，
调整本项目导入和当前 Lean/Mathlib 的 elaboration。
具体范围与本地适配见 [NOTICE](LowDimensionalTopology/External/OpenAIMath/NOTICE.md)，
[LICENSE](LowDimensionalTopology/External/OpenAIMath/LICENSE) 随源码保存。
这些模块提供一般商空间拓扑；实际 pants 的边界配对、局部扇区、解析过渡、亏格和标记仍由本项目证明。

## PaperLib 的凸性、等变链复形与不变环（2026-12-12）

本轮另使用 [Google DeepMind formal-papers 的 PaperLib](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib)。
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
原项目按 [Apache-2.0](LowDimensionalTopology/External/PaperLib/LICENSE) 发布。以下列出具体改写范围，原数学参考资料见对应 Lean 文件。

| 上游源文件 | 本项目中的适配 |
| --- | --- |
| [Decomposable.lean](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Probability/SetValuedMartingale/Decomposable.lean) | [ContinuousMidpointConvexity](LowDimensionalTopology/Geometry/Auxiliary/Analysis/ContinuousMidpointConvexity.lean) 采用闭集中点凸性的二进有理数逼近证明，应用于实平面中的上图集。 |
| [AugComplex/Basic.lean](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/AlgebraicTopology/Equivariant/AugComplex/Basic.lean) | [AlternatingDoldObstruction](LowDimensionalTopology/Geometry/Auxiliary/Topology/AlternatingDoldObstruction.lean) 分开处理差分与范数算子，将链级下降论证用于任意素数阶作用。 |
| [GoingDown.lean](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/RingTheory/Invariant/GoingDown.lean) | [FiniteFixedRingNormal](LowDimensionalTopology/Geometry/Teichmuller/FiniteFixedRingNormal.lean) 使用不变环整闭性的分式域证明，适配原生 Mathlib 不变环。 |
| [Reynolds.lean](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/RingTheory/Invariant/Reynolds.lean) | [FiniteFixedRingNoetherian](LowDimensionalTopology/Geometry/Teichmuller/FiniteFixedRingNoetherian.lean) 使用群阶可逆性的转移及理想升链下降，直接在不变环构造平均。 |

绕数、Baer 同痕、标准双曲曲面和测地多边形等还调用了本项目已署名的 PaperLib 模块。
其固定版本与原有引文沿用各自来源说明。外部目录只作源码查阅，编译和审计针对本项目中的证明。

## 复解析隐函数、曲面粘合与内蕴距离（2026-12-12 第二轮）

以下适配保留 Apache-2.0 许可和原作者信息。各文件头列明版本和改动。

| 上游与原文件 | 本库中的改动 |
| --- | --- |
| Google DeepMind [formal-papers / AnalyticImplicit](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/Calculus/AnalyticImplicit.lean)，The PaperLib contributors | [AnalyticGermImplicit](LowDimensionalTopology/Geometry/Teichmuller/AnalyticGermImplicit.lean) 取局部复解析隐函数部分，适配本机 Mathlib 的逆函数定理。 |
| Google DeepMind [formal-papers / ClosedGluing](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Topology/Metrizable/ClosedGluing.lean)，The PaperLib contributors | [ClosedAdjunction](LowDimensionalTopology/Geometry/Surfaces/ClosedAdjunction.lean) 取沿闭子集粘合时的商空间、接缝等价和闭嵌入部分。 |
| [LeanPool / Cuffs](https://github.com/LeanPool/lean-pool/blob/dfedc5af120a65cceeb2fc10f2f6c3973ab085fe/LeanPool/GraphMinor/Surface/Cuffs.lean)，MohammadTaghi Hajiaghayi、Mahdi JafariRaviz 及 Lean Pool contributors | [CompactBoundaryCuffs](LowDimensionalTopology/Geometry/Surfaces/CompactBoundaryCuffs.lean) 将有限边界圆周分解推广到本身可能非紧而边界紧的曲面。 |
| Tau Ceti [Variation](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Topology/Path/Variation.lean) 和 [Intrinsic/Basic](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Topology/MetricSpace/Intrinsic/Basic.lean)，The Tau Ceti contributors | [OriginalRegionLengthTriangle](LowDimensionalTopology/Geometry/Surfaces/Hyperbolic/OriginalRegionLengthTriangle.lean) 改写路径变差拼接和下确界比较，用于指定开区域中的内蕴长度。 |

Dehn 环带的核心曲线校直还复用了本库已有的 PaperLib 环境同痕证明，来源见[PaperLib 来源及适配说明](LowDimensionalTopology/External/PaperLib/NOTICE.md)。
