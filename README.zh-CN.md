# Lean 4 低维拓扑与几何

[English](README.md) · **简体中文** · [全库入口](LowDimensionalTopology.lean) · [许可证](LICENSE) · [来源与致谢](THIRD_PARTY_NOTICES.md)

本库研究离散群几何、Teichmüller 理论和测地映射的刚性，收录了两部著作和两篇论文的形式化成果。下文的链接可直接查看 Lean 中的命题与证明。

[Lean v4.36.0](lean-toolchain) · [Mathlib v4.36.0](lakefile.toml) · [依赖版本清单](lake-manifest.json)

<!-- reference-acknowledgment:start -->
## 离散群几何

Alan F. Beardon 的 [*The Geometry of Discrete Groups*](https://doi.org/10.1007/978-1-4612-1146-4) 共十一章。选定正文范围内的 **838 项均已完成**，其中 835 项由本库实现，3 项复用已有结果。统计包括定义及选定的无编号结论，不包括习题和介绍书外内容的注记。
<!-- reference-acknowledgment:end -->

- **双曲几何**　定义反演、交比和 Möbius 变换，建立[双曲空间各模型之间的对应](LowDimensionalTopology/Geometry/Hyperbolic/ModelMaps/)，研究测地线、距离、面积以及变换在理想边界上的作用。
- **离散群**　形式化初等群、[极限集](LowDimensionalTopology/Geometry/DiscreteGroups/LimitSet/)和不连续作用，证明 [Jørgensen 不等式及其常数的最优性](LowDimensionalTopology/Geometry/DiscreteGroups/Jorgensen/JorgensenInequality.lean)。
- **Fuchsian 群**　构造 [Dirichlet 基本域](LowDimensionalTopology/Geometry/Fuchsian/Dirichlet/)，在明确给出边配对、顶点循环和展映射条件的情形下证明 [Poincaré 多边形定理](LowDimensionalTopology/Geometry/Fuchsian/FundamentalDomain/RawVertexChartRecovery.lean)，由商空间的签名推导[有限面积公式](LowDimensionalTopology/Geometry/Fuchsian/Signature/Area/OriginalActualSignatureArea.lean)。

反过来，哪些签名能由实际的群实现？[签名实现定理](LowDimensionalTopology/Geometry/Fuchsian/Signature/Realization/Existence.lean)给出了充要条件。设亏格为 $g$，椭圆元阶数为 $m_i\ge 2$，抛物端有 $s$ 个，双曲边界端有 $t$ 个。存在具有这一签名的有限生成非初等 Fuchsian 群，当且仅当

$$
2g-2+s+t+\sum_i\left(1-\frac{1}{m_i}\right)>0.
$$

## Teichmüller 空间引论

本库按 Y. Imayoshi 和 M. Taniguchi 的 *An Introduction to Teichmüller Spaces* 正文开展形式化，主要讨论亏格 $g\ge 2$ 的闭曲面。选定范围内有 **224 个编号条目**，其中 181 项由本库证明，25 项复用已有结果，12 项为定义，**6 项待证**。第 7.2.4 节关于 Kodaira–Spencer 形变理论的讨论不在形式化范围内。

### 已形式化的核心定义与定理

| 主题 | 主要结果 |
| --- | --- |
| 标记与坐标 | [六种模型之间的比较映射](LowDimensionalTopology/Geometry/Teichmuller/OriginalMarkedModelsProved.lean#L99)将带标记曲面、拟共形映射和 Fuchsian 群等不同描述联系起来，并给出同胚。给定正向典范切割时，可以[构造正规化模型](LowDimensionalTopology/Geometry/Teichmuller/OriginalOrientedCanonicalModelsAvailable.lean#L27)。 |
| 长度与扭转 | 在原书所需的有限型情形中，可将[指定的有限族互不相交的内部测地线](LowDimensionalTopology/Geometry/Surfaces/Hyperbolic/OriginalPrescribedPantsConstruction.lean#L59)扩充为裤分解。在闭曲面上，[Fenchel–Nielsen 坐标](LowDimensionalTopology/Geometry/Teichmuller/OriginalFNFullCoordinates.lean#L36)给出到 $(0,\infty)^{3g-3}\times\mathbb R^{3g-3}$ 的同胚。 |
| 拟共形映射 | 证明[可测 Riemann 映射定理](LowDimensionalTopology/Geometry/Quasiconformal/MeasurableRiemannMapping.lean)和 [Teichmüller 存在唯一性定理](LowDimensionalTopology/Geometry/Teichmuller/NormalizedTeichmullerMaps.lean#L131)，用[全纯二次微分空间的 $L^1$ 开单位球](LowDimensionalTopology/Geometry/Teichmuller/TeichmullerL1Parameters.lean#L116)参数化 Teichmüller 空间，并证明 [Teichmüller 度量完备](LowDimensionalTopology/Geometry/Teichmuller/GeneralQCCompleteness.lean#L131)。 |
| 复几何 | Bers 嵌入赋予 Teichmüller 空间复维数为 $3g-3$ 的复结构。Teichmüller 空间是 [Stein 流形](LowDimensionalTopology/Geometry/Teichmuller/TeichmullerGammaSteinProof.lean#L81)，[模空间是正规复解析空间](LowDimensionalTopology/Geometry/Teichmuller/OriginalModuliNormalAnalyticProof.lean#L28)。 |
| 映射类 | 证明了 [Mumford 紧性定理](LowDimensionalTopology/Geometry/Teichmuller/CompactGenusMumfordCompactnessProof.lean#L93)和闭曲面的 [Nielsen–Thurston 分类定理](LowDimensionalTopology/Geometry/Teichmuller/OriginalNielsenThurstonProved.lean)。 |

**Weil–Petersson 几何**　Weil–Petersson 度量是[光滑](LowDimensionalTopology/Geometry/Teichmuller/WeilPeterssonLocalCoefficientSmoothnessProof.lean#L102)的 [Kähler 度量](LowDimensionalTopology/Geometry/Teichmuller/WeilPeterssonBookKahler.lean#L86)，在[映射类群的作用下不变](LowDimensionalTopology/Geometry/Teichmuller/WeilPeterssonModularInvariance.lean#L159)。[曲率定理](LowDimensionalTopology/Geometry/Teichmuller/WeilPeterssonBookCurvatureSigns.lean#L188)表明，标量曲率在每一点都严格为负。对任意非零切向量，相应的 Ricci 曲率和全纯截面曲率也都严格为负。按原书的约定，[Wolpert 公式](LowDimensionalTopology/Geometry/Teichmuller/OriginalFNBookWolpertProof.lean#L66)给出辛形式在长度与扭转坐标下的表达式

$$
\omega_{\mathrm{WP}}=\sum_{j=1}^{3g-3} d\tau_j\wedge d\ell_j.
$$

### 尚待在 Lean 中证明的七条命题

以下七条中有六条是编号结论，第 2 条是辅助命题。点击各项标题可查看完整的 Lean 声明。

1. [射影交数谱的球面定理](LowDimensionalTopology/Unproved/Surfaces/ProjectiveIntersectionClosureSphere.lean#L26)。本质简单闭曲线的射影交数谱的闭包应当同胚于 $S^{6g-7}$。该闭包的紧性已证。
2. [赋测叶状结构](LowDimensionalTopology/Unproved/Surfaces/MeasuredFoliationIntersectionGeometry.lean#L28)。在各曲线类中取横截测度的下确界，所得交数谱应当给出一一对应。一边是非退化赋测叶状结构在同痕和 Whitehead 变换下的等价类，另一边是加权简单闭曲线交数谱闭包中的非零点。
3. [长度谱的裤坐标](LowDimensionalTopology/Unproved/Teichmuller/NativePantsIntersectionChart.lean#L37)。带标记长度谱空间应与交数谱锥中各裤线坐标均为正的区域同胚，且保持裤线长度，对其余曲线给出误差界。还需证明每个新增的射影长度谱都是射影交数谱的极限。这一步已[归结到取离散值的谱](LowDimensionalTopology/Geometry/Teichmuller/PantsDiscreteRemainderCriterion.lean)。
4. [Thurston 紧化的闭球定理](LowDimensionalTopology/Unproved/Teichmuller/NativeThurstonClosedBall.lean#L33)。由射影带标记长度谱得到的紧化应当同胚于 $6g-6$ 维闭球，且在同一个同胚下，Teichmüller 空间对应开球，第 1 项中的球面对应边界。
5. [双全纯自同构](LowDimensionalTopology/Unproved/Teichmuller/RoydenModularAutomorphisms.lean#L30)。Teichmüller 空间的每个双全纯自同构都应由映射类诱导。该作用的核在 $g>2$ 时平凡，在 $g=2$ 时为二阶群。
6. [Kobayashi 距离与 Teichmüller 距离](LowDimensionalTopology/Unproved/Teichmuller/RoydenKobayashiEquality.lean#L29)。目标是证明 $d_K=d_T$。本库已证 $d_T/3\le d_K\le d_T$，还差最优下界。
7. [全纯二次微分的等距刚性](LowDimensionalTopology/Unproved/Teichmuller/RoydenQuadraticL1Rigidity.lean#L25)。给定两张同亏格曲面，它们的全纯二次微分空间之间的每个复线性 $L^1$ 等距同构都应形如 $q\mapsto c\,h^*q$，其中 $h$ 是双全纯映射，$|c|=1$。

依赖未证命题的结果在定理中显式列出相应假设。[Unproved](LowDimensionalTopology/Unproved/README.md) 还保留了两条旧表述供对照，修正后的版本均已证明。下文关于 Weil–Petersson 测地映射的论文所用的文献结论另行列出。

## 双曲闭曲面之间的测地映射

设 $S,T$ 是闭、连通、可定向的双曲曲面。若双射 $f:S\to T$ 将每条完整测地线的点集恰好映到一条完整测地线的点集，则 **$f$ 是等距映射**。测地线可以自交，也可以不闭合。证明无需假设 $f$ 连续，也无需假设逆映射保持测地线。

[英文论文](docs/geodesic-rigidity/main-20261211.tex)和[中文稿](docs/geodesic-rigidity/main-zh-20261211.tex)给出了[当前 Lean 证明](LowDimensionalTopology/Geometry/GeodesicRigidity/December2026/Main.lean#L18)采用的论证。[早期讲义](docs/geodesic-rigidity/main-zh.tex)中的证明也已形式化。旧版主定理和推论以注释保留，这两个声明各自只编译一次。[证明与源码对照](docs/geodesic-rigidity/PROGRESS.md)列出了两条证明路线与 Lean 代码的对应关系。

## Kähler 流形的测地映射

[论文](docs/geodesic-rigidity-WP/main-20261215.tex) · [证明与源码对照](docs/geodesic-rigidity-WP/PROGRESS.md) · [外部命题登记表](docs/geodesic-rigidity-WP/unproved.json)

**[定理 A](LowDimensionalTopology/Geometry/GeodesicRigidityWP/Kahler/MainTheorem.lean#L44) 已在 Lean 中证明。** 设 $(M,g_1)$ 是实维数大于二、实截面曲率严格为负的连通 Kähler 流形。设 $F$ 是到黎曼流形 $(N,g_2)$ 的微分同胚。若每条非恒定测地线的像在局部重新参数化后仍是测地线，则存在全局常数 $c>0$，使得 $F^*g_2=cg_1$。两个度量均无需完备。

**[定理 B](LowDimensionalTopology/Geometry/GeodesicRigidityWP/MainTheorem.lean#L44) 的证明以五组文献结论为前提。** 对两张带标号穿孔的曲面，若均满足 $3g_i+n_i\ge 5$，则它们的 Weil–Petersson 空间之间存在上述微分同胚时，必有 $(g_1,n_1)=(g_2,n_2)$ 且 $F^*G_2=G_1$。五组前提分别涉及[连通性和维数](LowDimensionalTopology/Unproved/GeodesicRigidityWP/FiniteType.lean#L25)、[Kähler 性与严格负的实截面曲率](LowDimensionalTopology/Unproved/GeodesicRigidityWP/Curvature.lean#L24)、[度量完备化的分层](LowDimensionalTopology/Unproved/GeodesicRigidityWP/Completion.lean#L36)、[轨形覆盖的拉回](LowDimensionalTopology/Unproved/GeodesicRigidityWP/Orbifold.lean#L46)和 [Farey 距离](LowDimensionalTopology/Unproved/GeodesicRigidityWP/FiniteType.lean#L31)。其中 WP 度量完备化的分层超出了原书闭曲面理论的范围。

**复杂度为一的两种曲面**　从覆盖数据出发，Lean 证明了一次穿孔环面和四次穿孔球面之间的[度量倍数关系](LowDimensionalTopology/Geometry/GeodesicRigidityWP/Models.lean#L33) $F_0^*G_{0,4}=2G_{1,1}$。[度量证明](LowDimensionalTopology/Geometry/GeodesicRigidityWP/MetricRigidity.lean#L50)利用这两种类型的分层恢复缩放比例和曲面类型。第六组前提是 Weng 的曲率上界，只用于另一个[标量曲率上确界的比较结论](LowDimensionalTopology/Geometry/GeodesicRigidityWP/ScalarSupremum.lean#L97)。
