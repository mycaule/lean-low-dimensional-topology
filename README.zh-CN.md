# Lean 4 低维拓扑与几何

[English](README.md) · **简体中文**

[Lean v4.36.0](lean-toolchain) · [Mathlib v4.36.0](lakefile.toml) · [全库入口](LowDimensionalTopology.lean) · [许可证](LICENSE) · [第三方致谢](THIRD_PARTY_NOTICES.md)

<!-- reference-acknowledgment:start -->
## 离散群几何

Alan F. Beardon 的 [*The Geometry of Discrete Groups*](https://doi.org/10.1007/978-1-4612-1146-4) 共十一章，选定的正文范围内 **838 项已全部完成**。其中 835 项由本项目实现，3 项复用已有库结果。统计包括定义和选定的无编号结论，不包括习题和介绍书外内容的注记。
<!-- reference-acknowledgment:end -->

- **Möbius 变换与双曲几何。** 定义了反演、交比和 Möbius 变换在理想边界上的作用，建立了[双曲空间各模型之间的对应](LowDimensionalTopology/Geometry/Hyperbolic/ModelMaps/)，并在这些模型中研究测地线、距离和面积。
- **离散群。** 形式化了初等群、[极限集](LowDimensionalTopology/Geometry/DiscreteGroups/LimitSet/)和不连续作用，证明了 [Jørgensen 不等式及其常数的最优性](LowDimensionalTopology/Geometry/DiscreteGroups/Jorgensen/JorgensenInequality.lean)。
- **Fuchsian 群。** 构造了 [Dirichlet 基本域](LowDimensionalTopology/Geometry/Fuchsian/Dirichlet/)，在明确给出顶点循环、边配对和展映射条件的情形下证明了 [Poincaré 多边形定理](LowDimensionalTopology/Geometry/Fuchsian/FundamentalDomain/RawVertexChartRecovery.lean)，并用商空间的亏格、尖点数和椭圆元阶数推导了[有限面积公式](LowDimensionalTopology/Geometry/Fuchsian/Signature/Area/OriginalActualSignatureArea.lean)。

反过来，哪些数值数据能由实际的群实现？[签名实现定理](LowDimensionalTopology/Geometry/Fuchsian/Signature/Realization/Existence.lean)给出了充要条件。设亏格为 $g$，椭圆元阶数为 $m_i\ge 2$，抛物端有 $s$ 个，双曲边界端有 $t$ 个。存在具有这一签名的有限生成非初等 Fuchsian 群，当且仅当

$$
2g-2+s+t+\sum_i\left(1-\frac{1}{m_i}\right)>0.
$$

## Teichmüller 空间引论

本项目按 Y. Imayoshi 和 M. Taniguchi 的 *An Introduction to Teichmüller Spaces* 正文开展形式化，主要讨论亏格 $g\ge 2$ 的闭曲面。选定范围内共有 **224 个编号条目**，其中 181 项由本项目证明，25 项复用已有结果，12 项为定义，**6 项待证**。与 Kodaira–Spencer 形变理论的联系不在本次范围内。

| 主题 | 已形式化的核心定义与定理 |
| --- | --- |
| 带标记曲面 | 利用一致化和规范化的 Fuchsian 群，证明[带标记曲面模型和 Fricke 模型](LowDimensionalTopology/Geometry/Teichmuller/OriginalMarkedModelsProved.lean)给出的空间同胚。 |
| 长度与扭转 | 构造了双曲裤面，并处理了[有限型曲面的裤分解](LowDimensionalTopology/Geometry/Surfaces/Hyperbolic/OriginalFiniteTypePantsProved.lean)。在闭曲面上，[Fenchel–Nielsen 坐标](LowDimensionalTopology/Geometry/Teichmuller/OriginalFNFullCoordinates.lean)给出了到 $(0,\infty)^{3g-3}\times\mathbb R^{3g-3}$ 的同胚。 |
| 拟共形映射 | 证明了[可测 Riemann 映射定理](LowDimensionalTopology/Geometry/Quasiconformal/MeasurableRiemannMapping.lean)和 [Teichmüller 存在唯一性定理](LowDimensionalTopology/Geometry/Teichmuller/NormalizedTeichmullerMaps.lean)，用[全纯二次微分空间的 $L^1$ 开单位球](LowDimensionalTopology/Geometry/Teichmuller/TeichmullerL1Parameters.lean)参数化 Teichmüller 空间，并证明 [Teichmüller 度量完备](LowDimensionalTopology/Geometry/Teichmuller/GeneralQCCompleteness.lean)。 |
| 复几何 | Bers 嵌入赋予 Teichmüller 空间复维数为 $3g-3$ 的复结构。证明了它是 [Stein 流形](LowDimensionalTopology/Geometry/Teichmuller/TeichmullerGammaSteinProof.lean)，并证明了[模空间是正规复解析空间](LowDimensionalTopology/Geometry/Teichmuller/OriginalModuliNormalAnalyticProof.lean)。 |
| 映射类 | 证明了 [Mumford 紧性定理](LowDimensionalTopology/Geometry/Teichmuller/CompactGenusMumfordCompactnessProof.lean)和闭曲面的 [Nielsen–Thurston 分类定理](LowDimensionalTopology/Geometry/Teichmuller/OriginalNielsenThurstonProved.lean)。 |
| Weil–Petersson 几何 | Weil–Petersson 度量是[光滑](LowDimensionalTopology/Geometry/Teichmuller/WeilPeterssonLocalCoefficientSmoothnessProof.lean#L104)的 [Kähler 度量](LowDimensionalTopology/Geometry/Teichmuller/CanonicalHarmonicBookKahler.lean#L47)，在[映射类群的作用下不变](LowDimensionalTopology/Geometry/Teichmuller/WeilPeterssonModularInvariance.lean#L164)。[曲率定理](LowDimensionalTopology/Geometry/Teichmuller/OriginalWPSecondVariationOfFiniteKahler.lean#L47)表明，标量曲率在每一点都严格为负。对每个非零切向量，相应的 Ricci 曲率和全纯截面曲率也都严格为负。按原书的约定，[Wolpert 公式](LowDimensionalTopology/Geometry/Teichmuller/OriginalFNBookWolpertProof.lean)为 $\omega_{\mathrm{WP}}=\sum_j d\tau_j\wedge d\ell_j$。 |

### 尚待在 Lean 中证明的结果

对于亏格 $g\ge 2$ 的闭曲面，还有 **7 条命题待证**。其中 6 条是编号结论，第 2 条是辅助结论。点击各项标题可查看对应的 Lean 声明。

1. [射影交数谱的球面定理](LowDimensionalTopology/Unproved/Surfaces/ProjectiveIntersectionClosureSphere.lean#L26)。本质简单闭曲线的射影交数谱的闭包同胚于 $S^{6g-7}$。该闭包的紧性已经证明。
2. [赋测叶状结构与交数](LowDimensionalTopology/Unproved/Surfaces/MeasuredFoliationIntersectionGeometry.lean#L28)。在每个曲线类中取横截测度的下确界，由此得到的交数谱应当给出一一对应。一边是非退化赋测叶状结构在同痕和 Whitehead 变换下的等价类，另一边是加权简单闭曲线交数谱闭包中的非零点。
3. [长度谱的裤坐标](LowDimensionalTopology/Unproved/Teichmuller/NativePantsIntersectionChart.lean#L37)。固定裤分解后，带标记长度谱空间应与交数谱锥中各条裤线坐标均为正的部分同胚。该同胚须保持裤线坐标，且当裤线长度有统一正下界时，对每条其他曲线都要有一致的误差界。剩余一步是证明射影长度谱闭包中的每个新增点都是射影交数谱的极限。
4. [Thurston 紧化的闭球定理](LowDimensionalTopology/Unproved/Teichmuller/NativeThurstonClosedBall.lean#L33)。带标记长度谱射影化后的闭包同胚于 $6g-6$ 维闭球，且在同一同胚下，Teichmüller 空间对应开球，第 1 项的球面对应边界。
5. [双全纯自同构](LowDimensionalTopology/Unproved/Teichmuller/RoydenModularAutomorphisms.lean#L30)。Teichmüller 空间的每个双全纯自同构都由映射类诱导。该作用的核在 $g>2$ 时平凡，在 $g=2$ 时为二阶群。
6. [Kobayashi 距离与 Teichmüller 距离](LowDimensionalTopology/Unproved/Teichmuller/RoydenKobayashiEquality.lean#L29)。两种距离相等。按本库的归一化约定，已证 $d_T/3\le d_K\le d_T$，还需证明 $d_T\le d_K$。
7. [全纯二次微分的等距刚性](LowDimensionalTopology/Unproved/Teichmuller/RoydenQuadraticL1Rigidity.lean#L25)。两张同亏格曲面的全纯二次微分空间之间，每个复线性 $L^1$ 等距同构都形如 $q\mapsto c\,h^*q$，其中 $h$ 是双全纯映射，$|c|=1$。

依赖上述命题的结果会显式列出相应假设。[Unproved](LowDimensionalTopology/Unproved/) 中另有两条旧表述留作对照，修正后的版本均已证明。

## 双曲闭曲面之间的测地映射

设 $S$ 和 $T$ 是闭、连通、可定向的双曲曲面。若双射 $f:S\to T$ 将每条完整测地线的点集恰好映到一条完整测地线的点集，则 **$f$ 是等距映射**。测地线可以自交，也可以不闭合。证明无需假设 $f$ 连续，也无需假设逆映射保持测地线。

[英文论文](docs/geodesic-rigidity/main-20261211.tex)和[中文稿](docs/geodesic-rigidity/main-zh-20261211.tex)给出了[当前 Lean 证明](LowDimensionalTopology/Geometry/GeodesicRigidity/December2026/Main.lean)采用的论证。[早期讲义](docs/geodesic-rigidity/main-zh.tex)中的证明也已形式化。旧版主定理和推论保留在注释中，当前只编译 12 月版主定理及其推论。[证明与源码对照](docs/geodesic-rigidity/PROGRESS.md)列出了两条证明路线与 Lean 代码的对应关系。
