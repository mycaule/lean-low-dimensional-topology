# 完整测地线载体保持映射的刚性

## 2026-12-14 同一定理的两份形式化证明

**当前只编译新版主定理及其推论。** 两条路线使用相同的数学假设。对闭、连通、可定向双曲曲面之间的点集双射，只假设每条完整测地线载体的像恰好是一个完整载体，就能推出给定映射保持原双曲距离。无需预设连续性、可测性、保持定向或逆映射保持载体。

| 文稿 | Lean 源码与状态 | 证明路线 |
| --- | --- | --- |
| [main-20261211.tex](main-20261211.tex) | [新版主定理](../../LowDimensionalTopology/Geometry/GeodesicRigidity/December2026/Main.lean)，当前编译 | 解析倒数、双线束、覆盖变换群和理想圆周 |
| [main-zh.tex](main-zh.tex) | [原版主定理](../../LowDimensionalTopology/Geometry/GeodesicRigidity/Chapter14/Main.lean)，原证明与推论已注释保留 | 平方的有理分式、解析包络、全局提升 |

公开名称仍为 `LowDimensionalTopology.Geometry.GeodesicRigidity.completeGeodesicRigidity` 和同一名称空间下的 `completeGeodesicRigidity_isometry`。两个声明都由新版提供。原模块继续导出这两个名称，原有调用无需修改。原证明的辅助引理仍可用。

原稿基于 Rethlas 于 2026-09-13 调用 gpt-6-astra 完成的 [blueprint](blueprint_verified-20260913.md)。新稿的主定理是 `thm:main`，证明在第 7 节。[新增模块](../../LowDimensionalTopology/Geometry/GeodesicRigidity/December2026/)覆盖主证明所需步骤。第 8 节另列的相关命题未计入这次验收。

### 新稿与 Lean 的对应

| 新稿 | 已实现的论证和入口 |
| --- | --- |
| 第 2–4 节 | 复用载体提升、四次中心投影的局部回返、三投影的加法结构和公共代数群。将可数系数域扩为可数实闭域，在单位元邻域把 PSL 作用转为矩阵作用，得到[局部群参数](../../LowDimensionalTopology/Geometry/GeodesicRigidity/December2026/LocalProjectiveArc.lean)。 |
| 第 5 节，排除两类环面 | 用已有的可数误差引理缩小区间。取伸缩比 $(n+1)/n$，在可数子群的商中[比较相邻两次幂](../../LowDimensionalTopology/Geometry/GeodesicRigidity/December2026/LocalTorusPowers.lean)。每个分式线性分支给出次数不匹配的[非零多项式](../../LowDimensionalTopology/Geometry/GeodesicRigidity/December2026/LocalTorusPolynomial.lean)，故只能覆盖有限多个值。[实乘法群和圆群均被排除](../../LowDimensionalTopology/Geometry/GeodesicRigidity/December2026/LocalTorusExclusion.lean)。 |
| 第 5 节，加法刚性 | [加法映射的解析分支](../../LowDimensionalTopology/Geometry/GeodesicRigidity/December2026/LocalAnalyticAdditive.lean)给出唯一斜率和可数值误差。用有理仿射变换与剪切矩阵得到倒数的覆盖，再用 Hua 恒等式恢复平方。极化后的斜率构成实数域自同态。由两个不同有理点的差商恢复[逆映射的解析覆盖](../../LowDimensionalTopology/Geometry/GeodesicRigidity/December2026/LocalAnalyticInverse.lean)，第二次应用加法刚性，得到[唯一非零标量](../../LowDimensionalTopology/Geometry/GeodesicRigidity/December2026/LocalInversionRigidity.lean)。 |
| 第 6 节，从弧到开盘 | [双线束判别](../../LowDimensionalTopology/Geometry/GeodesicRigidity/December2026/TwoPencils.lean)给出可逆射影分支，或至多三个例外中心，允许无穷远点。Lean 直接处理源直线上有无穷多个共线像点的情形。[连接线的提升与实际分支](../../LowDimensionalTopology/Geometry/GeodesicRigidity/December2026/ArcToDisk.lean)保留覆盖变换标签，先排除可数条直线，再恢复开盘内每一点的覆盖。 |
| 第 6 节，唯一射影变换 | 通过[特征空间](../../LowDimensionalTopology/Geometry/GeodesicRigidity/December2026/CoincidenceLines.lean)把非等价分支的重合点限制在有限条直线上。复用原有的双重关联条件与 Baire 论证确定一般点的标签。每个例外点处用线束计数[恢复同一射影变换](../../LowDimensionalTopology/Geometry/GeodesicRigidity/December2026/SingleProjectivity.lean)。 |
| 第 6–7 节，全局延拓 | 对偶平面的开直线族给出[覆盖变换群的包含关系](../../LowDimensionalTopology/Geometry/GeodesicRigidity/December2026/DiskGlobalDeck.lean)。由紧致性和有界双曲位移估计证明[圆周上的每一点属于轨道闭包](../../LowDimensionalTopology/Geometry/GeodesicRigidity/December2026/OrbitBoundary.lean)。目标纤维的离散性排除内点极限。用[五个圆周点确定二次型](../../LowDimensionalTopology/Geometry/GeodesicRigidity/December2026/ConicRigidity.lean)，再用一个内点确定正负号，得到整个圆盘的射影等距。最后复用弦交比、过点线束和原商距离公式[下降到曲面](../../LowDimensionalTopology/Geometry/GeodesicRigidity/December2026/OrbitDescent.lean)。 |

### 验收

公开版在根目录完成 `lake build` 后，运行 `python3 docs/geodesic-rigidity/validation/run.py` 即可复核主定理。

[验收脚本](validation/run.py)核对新版源码和原模块导出的是同一个原距离定理及 `Isometry` 推论，并检查声明归属。它读取编译后的证明项，沿本目录中的实际依赖核对上表的关键步骤。新版复用共同基础引理，不调用原来的环面排除、平方极化总定理、解析包络或全局延拓总定理。两个公开声明均只依赖 `propext`、`Classical.choice`、`Quot.sound`。脚本不会提取或重编注释中的旧证明。

**新版主定理已通过最终验收。** 发布前的源码验收使用 Lean 与 Mathlib v4.36.0，新增的 44 个模块共含 294 个声明。全库 6973 个模块通过严格构建，179122 个声明通过公理审计，未发现非标准公理。两处声明数均包含私有和自动生成的声明。分别单独导入新、旧模块时，原距离等式和 `Isometry` 推论的类型检查均通过。证明依赖检查、四组文档验收及源码质量检查也已通过。

## 2026-11-26 第一条证明路线的历史验收

目标是 [公开讲义](main-zh.tex) 第143行的 `thm:main-preview`，亦即第14章的 `thm:bi-geodesic-closed`。文献见 [main-zh.bib](main-zh.bib)。Lean 代码归于 `LowDimensionalTopology/Geometry/GeodesicRigidity/ChapterXX/`。

完整主定理和标准 `Isometry` 结论已在 Lean / Mathlib v4.36.0 下完成证明与本地验收。101 个新增模块通过无警告定向编译、实际 Archon Lean LSP 诊断及公理审计（共 1720 个声明，无非标准公理）；全库无警告构建、公理审计（3837 个模块、115115 个声明）及四个文档验收入口也已通过。当时已核准原距离声明。

已验收文件：

- 第2章：`Carriers`、`KleinDistance`、`SurfaceMetric`、`SurfaceMetricLength`、`ModelCarriers`。
- 第3章：`CentralProjection`、`ProjectiveLineAgreement`、`ProjectiveChordCrossRatio`、`KleinDeckMatrices`。
- 第4章：`AnalyticZeroLines`、`CategoryProduct`、`CountableBranches`、`CategorySlices`。
- 第5章：`MatrixCentralizer`。
- 第6章：`ProjectiveHessian`、`AffineProjectiveContinuation`、`IncidencePencils`、`RankOneLocal`、`ProjectivePDECompatibility`、`ZeroCurvature`、`StraightRestrictions`、`RankOneBranch`、`EnvelopeIncidence`、`HeavyAnalytic`、`HeavyCarriers`、`ProjectiveEnvelope`、`AnalyticCoverRefinement`、`ModelEnvelope`。
- 第7章：`SurfaceDescent`、`CoveringSurjectivity`、`ProjectivePencilCounting`、`KleinLinePlanes`、`ProjectiveDiscIsometry`、`PencilExtension`、`LocalProjectiveCarriers`、`GlobalExtension`、`CollapseIncidence`、`CollapsePencils`、`ProjectiveCollapse`、`ModelCollapse`。
- 第8章：`ProjectionLoops`、`ReturnNeighborhood`、`NativeReturnLines`、`AdaptedFrame`、`LocalProjectivities`、`NativeLineCharts`、`DeckProjection`、`ProjectionBranches`、`SourceProjectionStep`、`FourNativeSteps`、`CountableProjectiveReturns`。
- 第9章：`ArithmeticCoordinates`、`AdditionCenters`、`AdditionGeometry`、`AdditionPencil`、`AdditionReturnBranches`、`CenteredPencils`、`GeometricAdditionTrace`。
- 第10章：`PencilSquare`、`RationalPencilSquare`、`PencilRightGroups`、`GenericPencilAgreement`、`PencilRealizations`、`StandardPencilGroups`、`CommonPencilBase`、`PencilGroupCharts`、`PencilGroupParameters`、`SeparatedPencilProduct`、`PencilSumComparison`、`CommonPencilCoordinates`、`CommonPencilDefect`。
- 第11章：`AdditiveInjection`、`GenericDefect`、`LocalProjectiveConjugacy`、`PSLConjugacy`、`RealCoefficientClosure`、`GeometricLocalTrace`。
- 第12章：`AffineCover`、`LocalAdditiveMobiusCover`、`StandardScalars`、`GlobalInversionCover`、`QuadraticFractionCover`、`SquarePolarization`、`LocalAdditiveDefectRigidity`。
- 第13章：`MultiplicativeGraphStabilizer`、`CharacterDefects`、`CircleCayley`、`MultiplicativeExclusion`、`PencilCoordinateLaws`、`PencilParameterRigidity`、`ProjectiveArcCover`。
- 第14章：`SourcePencils`、`ConnectorIntersection`、`RationalBranches`、`ProjectiveArcCover`、`AdaptedArcCover`、`CenteredArcCover`、`Main`。
- Tau Ceti 借用代码：`LinearAlgebra/Matrix/Commute`、`Topology/Compactification/OnePoint/PGLTriples`、`Topology/MetricSpace/Orbit/Quotient`。

## 精确目标

按用户于 2026-11-26 的范围修订，先证明可定向情形：连通、紧致、无边界、可定向的双曲曲面 S、T 之间，任意点集双射 f 若将每条完整测地线的整个载体恰好映到一个目标完整载体，则 f 保持原双曲距离。输入不含连续性、可测性、可微性或逆映射保持测地线。允许非闭、非简单和自交的完整测地线；f 本身不要求保持定向。讲义原文件保留原文，不可定向情形暂不属于本次目标。

## 按章进度

| 章 | 主定理所需内容 | 状态 |
| --- | --- | --- |
| 1 | 主定理与输入契约 | 完整 Lean 主声明、全库构建及最终契约入口均已通过 |
| 2 | 双曲曲面、覆盖、完整载体及可数交集 | 原曲面商距离、原曲线长度下确界识别、Klein 距离公式、完整载体及其可数交集已验收 |
| 3 | 射影点线、中心投影与矩阵表示 | 中心投影、射影直线判同、弦交比及覆盖变换的矩阵表示已验收 |
| 4 | 可数性、Baire 截面、解析零点与重线 | 可数分支、解析零线、乘积类别及 Baire 截面引理已验收 |
| 5 | 可数域、二阶矩阵中心化子和加法函数 | 二阶矩阵中心化子及所用 Tau Ceti 选段已验收 |
| 6 | 可数解析图像覆盖产生射影分支 | 射影 Hessian、仿射射影延拓、交点线束、秩分支、微分方程相容性、零曲率、直线限制、包络交点、解析重线、重线载体、射影包络、解析覆盖细化及曲面模型衔接已验收 |
| 7 | 射影分支合一、全局延拓与等距 | 全局射影延拓、覆盖满射、射影盘等距及原曲面等距下沉、射影分支合一及原曲面模型衔接已验收 |
| 8 | 指定基点附近的局部射影返回 | 投影循环、返回邻域、实际返回线、适配标架、局部射影性及线坐标已验收；覆盖投影、投影分支及源投影步骤、四次返回及可数返回已验收 |
| 9 | 联合加法矩阵清单 | 算术坐标、加法中心、加法几何、线束矩阵、返回分支、中心化及实际几何迹已验收；源乘法构造不进入主定理依赖链 |
| 10 | 交换方形、共同一维群及固定可数误差群 | 矩阵方形、右群、泛型一致性、实际矩阵实现、三类标准群、共同基点、群参数、分离变量乘法、线束求和及共同群坐标及共同可数误差定理已验收 |
| 11 | 补齐局部输入、消除可数误差与修复核 | 加法单射、可数误差集、局部射影共轭、PSL 归一化及可数实闭系数扩域及实际几何迹到局部共轭的衔接已验收 |
| 12 | 加法函数的局部射影刚性 | 仿射与分式覆盖、平方极化及局部可数加法误差刚性已验收 |
| 13 | 排除分裂乘法型与圆群型 | 乘法稳定子、特征误差、完整圆群参数及局部共轭下的乘法型排除、实际线束参数运算律及参数刚性及几何弧上的射影覆盖已验收 |
| 14 | 两束直线重建与完整主定理拼接 | 源线束、连接线交点、有理分支重建、射影弧覆盖到全局等距、适配弧衔接、中心化输入、完整主定理及标准 Isometry 结论均已验收；全库与最终契约检查通过 |

证明主链为第8–9章 → 第10–11章 → 第12–13章 → 第14章的二维重建 → 第6–7章的几何刚性。第2–5章提供各处所需基础。定向验收、全库升级验收与最终契约检查均已完成。

## 必须保留的范围与衔接

- 现有 `Surfaces.ClosedHyperbolicSurface` 继承黎曼面结构，与本文的可定向范围相符。复用其覆盖与商模型时仍须明确原双曲距离及完整测地线载体的对应；无需为本次任务建立不可定向曲面的模型桥接。
- 第8章的局部返回需要使所得子弧包含后续指定的坐标零点；原构造可以选定该点，形式陈述须明确这一量词。
- 第13章不可数像的论证需要正长度区间，应用时使用非空开区间。第12章只在加法单射的实际像上使用逆映射。
- 第14章的有理交点公式仅在两条连接线及交点均非退化、且交点位于目标盘内的实际开域使用。

外部代码只有在核准实际声明、许可并通过本项目验证后才记为复用。现有复用调查本身不增加已证数量。
