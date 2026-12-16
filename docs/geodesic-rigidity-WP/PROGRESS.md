# Weil–Petersson 测地映射的刚性

[论文](main-20261215.tex) · [外部命题登记表](unproved.json) · [Lean 代码](../../LowDimensionalTopology/Geometry/GeodesicRigidityWP) · [未证声明](../../LowDimensionalTopology/Unproved/GeodesicRigidityWP)

## 两个主定理

1. **定理 A** [`Kahler.projective_rigidity`](../../LowDimensionalTopology/Geometry/GeodesicRigidityWP/Kahler/MainTheorem.lean)。
   在连通、实维数大于二、实截面曲率严格为负的 Kähler 流形上，若到同维黎曼流形的微分同胚
   把非恒定测地线局部映到可重新参数化的测地线，则存在全局常数 $c>0$ 使 $F^*g_2=cg_1$。
   目标无需 Kähler 条件，两边均不要求完备。证明走 Sinyukov 方程路线，不调用论文所引的 Mikeš 定理。
2. **定理 B** [`weilPetersson_geodesic_rigidity`](../../LowDimensionalTopology/Geometry/GeodesicRigidityWP/MainTheorem.lean)。
   两个带标号穿孔曲面都满足 $3g+n\geq 5$ 时，在下列五组文献输入下，
   WP 测地映射给出 $(g_1,n_1)=(g_2,n_2)$ 和 $F^*G_2=G_1$。
   源和目标用同一实模型空间写下。任意两个模型间的微分同胚在基点的导数
   [给出模型等价](../../LowDimensionalTopology/Geometry/GeodesicRigidityWP/Dimension.lean)。

### 定理 A 的证明

先构造目标度量的拉回。从非零初速度出发的局部测地线存在性和重新参数化的二阶导数
给出两联络之差的纯迹形式。比较两个度量的行列式得到全局势函数。由 Sinyukov 方程的
可积性和复结构的平行性，得到辅助向量场的协变导数是标量算子。严格负曲率和 Kähler 对称性
迫使该向量场为零，两联络相同。最后，平行的度量比较算子不能有两个不同的特征值，
否则对应的特征向量给出零截面曲率。连通性使度量倍数在全空间相同。

### 定理 B 的文献输入

| 未证声明 | 用途 |
| --- | --- |
| `BersFiniteType` | 源空间连通，实维数 $6g-6+2n$ 至少为四。 |
| `WolpertCurvature` | 源 WP 度量为 Kähler 度量，所有实截面曲率严格为负。 |
| `WolpertBrockMargalitStrata` | 在源、目标各使用一次。给出完备化中单点层的裤图、曲面粘合的拓扑实现、层与闭包的局部对应及两类开层的限制距离。 |
| `BrockMargalitOrbifoldPullback` | 公共轨形参数化、覆盖次数、局部保面积分片和 Beltrami 系数拉回关系。 |
| `BrockMargalitFarey` | 一次穿孔环面的不同补点中，Farey 邻点等距且最短。 |

上述声明都是 `Prop` 定义。每个调用点需要相应的证明项。定理 B 的前两项用于应用定理 A。
从张量到距离的步骤 [`tensorSimilarity`](../../LowDimensionalTopology/Geometry/GeodesicRigidityWP/Length.lean)
直接对全部 $C^1$ 路径积分并取下确界。

### 复杂度一的两种曲面

[覆盖积分](../../LowDimensionalTopology/Geometry/GeodesicRigidityWP/Orbifold/FiniteCoverIntegral.lean)
利用可数可测分片及每片的 $d$ 个保面积提升，允许去掉零测集。积分乘以 $d$ 是证明出的结论。
单位复相位在 $\mu\overline{\nu}$ 中抵消。二重和四重覆盖分别给出 $2G_{\mathcal O}$ 和
$4G_{\mathcal O}$。通过逆映射的链式法则得到
[$F_0^*G_{0,4}=2G_{1,1}$](../../LowDimensionalTopology/Geometry/GeodesicRigidityWP/Models.lean)。
在系数上以乘 $i$ 表示复结构时，还证明了同一微分同胚的微分与复结构交换。
共同轨形的几何构造和这些局部提升的存在仍属于上表所列的外部条件。

还验证了本节最后的标量曲率结论 [`complexity_one_scalar`](../../LowDimensionalTopology/Geometry/GeodesicRigidityWP/ScalarSupremum.lean)。
实二维标量曲率取为切平面截面曲率的两倍。从 Levi–Civita 联络的唯一性
[证明截面曲率的缩放](../../LowDimensionalTopology/Geometry/GeodesicRigidityWP/SectionalScale.lean)，
再把全部曲率值的集合沿微分同胚搬运，得到
$\sigma(T_{1,1})<\sigma(T_{0,4})=\sigma(T_{1,1})/2<0$。
额外使用的 `WengTorusBound` 是一次穿孔环面的统一严格负上界。
没有假设上确界能取到，定理 B 也不依赖该上界。

## 度量证明

已形式化条件定理 [`similarity_rigidity`](../../LowDimensionalTopology/Geometry/GeodesicRigidityWP/MetricRigidity.lean)。
对两个复杂度至少为二的带标号穿孔曲面，若 WP 空间之间存在距离比为正数
$r$ 的双射，则 $r^2=1$、$g_1=g_2$、$n_1=n_2$。这部分只用上表的后三项。

这里采用了另一条度量证明。记 $L$ 为复杂度一的开层在自身完备化中两个不同补点的最短距离。
取 $-1/L^2$ 作为不变量。Lean 从 Farey 斜率 $0$ 与 $\infty$ 得到最短距离的实现，
证明其在相似映射下除以 $r^2$。由二重、四重覆盖的拉回积分，四次穿孔球面的张量
对应一次穿孔环面张量的两倍，距离比为 $\sqrt 2$。因此球面的不变量是环面的一半，严格较大且仍为负。

用开线段和闭包关系恢复单点层及其邻接层。对顶点处未夹断曲线的子集格，原子恰好是单元素集。
由此得到逐边双射。每个对偶图都有非环边，故最大值就是球面值，先确定 $r^2=1$。
低于最大值的边恰为环，所有裤分解中的最大环数是 $g$。上界用生成树证明，
下界显式构造三价带腿图，特别处理 $(2,0)$。最后由边数恢复 $n$。

## 与原书的关系

[有限型模型](../../LowDimensionalTopology/Geometry/GeodesicRigidityWP/FiniteType.lean)
沿用原书形式化的闭 Riemann 曲面、拓扑亏格、定向光滑标记与 Petersson 配对。
标记同伦固定全部标号，并始终将内部点映到内部。
[带标号标记关系的传递、对称与自反性](../../LowDimensionalTopology/Geometry/GeodesicRigidityWP/MarkedQuotient.lean)已证明，可直接构造标记商。无穿孔时与原标记商等价。
调和 Beltrami 坐标由提升后的 Beltrami 方程及坐标微分指定。度量距离采用 Mathlib 的路径长度下确界。
这些定义指定了定理适用的模型，尚未从零构造全部有限型模型。
原书附录的模空间紧化与此处的 WP 度量完备化是两个对象。完备化的分层描述是新增文献输入。

## 证明检查与代码来源

[专项检查](validation/run.py)沿 Lean 证明项核对定理 A、定理 B 及标量曲率比较的实际依赖，
并检查每个结论使用的公理。三项检查均已通过。定理 A 不使用上述未证命题。
定理 B 使用表中的五组，标量曲率比较使用公共轨形拉回和 Weng 上界。
三个结论的公理均限于 `propext`、`Classical.choice`、`Quot.sound`。

本版使用 Lean 和 Mathlib v4.36.0。已完成的公理审计覆盖全库 5,846 个模块的 135,167 个声明，包含私有及自动生成的声明。外部命题仍是定理的显式前提，公理审计不能证明这些前提成立。

本轮检查了 [differential-geometry](https://github.com/qinz1yang/differential-geometry)、
[OpenGA](https://github.com/CloK-Lab/OpenGA)、
[formal-papers](https://github.com/google-deepmind/formal-papers) 的相关工作。
前者提供了实际采用的联络、曲率、测地线和张量工具。
[固定版本、原始许可及适配记录](../../LowDimensionalTopology/External/DifferentialGeometry/GEODESIC_RIGIDITY_SOURCE.md)
随代码保留。检索到的闭曲面 Fuchsian 表示和裤分解邻接图没有提供本证明所需的 WP 完备化分层。
本轮未从 formal-papers 新复制代码。

## 参考文献

- [Bers, Finite dimensional Teichmüller spaces and generalizations](https://doi.org/10.1090/S0273-0979-1981-14933-8)，有限型空间的维数与连通性。
- [Wolpert, Understanding Weil–Petersson curvature](https://arxiv.org/abs/0809.3699)，定义 1 后关于实截面曲率的叙述。
- [Weng, Ω-admissible theory II](https://www3.math.kyushu-u.ac.jp/~weng/mathann.pdf#page=42)，附录第 280 页。
- [Wolpert, Geometry of the Weil–Petersson completion of Teichmüller space](https://arxiv.org/abs/math/0502528)，第 2 节与定理 13。
- [Brock–Margalit, Weil–Petersson isometries via the pants complex](https://arxiv.org/abs/math/0412499)，定理 2.2、第 3 节、引理 3.2 与其后的注记。预印本第 8 页注记给出的边长倍数为 2。本证明仅使用一次穿孔环面的边长比较；由覆盖积分重算的张量倍数为 2，对应边长倍数为 $\sqrt 2$。
- [Fuladi、de Mesmay、Parlier, Universal families of arcs and curves on surfaces](https://arxiv.org/abs/2302.06336)，裤分解的三价图分类背景。
