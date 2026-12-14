# 双曲闭曲面测地映射的刚性

本文是原题的完整候选证明，按依赖顺序组织。核心步骤是把共同投影中心给出的二变量有理公式，化为同一个一维群中的可数误差；局部射影共轭随后产生一段源测地线上的可数射影图像覆盖。最后利用完整载体的关联，把它扩展为全局等距映射。所有使用的辅助结论均在下文证明；没有调用外部论文的结果。

## 符号与定义表

| 记号或术语 | 含义 |
| --- | --- |
| $D,D'$ | 源、目标双曲平面的 Klein 圆盘。 |
| $S=\Gamma\backslash D$, $T=\Gamma'\backslash D'$ | 闭曲面及其可数覆盖变换群。 |
| $\pi,\pi'$ | 覆盖映射。 |
| $C_L=\pi(L\cap D)$ | 完整测地线的点集，简称载体；$L$ 是圆盘中的实际射影直线。 |
| $f$ | 点双射，满足每个 $f(C_L)$ 恰为一个完整目标载体。 |
| $h:I\to M\cap D'$ | 沿一段嵌入源弧任选目标提升得到的单射；不要求选择可测。 |
| $A$ | 包含固定几何数据系数的可数实闭域。 |
| $M_i(U)=UX_i+Y_i$ | 矩阵元素关于参数 $U$ 仿射线性的矩阵族；仅在行列式非零处作射影变换。 |
| $H_M$ | 将一个非恒定矩阵族在固定参数归一化后，其二维矩阵代数中的非奇异射影类组成的群。 |
| $K(s)$ | 同一个一维交换群的射影参数化；群类型为加法、非零实数乘法或圆群。 |
| $k(t)$ | 由可数个固定射影坐标变换作用于 $h(t)$ 得到的群参数；其纤维可数。 |
| 可数误差 | 群运算中所有误差值落在一个固定可数子群；不是仅对每个参数另有可数清单。 |
| $B:\mathbb R\to\mathbb R$ | 在加法误差归一化中构造的加法单射。 |
| $R_n:V_n\to\mathbb{RP}^2$ | 开域上的解析图像分支，选中分支的点集不必可测。 |
| 余稠密 | 相对于指定开域，补集为第一纲集。 |

# definition def:FH-setting

## statement

Let $D,D'\subset\mathbb{RP}^2$ be Klein disks, let

$$
S=\Gamma\backslash D,\qquad T=\Gamma'\backslash D'
$$

be closed hyperbolic surfaces, and write $\pi,\pi'$ for the covering maps. Both deck groups are countable. A **carrier** is the point set of a complete unparametrized geodesic. For a projective line $L$ meeting $D$, write

$$
C_L=\pi(L\cap D).
$$

Suppose $f:S\to T$ is a bijection and $f(C_L)$ is exactly a complete target carrier for every $L$. No condition on $f^{-1}$ is imposed. Let $U\Subset D$ be a nonempty convex open disk on which $\pi$ is injective, and put $F=f\circ\pi|_U$.

A countable analytic graph cover of $F$ on $X\subset U$ means a sequence of real-analytic maps

$$
R_n:V_n\longrightarrow\mathbb{RP}^2,
\qquad V_n\subset U\text{ open},
$$

such that for each $x\in X$ there is an $n$ with

$$
x\in V_n,\qquad R_n(x)\in D',\qquad
F(x)=\pi'(R_n(x)).
$$

The sets on which particular branches are chosen may be arbitrary. The maps $R_n$ need not be injective, have constant rank, or map their entire domains into $D'$.

# lemma lem:FH-carriers

## statement

Distinct carriers meet in at most countably many points. Two lines meeting a Klein disk project to the same carrier if and only if they are deck translates. The induced map $C\mapsto f(C)$ on carriers is injective.

## proof

Fix a lift $L$ of the first carrier. The second has lifts $\gamma M$, with $\gamma$ ranging over a countable group. Unless some $\gamma M=L$, each meets $L$ in at most one point. This proves both the countable-intersection statement and the assertion about identical carriers: if the projected carriers are equal, the uncountable interval $L\cap D$ cannot be covered by countably many singleton intersections. Finally $f(C_1)=f(C_2)$ and injectivity of $f$ imply $C_1=C_2$.

# lemma lem:FH-category-slices

## statement

If $X$ is comeager in $U$, then, for each fixed $a\in U$, comeager many lines through $a$ have uncountable intersection with $X\cap U$.

## proof

A meager subset of a product of two second-countable locally compact spaces has meager sections outside a meager set of first coordinates. To see this first for a closed nowhere dense set, use a countable base in the second factor: the set of first coordinates whose section contains the closure of a given relatively compact basic open set is closed with empty interior. Take the countable union of these exceptional sets, and then cover a general meager set by countably many closed nowhere dense sets.

Apply this fact in polar coordinates about $a$, away from $a$. On a sufficiently small angular interval and radial interval, these coordinates are a homeomorphism onto an open subset of $U\setminus\{a\}$. A countable collection of such rectangles covers the punctured disk. The complement of $X$ has meager inverse image in every rectangle, so generic directional sections are comeager in every radial interval available in the corresponding chart. For each direction there is a nonempty radial interval inside $U$. Thus generic lines through $a$ meet $X$ uncountably. Replacing $X$ by a dense $G_\delta$ subset causes no loss.

# lemma lem:FH-analytic-lines

## statement

Let $W\subset\mathbb R^2$ be connected and open, and let $g$ be a real-analytic function on $W$ which is not identically zero. Only countably many affine lines contain a nonempty open segment lying in $\{g=0\}\cap W$.

Consequently there is a countable collection of lines $\mathscr E_g$ such that every affine line outside $\mathscr E_g$ meets $\{g=0\}\cap W$ in at most countably many points.

## proof

We use the elementary analytic identity principle: an analytic function vanishing on a nonempty open subset of a connected domain vanishes everywhere. This follows by considering the set of points where every derivative vanishes; it is closed, and Taylor expansion makes it open. A nonzero analytic function of one real variable has isolated zeros.

Let a line $\ell$ contain an open segment $J\subset W$ on which $g=0$. Among all partial derivatives $D^\beta g$ whose restrictions to $J$ are not identically zero, choose one of smallest order $r$. Such a derivative exists, since otherwise all derivatives would vanish at any fixed point of $J$, contradicting the identity principle. Since $g|_J=0$, we have $r\geq1$.

Choose $j$ with $\beta_j>0$ and put $h=D^{\beta-e_j}g$. Minimality gives $h|_J=0$, whereas $\partial_jh|_J$ is not identically zero. At some $p\in J$ we therefore have

$$
h(p)=0,\qquad \nabla h(p)\ne0.
$$

Near such a point, the zero set of $h$ is a connected real-analytic graph in one variable. For each partial derivative $h$ of $g$, its regular zero set admits a countable cover by such connected graph charts, by second countability. Any one chart containing a nonempty segment of $\ell$ lies entirely in $\ell$: an affine linear equation for $\ell$, restricted to the analytic graph, vanishes on an interval and hence everywhere on that chart. Thus each chart can account for at most one line. There are countably many derivatives and countably many charts for each, proving the first assertion.

For a line not among these exceptions, the restriction of $g$ to each connected component of $\ell\cap W$ is a nonzero one-variable analytic function. There are at most countably many such components and at most countably many isolated zeros in each. This proves the second assertion.

# lemma lem:FH-zero-curvature

## statement

Let $R:V\to\mathbb R^2$ be a real-analytic map on a connected open subset of $\mathbb R^2$, with rank two somewhere. If

$$
\det\bigl(DR_x(v),D^2R_x(v,v)\bigr)=0
$$

for every $v$ and every $x$ in a nonempty open subset, then $R$ is the restriction of one nonsingular projective transformation.

## proof

The rank-two locus is open and dense: the analytic determinant $\det DR$ is not identically zero. Work first on a small rank-two disk in the specified open set. Let

$$
B_x(u,v)=(DR_x)^{-1}D^2R_x(u,v).
$$

The curvature hypothesis says $B_x(v,v)$ is parallel to $v$. For a symmetric bilinear map on a two-dimensional vector space, this implies

$$
B_x(u,v)=\alpha_x(u)v+\alpha_x(v)u
$$

for a covector $\alpha_x$. Indeed, writing $B(e_1,e_1)=A e_1$, $B(e_2,e_2)=B e_2$, and comparing coefficients in the condition for $e_1+t e_2$ gives this formula with $\alpha(e_1)=A/2$, $\alpha(e_2)=B/2$.

Write $\alpha=a\,dx+b\,dy$. The equations for $R$ become

$$
R_{xx}=2aR_x,\qquad
R_{xy}=bR_x+aR_y,\qquad
R_{yy}=2bR_y.
$$

Comparing $R_{xxy}$ with $R_{xyx}$ and $R_{xyy}$ with $R_{yyx}$, and using independence of $R_x,R_y$, gives

$$
a_x=a^2,\qquad a_y=b_x=ab,\qquad b_y=b^2.
$$

Set $\lambda=|\det DR|^{-1/3}$. Differentiating the determinant using the displayed equations gives

$$
\lambda_x=-a\lambda,\qquad \lambda_y=-b\lambda.
$$

The equations for $a,b$ imply $D^2\lambda=0$. The product rule also gives $D^2(\lambda R)=0$. Therefore $\lambda$ and both coordinates of $\lambda R$ are affine functions. This expresses $R$ as a projective map on the disk. Its representing matrix is nonsingular, since a singular matrix would have projective image in a line and hence could not have rank two.

Let $P$ be this projectivity. Equality of the projective points $R(x)$ and $P(x)$ is an analytic equation, expressed by the vanishing of their homogeneous cross product. It holds on a nonempty open disk and hence on all of connected $V$. In the chosen affine target chart the denominator of $P$ cannot vanish at a point of $V$: its two numerator coordinates would then also have to vanish, contradicting nonsingularity. Thus $R=P|_V$ everywhere.

# lemma lem:FH-straight-restrictions

## statement

Let $R:V\to\mathbb R^2$ be real analytic on a connected open set $V\subset U$, and suppose it has rank two somewhere but is not projective. There is a countable set $E_R\subset U$ such that, for each $a\in U\setminus E_R$, at most countably many lines through $a$ have a nonempty open segment in $V$ which $R$ maps into a target line.

## proof

Use source affine coordinates $(x,y)$. Discarding the single vertical line in any pencil causes no difficulty. Parametrize the other lines by

$$
L_{m,b}=\{(t,mt+b):t\in\mathbb R\}.
$$

The incidence domain

$$
\mathcal I_V=\{(m,b,t):(t,mt+b)\in V\}
$$

is open. Cover it by countably many nonempty boxes $B_j\times I_j$ with connected open rectangles $B_j$ in the $(m,b)$ plane and open intervals $I_j$; rational boxes contained in $\mathcal I_V$ suffice. Define

$$
\kappa(m,b,t)=
\det\left(
R_x+mR_y,
R_{xx}+2mR_{xy}+m^2R_{yy}
\right)_{(t,mt+b)}.
$$

This analytic function cannot vanish identically on any such box. If it did, the coordinate change

$$
(m,b,t)\longmapsto(t,mt+b,m)
$$

would show that curvature vanishes on an open set of point-direction pairs. That open set contains a product of a point disk and a direction interval. At a fixed point curvature is a polynomial in $m$, so vanishing on the interval makes it vanish in all directions. The previous lemma would make $R$ projective on $V$, a contradiction.

For each box choose a fixed $t_j\in I_j$ such that

$$
g_j(m,b)=\kappa(m,b,t_j)
$$

is not identically zero on $B_j$. A rational $t_j$ is available by continuity. If $R$ maps an open segment of $L_{m,b}\cap V$ into a line, its curvature vanishes on that segment. Choose one incidence box containing a point of the segment. On the connected interval $I_j$, the analytic function $t\mapsto\kappa(m,b,t)$ then vanishes identically, so $g_j(m,b)=0$. Consequently the set of all nonvertical lines with a straight restriction is contained in the union of these countably many proper analytic zero sets in line space.

The pencil through $a=(a_1,a_2)$ is the affine line

$$
\ell_a=\{(m,b):b=a_2-ma_1\}
$$

in line space. By the preceding analytic-lines lemma, only countably many such pencils have a segment contained in a zero set $\{g_j=0\}\cap B_j$, for any fixed $j$. Declare their source centers exceptional, and take the countable union over $j$. At every other center, its pencil meets every one of the zero sets in at most countably many points. Adding back the vertical direction proves the claim.

# lemma lem:FH-rank-one

## statement

Let $R:V\to\mathbb R^2$ be analytic on connected open $V$ and have rank at most one everywhere. If it maps a source line segment nonconstantly into a target line $M$, then its entire image is contained in $M$.

## proof

At some interior point of the segment its derivative along the segment is nonzero. Choose a target affine coordinate $R^1$ with nonzero derivative there, and use $(R^1,t)$ as local source coordinates, where $t$ is a suitable source linear coordinate. Rank at most one implies that in these coordinates the second target coordinate has zero $t$ derivative, so locally it is a function of $R^1$ alone. The given segment sweeps an interval of $R^1$ values, on which the image lies in $M$. Shrinking the coordinate neighborhood to these values shows that an open source set maps into $M$. An affine linear equation for $M$, composed with $R$, is analytic and zero on this open set. The identity principle extends it to all of $V$.

# lemma lem:FH-heavy-branches

## statement

Suppose $F$ has a countable analytic graph cover on $X\subset U$. After replacing the cover by a countable refinement, every branch is analytic into the standard affine target chart and has connected domain. For this refined cover define

$$
A_n=\{x\in X\cap V_n:R_n(x)\in D',\ F(x)=\pi'R_n(x)\}.
$$

Call $L$ heavy for $n$ if $L\cap A_n$ is uncountable. Then:

1. Every line with uncountable $L\cap X$ is heavy for some branch.
2. A heavy branch has a nonconstant straight restriction on some source segment in $L\cap V_n$.
3. Constant branches are never heavy. A nonconstant rank-at-most-one branch whose image is not a line is never heavy.
4. For all branches whose images are contained in lines, the collection of actual source lines heavy for one of these branches is countable.
5. If a projective branch $R_n=P_n|_{V_n}$ is heavy for $L$, then $P_nL$ meets $D'$ and

   $$
   f(C_L)=\pi'(P_nL\cap D').
   $$

## proof

Every selected value lies in $D'$ and therefore in the standard affine target chart. Restrict each branch to the inverse image of that chart and split this open set into its countably many connected components. This gives the indicated refinement and still covers $X$.

Assertion 1 is countable pigeonhole. For assertion 2, put $f(C_L)=C'_M$. On $L\cap A_n$, every $R_n(x)$ lies on one of the countably many lines $\delta M$, with $\delta\in\Gamma'$. One of these lines contains the images of uncountably many such points. The open set $L\cap V_n$ has countably many interval components, so one component contains an uncountable subset of those points, and hence a subset with an accumulation point inside that component. An affine line equation for $\delta M$, composed with the analytic restriction of $R_n$, vanishes identically on the component. The restriction is nonconstant because $\pi'R_n=F$ is injective on its uncountable agreement set. This proves assertion 2. The rank-one lemma gives assertion 3.

For assertion 4, fix a branch whose image lies in a line $M_n$. If it is heavy for $L$, the carriers $f(C_L)$ and $C'_{M_n}$ have an uncountable intersection, so they coincide. Carrier-map injectivity shows that all source lines heavy for this branch lift the same source carrier. There are only countably many such lifts. Taking the union over branches remains countable.

For assertion 5, the selected values show both that $P_nL$ meets $D'$ and that the two stated target carriers have uncountably many points in common. They are therefore equal.

# lemma lem:FH-projective-envelope

## statement

If $X$ is comeager in $U$ and $F$ has a countable analytic graph cover on $X$, then there are countably many nonsingular projective transformations $P_i\in\operatorname{PGL}(3,\mathbb R)$ such that for **every** $x\in U$ some $i$ satisfies

$$
P_i x\in D',\qquad F(x)=\pi'(P_i x).
$$

## proof

Refine the branches as in the previous lemma and collect all those which are restrictions of nonsingular projectivities. Let $P_i$ denote these projectivities. Every remaining rank-two branch has a countable exceptional set of source centers by the straight-restrictions lemma. Let $E\subset U$ be the countable union of these sets.

Fix $a\in U\setminus E$. Comeager many lines in its pencil meet $X$ uncountably. Each is heavy for some branch. Outside a countable set of lines in this pencil, that branch can be neither a nonprojective rank-two branch nor a branch with image in a line. The other nonprojective branches cannot be heavy at all. Thus uncountably many lines through $a$ are heavy for projective branches.

Choose a lift $z\in D'$ of $F(a)$. For each projective-heavy line $L$ through $a$, assertion 5 of the previous lemma gives

$$
z\in\delta P_iL
$$

for some $i$ and $\delta\in\Gamma'$. Equivalently, $L$ passes through $P_i^{-1}\delta^{-1}z$. If none of these countably many points were $a$, at most countably many lines through $a$ could satisfy the condition. This contradicts the preceding uncountability. Therefore $P_i a=\delta^{-1}z\in D'$ for some $i,\delta$, proving the desired cover on $U\setminus E$.

Now fix any line $L$ meeting $U$. Its intersection with $U\setminus E$ is uncountable and is covered by the projective agreement sets. Thus one $P_i$ agrees with $F$ at uncountably many points of $L\cap U$, and again

$$
f(C_L)=\pi'(P_iL\cap D').
$$

For an arbitrary remaining center $a\in E$, all lines in its uncountable pencil therefore have this property for some $i$. Applying the same countable-point pencil argument with a lift of $F(a)$ yields the required projective value at $a$. The cover holds everywhere.

# lemma lem:FH-projective-collapse

## statement

Let $F:U\to T$ be injective. Suppose each source chord $L\cap U$ maps into some complete target carrier and that countably many projectivities $P_i\in\operatorname{PGL}(3,\mathbb R)$ cover its graph pointwise in the sense of the previous lemma. Then a single $P$ satisfies

$$
P(U)\subset D',\qquad F(x)=\pi'(Px)\quad(x\in U).
$$

The individual $P_i$ are not required to map $U$ into $D'$.

## proof

Remove duplicates modulo left multiplication by $\Gamma'$. This does not alter the cover: if $P_i=\delta P_j$, then $P_i x\in D'$ if and only if $P_jx\in D'$, and their projected values agree.

For distinct remaining indices define the algebraic coincidence sets

$$
E_{ij\delta}=\{x\in U:P_i x=\delta P_jx\},
\qquad \delta\in\Gamma'.
$$

Each is a finite union of projective lines and points: its elements are the projectivized eigenspaces of the nonscalar matrix $P_i^{-1}\delta P_j$. Let $E$ be their countable union. It is meager, and every $x\in U\setminus E$ has a unique index $i$ for which $F(x)=\pi'(P_i x)$ with $P_ix\in D'$.

Put $B_i=\{x\in U:P_ix\in D',\ F(x)=\pi'(P_ix)\}$. Every line meeting $U$ has uncountable intersection with some $B_i$; call such a line $i$-heavy. Countable carrier intersection shows its assigned target carrier is exactly $C'_{P_iL}$. No regularity of $B_i$ is used.

Fix $x\in U\setminus E$ with unique index $i$. If a line $L$ through $x$ is $j$-heavy for $j\ne i$, then

$$
P_i x\in\delta P_jL
$$

for some deck transformation $\delta$. Thus $L$ contains $P_j^{-1}\delta^{-1}P_ix$, which differs from $x$ by the definition of $E$. For each pair $(j,\delta)$ this permits at most one line. Hence all but countably many lines through $x$ are $i$-heavy.

Suppose $x,y\in U\setminus E$ have different unique indices $i\ne j$. Choose small open intervals $I_x,I_y$ in their pencils, avoiding the line $xy$, such that every pair $(L,M)\in I_x\times I_y$ has its intersection

$$
z(L,M)=L\cap M
$$

in $U$. Such intervals exist by choosing a third point in $U$ not on $xy$ and taking small neighborhoods of the corresponding two lines. The intersection map is a real-analytic diffeomorphism of this parameter rectangle onto an open subset of $U$. Delete the countably many lines in the first interval which are not $i$-heavy and those in the second which are not $j$-heavy.

For each $k$ and $\delta,\epsilon\in\Gamma'$, let $Z_{k\delta\epsilon}$ be the pairs in the original rectangle satisfying

$$
P_kz(L,M)\in\delta P_iL,
\qquad
P_kz(L,M)\in\epsilon P_jM.
$$

These are closed real-algebraic incidence sets relative to the rectangle; homogeneous coordinates, or clearing the nonzero denominators of $z(L,M)$, give their polynomial equations. Each is proper. Indeed, if it contained a nonempty open rectangle, then, for a fixed $L$ in a subinterval and varying $M$, the points $z(L,M)$ would sweep an interval in $L$. The first incidence would imply

$$
P_kL=\delta P_iL
$$

for every $L$ in an open interval of the pencil through $x$. Intersecting two distinct such lines gives $P_kx=\delta P_ix$. By $x\notin E$, this forces $k=i$. Applying the same argument to the second incidence gives $k=j$, a contradiction. A proper polynomial zero set has empty interior, by the analytic identity principle, so each $Z_{k\delta\epsilon}$ is nowhere dense.

Every undeleted pair nevertheless belongs to one of these countably many sets. Its intersection $z$ has some projective value $P_kz\in D'$, and membership of $F(z)$ in the target carriers of its two heavy source lines supplies $\delta,\epsilon$. Thus the original open rectangle would be covered by the countably many nowhere dense sets $Z_{k\delta\epsilon}$ and the countably many deleted vertical and horizontal parameter lines. This contradicts the Baire theorem.

Therefore all points of $U\setminus E$ have the same unique index $i_0$. Write $P=P_{i_0}$. Its values on this dense set lie in $D'$, so $P(U)\subset\overline{D'}$. Since $P(U)$ is open and $\operatorname{int}\overline{D'}=D'$, actually $P(U)\subset D'$.

Finally fix $a\in E$. Except for the countably many lines which occur as line components of $E$, every line through $a$ meets $E$ in only countably many points and hence meets $U\setminus E$ uncountably. Its assigned target carrier is therefore $C'_{PL}$. A lift $z\in D'$ of $F(a)$ must lie in $\delta PL$ for every one of these uncountably many lines, with $\delta$ allowed to depend on the line. If $P^{-1}\delta^{-1}z\ne a$ for every $\delta$, only countably many lines could do so. Hence $z=\delta Pa$ for some $\delta$, giving $F(a)=\pi'(Pa)$. This proves the assertion everywhere.

# lemma lem:FH-global-extension

## statement

Under the setting of the first definition, if one projectivity $P$ satisfies $P(U)\subset D'$ and $F=\pi'P$ on $U$, then $P(D)=D'$, $P\Gamma P^{-1}\subset\Gamma'$, and $f$ is the global hyperbolic isometry descended from $P$.

## proof

Every source line $L$ meeting $U$ has an uncountable interval of agreement with $P$. Thus

$$
f(C_L)=C'_{PL}.
$$

Fix $\gamma\in\Gamma$. The family $\mathcal W_\gamma$ of lines meeting both $U$ and $\gamma^{-1}U$ is nonempty and open. For every $L$ in this family, both $L$ and $\gamma L$ meet $U$ and have the same source carrier. Hence $C'_{PL}=C'_{P\gamma L}$, so

$$
P\gamma L=\delta PL
$$

for some $\delta\in\Gamma'$. For a fixed $\delta$ this equality defines a closed subset of $\mathcal W_\gamma$. These countably many closed sets cover $\mathcal W_\gamma$, so one has interior. The projectivity $P^{-1}\delta^{-1}P\gamma$ therefore fixes an open family of projective lines. A nonscalar matrix cannot do this: in dual coordinates its fixed projective points are the finite union of its proper projectivized eigenspaces. Consequently $P\gamma P^{-1}=\delta\in\Gamma'$.

Choose $x_0\in U$. Cocompactness of $\Gamma$ means its orbit of $x_0$ is at bounded hyperbolic distance from every point of $D$. For each $\xi\in\partial D$, choose points tending to $\xi$ along a geodesic ray and nearby orbit points. This gives distinct $\gamma_n$ with $\gamma_nx_0\to\xi$. Their conjugates $\delta_n=P\gamma_nP^{-1}$ belong to $\Gamma'$ and satisfy

$$
\delta_nPx_0=P\gamma_nx_0\longrightarrow P\xi.
$$

Proper discontinuity forbids an accumulation point of this distinct orbit in $D'$. Since the orbit is in $D'$, we have $P\xi\in\partial D'$. It follows that $P(\partial D)\subset\partial D'$. Two nondegenerate projective conics sharing an arc coincide: substitute a rational parametrization of the first into the quadratic equation of the second and use the polynomial identity principle. Thus $P(\partial D)=\partial D'$. As $Px_0\in D'$, this gives $P(D)=D'$. The Klein distance is defined by cross ratios along chords, so $P$ preserves the hyperbolic metric.

The deck inclusion makes $h(\pi x)=\pi'(Px)$ a well-defined local isometry $h:S\to T$. Its image is open, and is closed by compactness of $S$; hence it is all of connected $T$.

For an arbitrary $p\in S$, choose a lift $a\in D$. There are uncountably many lines through $a$ meeting $U$, and for all of them $f(C_L)=h(C_L)=C'_{PL}$. If $f(p)\ne h(p)$ and $z\in D'$ lifts $f(p)$, then none of the countably many points $P^{-1}\delta^{-1}z$ equals $a$. At most countably many lines through $a$ can pass through one of these points. Choosing a line meeting $U$ outside this list contradicts $f(p)\in C'_{PL}$. Thus $f=h$ everywhere. A bijective local isometry between these surfaces is a global isometry: it is a homeomorphism, local lengths are preserved by it and its local inverse, and taking infima of lengths of curves gives equality of distances.

# theorem thm:FH-comeager-analytic-envelope-rigidity

## statement

Let $S=\Gamma\backslash D$ and $T=\Gamma'\backslash D'$ be closed hyperbolic surfaces. Let $f:S\to T$ be a point bijection which sends the point set of every complete geodesic **onto** the point set of a complete geodesic. Suppose that there are a nonempty convex open disk $U\Subset D$ on which the source covering map is injective, a comeager set $X\subset U$, and countably many real-analytic maps

$$
R_n:V_n\to\mathbb{RP}^2,\qquad V_n\subset U\text{ open},
$$

such that every $x\in X$ belongs to the domain of at least one branch with

$$
R_n(x)\in D',\qquad f(\pi x)=\pi'(R_n(x)).
$$

Then $f$ is a global hyperbolic isometry. No measurability of the branch selection, no rank or injectivity assumption on the analytic branches, and no geodesic-preservation assumption on $f^{-1}$ are required.

In particular this conclusion holds for a countable cover by rational maps, restricted to their open domains of definition, on a comeager subset of one such disk.

## proof

The heavy-branches and straight-restrictions lemmas convert the assumed analytic graph cover on $X$ into a pointwise countable projective graph cover on all of $U$, as proved in the projective-envelope lemma. The projective-collapse lemma turns that cover into a single projectivity agreeing with $f$ throughout $U$ and mapping $U$ into $D'$. The global-extension lemma then proves that $f$ is a global hyperbolic isometry. Rational maps are analytic on their domains of definition, giving the final assertion.


# definition def:JA-setting

## statement

Let $f:S\to T$ be a bijection between closed hyperbolic surfaces, sending every complete source geodesic carrier exactly onto a complete target carrier. Work in Klein disks $D,D'$ with quotient maps $\pi,\pi'$ and countable deck groups $\Gamma,\Gamma'$.

On a nonempty embedded source arc of an actual line $L$, choose an injective lift trace

$$
h:I\longrightarrow M\cap D',\qquad
\pi'h(t)=f(\pi(t,0)),
$$

where $M$ is a fixed actual target line representing $f(C_L)$. After choosing a target affine coordinate with its pole outside $M\cap D'$, regard $h$ as a real-valued injective function. No Baire property is assumed.

A rational function of bidegree at most $(1,1)$ means a function

$$
R(u,v)=
\frac{a uv+b u+c v+d}{a'uv+b'u+c'v+d'},
\tag{JA.1}
$$

on the open set where the displayed denominator is nonzero. Some coefficients may vanish, so this includes functions of only one variable and constants. Identically undefined formulas are discarded.

# lemma lem:arc-local-projectivities

## statement

给定源实际直线 $L$ 的一小段嵌入开弧，可以进一步选择开弧 $J\Subset I\subset L\cap D$、两条实际直线 $N_1,N_2$，以及 $\operatorname{PSL}_2(\mathbb R)$ 中恒等元的一个开邻域 $\mathcal G$，使：

1. $C_L,C_{N_1},C_{N_2}$ 两两不同。
2. 每个 $g\in\mathcal G$ 在 $J$ 上都是四次中心投影的复合，依次经过 $L,N_1,L,N_2,L$。
3. 所有中心和所有被使用的弧均在一个固定的源嵌入 Klein 圆盘中；所有中心均不在相关实际直线上。
4. $g(J)\subset I$。

## proof

在一个很小的嵌入凸圆盘 $B$ 内选取 $x_*\in L$ 和 $p\notin L$。另取 $o_1,o_2\in L\cap B$，使三点 $o_1,o_2,x_*$ 不同。取 $N_j$ 为经过 $o_j$、充分接近 $L$ 的实际直线，但使 $N_j\ne L$。同一载体的提升只有可数条，而每个这样的直线束不可数；故还可以排除所有不希望出现的载体重合。

缩小 $x_*$ 附近的闭弧，使从 $p$ 投影到两个 $N_j$ 的像都在 $B$ 内。两次投影

$$
L\xrightarrow{p}N_j\xrightarrow{q}L
$$

在 $q=p$ 时为恒等映射，并且总是固定 $o_j=L\cap N_j$。当 $q$ 在 $p$ 附近变化时，这些映射恰好覆盖固定 $o_j$ 的射影子群中恒等元的一个邻域。理由如下：$N_j\to L$ 的射影映射是中心投影，当且仅当它把交点 $o_j$ 固定。给定这样一个映射，连接两对相应点所得直线的交点就是中心；在参考映射附近，两条连接线仍不重合，其交点连续地位于 $p$ 附近。因此中心与这个二维稳定子之间有局部连续的双向参数化。

两个不同点的稳定子之积包含整个三维射影群的恒等邻域。可以直接在 $L$ 上把这两个点记作 $0$ 和 $\infty$。接近恒等的映射

$$
g(t)=\frac{at+b}{ct+1}
$$

有分解

$$
g=A\circ B,
\qquad B(t)=\frac{t}{ct+1},
\qquad A(t)=(a-bc)t+b.
$$

其中 $B$ 固定 $0$，$A$ 固定 $\infty$，且两个因子都接近恒等。按这个顺序使用上述两个投影回路，便得到四次投影的实现。最后同时缩小中心参数邻域和源弧 $J\Subset I$；由连续性和紧弧的紧致性，所有中间像仍在 $B$ 内，且最终像在 $I$ 内。

# lemma lem:arc-countable-projective-branches

## statement

设 $h:I\to M$ 是任意单射，满足

$$
\pi'h(t)=f(\pi t),\qquad f(C_L)=C'_M.
$$

对上一引理的每个 $g\in\mathcal G$，存在可数个真正的目标射影变换 $Q_{g,n}$，使

$$
h(gt)\in\{Q_{g,n}h(t):n\in\mathbb N\}
\qquad(t\in J).
$$

此结论不需要 $h$ 或分支选择具有任何可测性。

## proof

先看一个从实际直线 $L_1$ 到 $L_2$ 的中心投影，中心为 $a$，并要求 $C_{L_1}\ne C_{L_2}$。在使用的短弧上以 $t$ 参数化输入点 $u(t)$，输出点为 $v(t)$。两者都是非恒定射影参数。

删除以下可数个坏输入：两个端点之一的投影等于 $\pi a$；两个端点有同一投影；连接实际直线 $a\vee u(t)$ 的载体等于 $C_{L_1}$ 或 $C_{L_2}$。前两类可数，是因为一条实际直线上的覆盖纤维可数，且不同载体只可数相交。最后一类也可数：中心不在输入实际直线上，故不同 $t$ 给出不同的实际连接直线，而一个固定载体只有可数条提升。在本引理的嵌入圆盘实现中，一些端点坏事件根本不会发生；保留这些排除不会影响结论。

固定 $f(\pi a)$ 的一个提升 $A$，以及两个像载体的实际直线代表 $M_1,M_2$。对任何剩余输入，像连接载体有一条经过 $A$ 的提升。它在两个端点的出现分别位于 $\delta M_1$ 和 $\epsilon M_2$，其中 $\delta,\epsilon\in\Gamma'$。

对于任何真正实现该输入的标签，$A$ 不在 $\delta M_1$ 或 $\epsilon M_2$ 上。否则，因端点与中心不相同，像连接直线就等于相应的端点直线，其载体等于 $f(C_{L_i})$；载体映射的单射性会给出已排除的源载体重合。此外 $\delta M_1$ 与 $\epsilon M_2$ 不可能相等，因为两个源载体不同。

所以，在每组可用标签下，像端点之间的关系确实是从 $\delta M_1$ 到 $\epsilon M_2$、中心为 $A$ 的非退化射影对应。将两端用 $\delta^{-1},\epsilon^{-1}$ 识别回固定代表，便得到一个真正的射影映射 $M_1\to M_2$。不可用或退化的标签直接丢弃。所有标签只有可数个。

对四次投影依次应用这个论证。各步的坏参数在原参数中的原像仍可数，因为先前的源投影是射影单射。固定四步的全部 deck 标签，再复合相应的四个目标射影对应，就得到 $M\to M$ 的一个射影变换。只有可数多个这样的四步标签。它们覆盖除了可数个坏输入以外的全部关系 $h(t)\mapsto h(gt)$。对于每个坏输入，另外选一个把这两个具体目标点联系起来的射影变换即可；因此全部输入仍由可数个分支覆盖。

# lemma lem:projection-matrix-linear-center

## statement

Fix two distinct projective lines $K,H$, their projective coordinate frames, and a field $A$ containing the coefficients of these data. The matrix of central projection $\rho_B^{K,H}$ can be represented by a $2\times2$ matrix whose entries are homogeneous linear polynomials over $A$ in the three homogeneous coordinates of the center $B$. It is nonsingular whenever $B\notin K\cup H$.

## proof

Write $h$ for a nonzero row vector defining $H$. Write $E_K$ for the $3\times2$ matrix of the coordinate frame on $K$. Choose a $2\times3$ matrix $L_H$ over $A$ which recovers the coordinates of vectors in $H$ in its chosen frame. Such a left inverse exists by solving a rank-two linear system over $A$.

For a point $u\in K$, the homogeneous vector

$$
w=(hB)u-(hu)B
$$

lies on both $H$ and the connector through $B,u$. Therefore a matrix representing the projection is

$$
L_H\bigl((hB)I-Bh\bigr)E_K.
\tag{MS.1}
$$

Each entry is linear in $B$. When the center avoids both lines, central projection is a projective isomorphism, so this matrix is nonsingular.

# lemma lem:JA-three-lines-and-fixed-centers

## statement

Inside an embedded source Klein disk, affine coordinates can be chosen so that $L=\{y=0\}$ and, for some $\theta$ in an open interval about $2/3$, the following data lie in that disk:

$$
N=\{y=1\},\quad K_+=\{y=\theta\},\quad
K_\times=\{x=0\},\quad
p=(0,\theta),\quad c_+=(0,1),
$$

$$
\alpha=\frac{\theta-1}{\theta},\qquad
c_\times=(\alpha,1).
$$

The four complete carriers represented by $L,N,K_+,K_\times$ can be required to be pairwise distinct. Moreover

$$
\pi p\notin C_L\cup C_N,\qquad
\pi c_+\notin C_L\cup C_{K_+},\qquad
\pi c_\times\notin C_L\cup C_{K_\times}.
\tag{JA.2}
$$

The source trace coordinate interval $I$ can be required to contain neighborhoods of both $0$ and $1$. All subsequent sufficiently small parameter constructions occur in this same embedded disk.

## proof

Start with a point of the given source arc which is not an intersection of $L$ with a distinct deck translate of $L$. Only countably many points are prohibited: there are countably many deck translates, and each distinct actual line meets $L$ at at most one point. Choose this point as the origin and choose a transverse actual line $K_\times$ through it. Its carrier differs from $C_L$, because any distinct lift of $C_L$ through the origin was excluded.

Choose a point $c_+$ on a sufficiently short positive segment of $K_\times$, and let $N$ be the line through it parallel to $L$. The parallel line family contains only countably many deck translates of either $L$ or $K_\times$. Also only countably many points of $K_\times$ project into $C_L$, since these two carriers are distinct. Excluding these countably many choices makes $C_N$ distinct from both other carriers and puts $\pi c_+$ outside $C_L$.

Scale affine coordinates so that the origin is $(0,0)$ and $c_+=(0,1)$. The horizontal unit can independently be chosen small enough that the source coordinates needed near $-1/2$, $0$, and $1$ all lie in the original disk and that the trace interval contains neighborhoods of $0$ and $1$. The convex hull of the finitely many required compact neighborhoods can be kept in the embedded disk by taking the initial vertical and horizontal scales sufficiently small.

Now vary $\theta$ in a sufficiently small open interval about $2/3$. Only countably many $K_+$ are deck translates of any of the three fixed lines, so pairwise carrier distinction excludes countably many values. The point $p$ ranges injectively along $K_\times$; intersections of its carrier with $C_L$ and $C_N$ are countable, excluding countably many more values. The condition $\pi c_+\in C_{K_+}$ means some lift of this fixed point lies on the parallel line $K_+$, again giving only countably many heights.

Finally $c_\times=(\alpha,1)$ varies injectively along $N$, since $\theta\mapsto\alpha$ is nonconstant and injective on the chosen interval. The intersections of $C_N$ with $C_L$ and $C_{K_\times}$ are countable. Exclude their corresponding parameter values. A parameter remains after all these countable exclusions, proving (JA.2). The choices lie in the prescribed compact coordinate neighborhoods throughout, so all the needed local geometric constructions remain in the embedded disk.

# lemma lem:JA-source-arithmetic

## statement

For the preceding fixed data let $\tau_p:L\to N$ be central projection from $p$. In the affine coordinates of the two horizontal lines,

$$
\tau_p(b)=(\alpha b,1).
$$

For addition define

$$
q_+(a)=((1-\theta)a,\theta)\in K_+.
$$

This is the projection of $(a,0)\in L$ to $K_+$ from the fixed center $c_+$. Projection from $N$ back to $L$ through $q_+(a)$ gives the return

$$
b\longmapsto b+a.
\tag{JA.3}
$$

For multiplication define, for $a$ near $1$,

$$
q_\times(a)=\left(0,\frac{a}{a-\alpha}\right)\in K_\times.
$$

This is the projection of $(a,0)$ to $K_\times$ from the fixed center $c_\times$. Projection from $N$ back to $L$ through $q_\times(a)$ gives the return

$$
b\longmapsto ab.
\tag{JA.4}
$$

There is $\epsilon>0$ such that all these projections are genuine and all centers, endpoints, intermediate points, and output points lie in the same embedded disk for the addition rectangle $|a|,|b|<\epsilon$ and the multiplication rectangle $|a-1|,|b|<\epsilon$.

## proof

The formulas follow by intersecting affine lines. Projection from $(0,\theta)$ sends $(b,0)$ to $((\theta-1)b/\theta,1)=(\alpha b,1)$. For a return center $q=(q_x,q_y)$, projection from $(s,1)$ to $L$ gives the coordinate

$$
\frac{q_y}{q_y-1}s-\frac{q_x}{q_y-1}.
$$

Substituting $s=\alpha b$ and the two stated values of $q$ gives (JA.3) and (JA.4), respectively.

Projection from $c_+=(0,1)$ of $(a,0)$ to height $\theta$ gives $((1-\theta)a,\theta)$. Projection from $c_\times=(\alpha,1)$ of $(a,0)$ to the vertical line $x=0$ gives height $a/(a-\alpha)$. Thus the moving center is itself a fixed perspectivity of the source arithmetic parameter in both constructions.

At $a=0$ in addition and $a=1$ in multiplication, the return center is $p$. The source projections are nondegenerate there because $\theta\notin\{0,1\}$ and $\alpha\ne1$. All relevant quantities depend continuously on parameters in neighborhoods of these base values. The endpoints of the zero-parameter constructions and their fixed centers already lie in the embedded disk with positive room. Taking $\epsilon$ sufficiently small therefore proves the final assertion, including $a+b,ab\in I$.

# lemma lem:JA-exceptional-parameters

## statement

For either operation, only countably many parameters $a$ in its indicated interval have

$$
\pi q(a)\in C_L\cup C_N.
\tag{JA.5}
$$

For every other parameter, all three projections in the source arithmetic construction admit genuine target projective branches for every indicated input $b$. No deletion of a set of $b$ depending on $a$ is needed here.

## proof

The moving center parametrizes an actual arc of $K_+$ or $K_\times$ injectively. Its carrier differs from both $C_L$ and $C_N$. Their intersections are countable, and the occurrence fibers on an actual line are countable, proving countability of the prohibited $a$.

For any remaining $a$, the fixed center $p$ and variable center $q(a)$ both lie outside the two whole trace carriers $C_L,C_N$. A connector through either center therefore cannot equal either trace carrier. Likewise the fixed parameter center $c_+$ or $c_\times$ lies outside $C_L$ and the corresponding parameter-center carrier, by (JA.2).

Every pair of adjacent endpoints in the construction is distinct in the source disk: the two return traces are the distinct parallel lines $L,N$, and the parameter projection is evaluated near $a=0$ or $a=1$, where its endpoints lie on different actual lines. After shortening the parameter intervals these pairs remain distinct. Because all these points are in one disk on which $\pi$ is injective, the endpoints cannot coincide downstairs either.

Exact carrier preservation and point injectivity now imply that each target connector is distinct from its two target trace carriers and has distinct endpoints. Lifting it through any fixed lift of its center gives a genuine central projection between suitable deck translates of those trace lines. This holds for every $b$ in the chosen source interval. The only excluded parameters in this argument are the fixed countable sets of $a$ in (JA.5).

# proposition prop:JA-local-binary-rational-arithmetic

## statement

For every exact forward complete-carrier bijection of closed hyperbolic surfaces, a source affine trace coordinate and $\epsilon>0$ can be chosen as above so that there are a fixed countable field $A\subset\mathbb R$ and countable lists of rational functions $R_i,S_j$ of bidegree at most $(1,1)$ with

$$
h(a+b)\in\{R_i(h(a),h(b)):i\}
\quad(|a|,|b|<\epsilon),
\tag{JA.6}
$$

$$
h(ab)\in\{S_j(h(a),h(b)):j\}
\quad(|a-1|,|b|<\epsilon).
\tag{JA.7}
$$

Each asserted equality can be witnessed by a formula defined at the actual pair of arguments whose matrix in the second variable is nonsingular. More precisely, the lists have matrix representatives

$$
M_i(u)=\begin{pmatrix}a_i u+c_i&b_i u+d_i\\a_i' u+c_i'&b_i' u+d_i'\end{pmatrix},
$$

with entries affine linear over $A$, and for every addition pair there is an $i$ with $\det M_i(h(a))\ne0$ and $h(a+b)=M_i(h(a))h(b)$. The multiplication list has the same property. All coefficients belong to $A$. Branch selection may be arbitrary, and no regularity of $h$ is assumed.

## proof

Fix target actual lines representing the four distinct source carriers and fix target lifts of the three fixed centers. Put all their coordinates, projective frames, and all target deck-matrix entries in an initial countable field $A_0$.

Consider first a nonexceptional addition parameter. Put $u=h(a)$ and $v=h(b)$. The parameter projection from $c_+$ to the center line expresses a lift $B$ of $f(\pi q_+(a))$ by one of countably many genuine target projectivities

$$
B=H_k(u),
$$

from the fixed target trace line $M$ to a fixed chosen target lift of the parameter-center carrier. Deck labels are absorbed in the projectivities $H_k$; all coefficients belong to $A_0$. In homogeneous coordinates each $H_k(u)$ is linear in the two homogeneous coordinates of $u$.

Fix a target lift $A_p$ of $f(\pi p)$. Choose an arbitrary lift trace $k_N$ on the intermediate source arc in $N$, with values in the fixed target line $N'$. For each actual input $b$, put $s=\tau_p(b)$. Lift the first image connector through $A_p$ and the second through the chosen center $B$. For some deck labels $\delta,\epsilon,\eta,\zeta$ this gives

$$
k_N(s)=\epsilon^{-1}\rho_{A_p}^{\delta M,\epsilon N'}\delta h(b),
\qquad
\zeta h(a+b)=\rho_B^{\eta N',\zeta M}\eta k_N(s).
$$

All projections in a realizing word are genuine by the exceptional-parameter lemma. Composing gives

$$
h(a+b)=Q_w(B)v,
\qquad
Q_w(B)=\zeta^{-1}\rho_B^{\eta N',\zeta M}T_w,
\qquad
T_w=\eta\epsilon^{-1}\rho_{A_p}^{\delta M,\epsilon N'}\delta,
$$

where $T_w$ is fixed, and $w$ ranges over the countable set of deck words. The preceding exceptional-parameter lemma ensures that here every indicated $b$ has a realizing word with genuine projections. The coordinate fields of these fixed projectivities are contained in $A_0$.

The matrix of projection through a center $B$ has entries linear in its homogeneous coordinates: explicitly it is represented by

$$
L_H\bigl((\ell_H B)I-B\ell_H\bigr)E_K
$$

for fixed source/target line frames $E_K,L_H$ and a row $\ell_H$ defining the target line. This formula was proved in `lem:projection-matrix-linear-center` above. Consequently the entries of $Q_w(H_k(u))$ are linear in the homogeneous coordinates of $u$. Applying this matrix to the homogeneous coordinate vector of $v$ gives two bilinear forms in $u,v$. In affine coordinates their ratio has precisely the form (JA.1), with coefficients in $A_0$.

Enumerate these ratios over $(k,w)$, discarding identically undefined expressions and evaluating only where the denominator is nonzero and the specialized matrix is nonsingular. A realizing geometric word is a composition of genuine central projections, so its matrix is nonsingular. It has a nonzero projective output and gives the finite actual value $h(a+b)$, so at least one valid expression survives for every nonexceptional pair. This proves (JA.6) with the asserted genuine witnesses away from the countable exceptional parameters $a$.

The multiplication construction is identical, using the fixed parameter projection from $c_\times$ to $K_\times$ and the return formula (JA.4). It supplies countably many expressions of the same bidegree for every nonexceptional multiplication parameter and every indicated $b$.

It remains to include the countably many exceptional values of $a$. Apply `lem:arc-local-projectivities` and `lem:arc-countable-projective-branches` on a source input interval about $0$, choosing the point $x_*$ in that construction to be $0$. Shrink $\epsilon$ so that the indicated input interval lies in its $J$ and every translation $b\mapsto a+b$ and scaling $b\mapsto ab$ used here belongs to its source identity neighborhood. This is possible since those transformations tend to the identity as $a\to0$ and $a\to1$, respectively. In the multiplication interval $a$ remains nonzero. For every fixed exceptional parameter the lemma therefore supplies a countable target projective graph cover for its trace conjugacy. The lemma's initial finite-circuit calculation may leave countably many exceptional inputs; fitting one genuine projectivity at each of those individual inputs enlarges the list to a countable cover everywhere. No measurability is needed for these singleton fits.

Add all these countably many fixed-parameter projectivities to the binary lists as functions of $v$ alone. They have bidegree at most $(0,1)$ and can therefore be included in (JA.1). There are countably many exceptional parameters and countably many added matrices for each. Adjoin all their coefficients to $A_0$ to obtain one countable field $A$. The resulting lists prove (JA.6) and (JA.7) on the full stated rectangles.

The same countable coefficient field and the same genuine matrix pencils describe both inputs simultaneously. The algebraic classification below uses the addition relation; the multiplication construction is a further consequence of the same geometry.

# definition def:CP-local-pencils

## statement

Let $I\subset\mathbb R$ be an open interval, let $\varepsilon>0$ satisfy $(-2\varepsilon,2\varepsilon)\subset I$, and let $h:I\to\mathbb R$ be injective. Let $A\subset\mathbb R$ be a fixed countable real-closed field. Suppose there are countably many affine matrix pencils

$$
M_i(U)=U X_i+Y_i,\qquad X_i,Y_i\in\operatorname {Mat}_2(A),
\tag{CP.1}
$$

such that for every $|a|,|t|<\varepsilon$, some index $i$ satisfies

$$
\det M_i(h(a))\ne0,
\qquad h(t+a)=M_i(h(a))\cdot h(t).
\tag{CP.2}
$$

Matrices act on the projective line by genuine projectivities. The finite actual value on the left means that a realizing action has no pole at the actual input. A pencil whose determinant is identically zero can be discarded; no witness in (CP.2) is lost.

Two pencils are identified if they define the same rational map into $\operatorname {PGL}_2$. Thus scalar rational factors do not distinguish pencils. A pencil is called constant precisely when this projective-valued rational map is constant. No regularity of its agreement set is assumed.

Proposition `prop:JA-local-binary-rational-arithmetic` supplies (CP.2): nonexceptional center parameters give genuine witnesses for every input, and the countably many exceptional parameters are covered by adding genuine constant matrix pencils. The distinction between genuine matrices and arbitrary bidegree-$(1,1)$ formulas is necessary for the argument below.

# lemma lem:CP-generic-evaluation

## statement

Suppose $u,v,w\in\mathbb R$ are algebraically independent over $A$, and two rational matrices $R(U,V),S(U,V)$ over $A$ specialize to nonsingular matrices at $(u,v)$. If

$$
R(u,v)\cdot w=S(u,v)\cdot w,
$$

then $R(U,V)=S(U,V)$ as projectivities over $A(U,V)$. Likewise, for algebraically independent $u,w$, equality $R(u)\cdot w=S(u)\cdot w$ implies equality of the rational projective curves $R,S$.

## proof

Represent the input point by $(w,1)$. Equality of the two output points says that the determinant of their two homogeneous output vectors is zero. After clearing denominators, this is a polynomial equation over $A$ in $u,v,w$. Algebraic independence makes it the zero polynomial in independent variables $U,V,W$. Consequently the two projectivities act identically on the generic projective input $W$. Their quotient fixes every input formally and is therefore a scalar matrix. The one-parameter assertion is the identical argument with two independent variables.

# definition def:CP-right-group

## statement

For a nonconstant pencil $M(U)$, choose $s\in A$ with $\det M(s)\ne0$. Its normalized matrix is

$$
M(s)^{-1}M(U)=I+(U-s)C,
\qquad C=M(s)^{-1}X,
\tag{CP.3}
$$

where $X$ is its linear coefficient. The matrix $C$ is nonscalar. Define its right group $H_M$ to be the group of nonsingular projective classes in

$$
\mathbb R I+\mathbb R C.
\tag{CP.4}
$$

This definition is independent of $s$. Indeed, replacing $s$ by another admissible base value multiplies the normalized pencil by the inverse of one member of the same two-dimensional matrix algebra; its projective span and hence its group remain unchanged. It is a one-dimensional abelian group defined over $A$.

# lemma lem:CP-right-groups-in-a-square

## statement

Let $A_1(U),B_1(V)$ be nonconstant affine matrix pencils over $A$. Suppose rational projective curves $C_1(V),D_1(U)$ satisfy

$$
C_1(V)A_1(U)=D_1(U)B_1(V)
\tag{CP.5}
$$

identically. Then $H_{A_1}=H_{B_1}$.

## proof

Choose $s,t\in A$ at which all required matrices are defined and nonsingular, and abbreviate $A_*=A_1(s)$, $B_*=B_1(t)$. Evaluate (CP.5) first at $U=s$ and then at $V=t$, and substitute. After cancellation this gives

$$
[A_*^{-1}A_1(U)]\,[B_*^{-1}B_1(V)]
=[B_*^{-1}B_1(V)]\,[A_*^{-1}A_1(U)]
\tag{CP.6}
$$

as projectivities. The two normalized affine matrices are $I+(U-s)C$ and $I+(V-t)D$, with $C,D$ nonscalar over $A$. Their products in the two orders have equal trace; this trace is not the zero rational function because at $(s,t)$ it equals $2$. Therefore the scalar of proportionality in (CP.6) is $1$, so the matrices commute exactly. Comparing the $(U-s)(V-t)$ coefficients gives $CD=DC$.

The matrices commuting with a nonscalar $2\times2$ matrix $C$ form the two-dimensional space $A I+A C$. For an elementary proof, choose $z\in A^2$ such that $z,Cz$ are independent; a commuting matrix is determined by its value on $z$, and this value can be matched uniquely by a polynomial $pI+qC$. Since $D$ is nonscalar, $A I+A D=A I+A C$. Extending scalars to $\mathbb R$ proves equality of the right groups.

# lemma lem:CP-a-common-generic-base

## statement

There are a number $\delta>0$, a base input $x_0\in(-\delta,\delta)$, a fixed countable set $E\subset V=(-\delta,\delta)$, and one right group $H$ over $A$, with the following properties. For every $t\in V\setminus E$:

1. The realizing rational pencil in

   $$
   h(x_0+t)=B_t(h(t))\cdot h(x_0)
   \tag{CP.7}
   $$

   is unique among the countable list, after identifying equal rational projective curves.
2. This pencil is nonconstant and has right group $H$.

Moreover one may arrange that $h(t)$ is transcendental over one fixed countable field containing $A$ and $h(x_0)$ for all $t\notin E$.

## proof

Take $0<\delta<\varepsilon/10$. All source parameters below have absolute value less than $\delta$, and the translated inputs have absolute value less than $3\delta$. Thus every application of (CP.2) stays strictly inside its parameter and input bounds. All final outputs have absolute source coordinate less than $4\delta<2\varepsilon$, so belong to $I$.

Choose $x_0\in V$ such that $w_0=h(x_0)$ is transcendental over $A$. The forbidden target set is countable, while $h(V)$ is uncountable. Let $\mathcal C$ be the countable set of constant projectivity values among the pencils. For fixed $P\in\mathcal C$, the equation

$$
h(x_0+t)=P\cdot w_0
\tag{CP.8}
$$

has at most one solution $t$, by injectivity of $h$; if its right side is infinity it has none. Thus the set of $t\in V$ at which any constant pencil realizes (CP.7) is countable.

Choose $a_0\in V$ outside that countable set, with $u_0=h(a_0)$ transcendental over $A(w_0)$. Choose a realizing pencil $A_1(U)$ for

$$
h(x_0+a_0)=A_1(u_0)\cdot w_0.
$$

It is nonconstant. Put $H=H_{A_1}$.

Let $E$ be the union of the parameters prohibited by (CP.8) and the parameters $t$ such that $h(t)$ is algebraic over $A(u_0,w_0)$. The latter field and its real algebraic closure are countable, so $E$ is countable. Fix $t\notin E$ and put $v=h(t)$. Choose any realizing pencil $B_1(V)$ at the base input $x_0$. It is nonconstant by the definition of $E$.

Use (CP.2) to complete the actual commuting square for translations by $a_0,t$:

$$
C_1(v)A_1(u_0)\cdot w_0
=h(x_0+a_0+t)
=D_1(u_0)B_1(v)\cdot w_0.
\tag{CP.9}
$$

Every chosen matrix is nonsingular at its actual parameter, by the witness requirement in (CP.2). The three numbers $u_0,v,w_0$ are algebraically independent over $A$. Lemma `lem:CP-generic-evaluation` promotes (CP.9) to the universal identity (CP.5). Lemma `lem:CP-right-groups-in-a-square` then gives $H_{B_1}=H$.

If two pencils realize (CP.7), their equality at the algebraically independent pair $(h(t),w_0)$ makes them equal as rational curves by the one-parameter part of `lem:CP-generic-evaluation`. This proves uniqueness. The last assertion follows directly from the definition of $E$ with the fixed field $A(u_0,w_0)$.

This proof does not select a shared agreement set, take intersections of arbitrary uncountable sets, or use the countable heavy-parameter-section axiom. It uses the genuine joint pencil relations at four actual inputs and algebraic independence of three fixed numerical values.

# lemma lem:CP-common-group-charts

## statement

The group $H$ in the preceding lemma is conjugate over $A$ to exactly one of the following standard types, with the indicated projective parameterization:

$$
K_+(s)=\begin{bmatrix}1&s\\0&1\end{bmatrix},
\quad
K_\times(s)=\begin{bmatrix}s&0\\0&1\end{bmatrix},
\quad
K_\circ(s)=\begin{bmatrix}1&-s\\s&1\end{bmatrix}.
\tag{CP.10}
$$

Their parameters range respectively through $\mathbb R$, $\mathbb R^*$, and $\mathbb {RP}^1$; at infinity the last matrix denotes the class of $\begin{pmatrix}0&-1\\1&0\end{pmatrix}$. Their parameter laws are addition, multiplication, and $(s+t)/(1-st)$, interpreted projectively.

Fix the resulting parameterization $K$ of the actual group $H$, including its fixed conjugating matrix over $A$. For every pencil $B_i$ with right group $H$ there are fixed projectivities $P_i,\varphi_i\in\operatorname {PGL}_2(A)$ such that

$$
B_i(U)=P_i K(\varphi_i(U))
\tag{CP.11}
$$

as rational curves. There are only countably many such pairs.

## proof

Write $H$ as the nonsingular projective classes of $\mathbb R I+\mathbb R C$, with $C$ nonscalar over the real-closed field $A$. Its characteristic polynomial has either a repeated real root, two distinct real roots, or two nonreal conjugate roots. In the first case subtract its scalar part and use a Jordan basis over $A$; in the second use an eigenbasis over $A$; in the third subtract the scalar part and divide by the positive square root in $A$ of the negative discriminant factor, obtaining a matrix squaring to $-I$. A basis $(z,Cz)$ then gives the rotation form. These elementary matrix reductions yield (CP.10).

For a pencil $B_i$, choose $s_i\in A$ nonsingular and put $P_i=B_i(s_i)$. The normalized pencil $P_i^{-1}B_i(U)$ parametrizes the projectivization of the two-dimensional space defining $H$. It is a projective isomorphism in its parameter: its two coefficient matrices are independent, since the pencil is nonconstant. The chosen parameterization $K$ is another projective isomorphism of that same projective line. Their change of parameter is therefore a genuine projectivity $\varphi_i$ over $A$, proving (CP.11).

# lemma lem:CP-separated-product-in-one-group

## statement

Let

$$
B_a(U)=P_aK(p(U)),\qquad B_b(V)=P_bK(q(V)),
$$

where $p,q\in\operatorname {PGL}_2(A)$ and $K$ parametrizes one fixed abelian group $H$ as above. If rational projective curves $C(V),D(U)$ over $A$ satisfy

$$
C(V)B_a(U)=D(U)B_b(V),
\tag{CP.12}
$$

then there is a fixed $P\in\operatorname {PGL}_2(A)$ such that the common product is

$$
P K(p(U))K(q(V)).
\tag{CP.13}
$$

## proof

Substitute the two displayed factorizations in (CP.12). Because the two $K$-values commute, rearranging gives

$$
C(V)P_aK(q(V))^{-1}
=D(U)P_bK(p(U))^{-1}.
$$

The left side depends only on $V$ and the right side only on $U$, so both are constant. Evaluate at an admissible parameter in $A$ to see that the constant $P$ belongs to $\operatorname {PGL}_2(A)$. Substitution proves (CP.13).

# theorem thm:CP-common-group-countable-defect

## statement

Under the hypotheses of `def:CP-local-pencils`, there exist a smaller interval $V$ about zero, a countable exceptional set $E\subset V$, one group $H$ of the three types in (CP.10), and a function

$$
k:V\longrightarrow\mathbb {RP}^1
$$

with the following properties.

1. Every $K(k(t))$ is a genuine element of $H$. The map $k$ has countable fibers, and it is pointwise covered by countably many fixed projective charts of $h$: for every $t$, some fixed $\varphi_i\in\operatorname {PGL}_2(\mathbb R)$ satisfies $k(t)=\varphi_i(h(t))$.
2. For each $a\in V\setminus E$, all but countably many $b$ with $b,a+b\in V$ satisfy

   $$
   K(k(a+b))\in H(A)\,K(k(a))K(k(b)).
   \tag{CP.14}
   $$

3. Every local countable-projective conjugacy relation of $h$ is inherited by $k$: if for a fixed local source projectivity $g$ the values $h(gt)$ are pointwise covered by countably many projectivities of $h(t)$, then the same is true of $k(gt)$ as projectivities of $k(t)$, on the corresponding smaller domain.

The set $H(A)$ in (CP.14) is one fixed countable subgroup, independent of $a,b$. The statement is a common group normalization; it does not assert that any branch selector or $k$ is measurable.

## proof

Take $V,E,x_0,w_0,u_0,H$ from `lem:CP-a-common-generic-base`. For every $t\notin E$, let $B_t$ be its unique realizing rational pencil at $x_0$. Choose once and for all the countable factorizations (CP.11), with one factorization for each distinct rational curve, and define

$$
k(t)=\varphi_t(h(t))
\quad(t\in V\setminus E),
\tag{CP.15}
$$

where $B_t(U)=P_tK(\varphi_t(U))$. This parameter gives a nonsingular group element, because the actual pencil is nonsingular. Define $k$ at each point of $E$ to be the identity parameter of $K$. These countably many assignments can each be realized by a fixed genuine projectivity at the corresponding value of $h$; add those charts to the countable chart list.

For a fixed target parameter $z$, each fixed chart $\varphi_i$ permits at most one input with $\varphi_i(h(t))=z$, by injectivity of $h$. The countable chart cover therefore makes each fiber of $k$ countable, proving assertion 1.

Fix $a\in V\setminus E$ and put $u=h(a)$. Exclude the countably many $b$ such that $b\in E$, $a+b\in E$, or $h(b)$ is algebraic over the countable field $A(u_0,w_0,u)$. Also require $b,a+b\in V$. For every remaining $b$, put $v=h(b)$ and $c=a+b$. The numbers $u,v,w_0$ are algebraically independent over $A$ by the construction of $E$.

The two actual translations by $a,b$ at the base input $x_0$ give a commuting square

$$
C(v)B_a(u)\cdot w_0
=h(x_0+a+b)
=D(u)B_b(v)\cdot w_0
\tag{CP.16}
$$

for some genuine realizing pencils $C,D$ from the original list. All inputs and outputs are within the domains checked in the generic-base lemma: the parameters $a,b,c$ have absolute value less than $\delta$, intermediate inputs less than $2\delta$, and final inputs less than $3\delta$. Lemma `lem:CP-generic-evaluation` makes (CP.16) a universal identity in $U,V$. Apply `lem:CP-separated-product-in-one-group` to conclude that its common matrix is

$$
P K(\varphi_a(U))K(\varphi_b(V)),
\qquad P\in\operatorname {PGL}_2(A).
\tag{CP.17}
$$

There is also a genuine witnessing matrix for the addition of the two parameters themselves. For some index $\ell$,

$$
h(c)=M_\ell(u)\cdot v=:R_\ell(u,v),
\tag{CP.18}
$$

where $R_\ell(U,V)$ is rational over $A$ and is defined at $(u,v)$. The canonical base pencil for $c$ gives

$$
h(x_0+c)
=B_c(R_\ell(u,v))\cdot w_0.
$$

Compare this with (CP.17) at the actual parameters. Algebraic independence of $u,v,w_0$ again applies: after substituting the rational expression (CP.18), both sides act on $w_0$ by rational matrices over $A(U,V)$ and are nonsingular at the actual pair. Therefore they agree as projectivities identically:

$$
P_cK(\varphi_c(R_\ell(U,V)))
=P K(\varphi_a(U))K(\varphi_b(V)).
\tag{CP.19}
$$

It follows that the constant projectivity $P_c^{-1}P$ belongs to $H(A)$. Indeed, after rearranging (CP.19) it belongs to $H$ over the rational function field $A(U,V)$, and it already has coefficients in $A$. The group $H$ is the nonsingular locus in a projective linear space defined over $A$, so the same defining linear equations put this constant in $H(A)$. Equivalently, evaluate (CP.19) at an admissible pair in $A^2$; such pairs exist because all denominators and nonsingularity conditions are nonzero rational functions and $A$ is infinite.

Evaluating at the actual pair and using (CP.15) proves

$$
K(k(c))=P_c^{-1}P\,K(k(a))K(k(b)),
$$

which is (CP.14). The exclusions involved only a countable set of $b$ for each fixed nonexceptional $a$, proving assertion 2.

Finally suppose $h(gt)=N_j h(t)$ is a fixed local source-projectivity relation with countably many possible $N_j$. Choose actual chart indices for $k$ at $t$ and $gt$. Then

$$
k(gt)=\varphi_i N_j\varphi_l^{-1}\cdot k(t)
$$

for some triple of indices. These form a countable list of genuine projectivities, and it covers every input because the charts at the exceptional points were included. This proves assertion 3.

The proof uses only genuine joint pencil witnesses, the commutativity of the source translations, injectivity of $h$, and algebraic independence over a countable field. It does not infer a group law from a freely composed collection of heavy branches. The common matrix identities are all obtained from actual commuting diagrams evaluated at a single generic base point.

# definition def:FM-local-setting

## statement

Let $I$ be an open real interval containing $0$, and let
$h:I\to\mathbb R$ have countable fibers. Define its local additive-defect set by

$$
\mathcal D_h=
\{h(x+y)-h(x)-h(y):x,y,x+y\in I\}.
\tag{FM.1}
$$

A local countable projective-conjugacy condition means the following.
There is a nonempty bounded open interval $J$ with $\overline J\subset I$
and a neighborhood $\mathcal G$ of the identity in
$\operatorname{PGL}_2(\mathbb R)$ such that $g(J)\subset I$ for every
$g\in\mathcal G$, and for every such $g$ there are countably many
genuine projectivities $M_{g,n}$ with

$$
h(gt)\in\{M_{g,n}h(t):n\in\mathbb N\}
\qquad(t\in J).
\tag{FM.2}
$$

No regularity of a selected index is assumed. If (FM.2) initially has
countably many exceptional inputs for each $g$, each exceptional value
can be covered by a separately chosen genuine projectivity, so the
formulation with every input is equivalent for present purposes.

When $I$ is shrunk around $0$, we assume (FM.2) is available on a
nonempty relatively compact interval inside the smaller $I$. Actual
surface trace return relations have this local availability.

# lemma lem:FM-generic-defect-to-full-local-defect

## statement

Let $I$ be an open interval about $0$, let $G$ be an abelian group
written multiplicatively, and let $\alpha:I\to G$ be arbitrary. Suppose
there are a countable subgroup $C\le G$ and a countable set $E\subset I$
such that for every fixed $x\in I\setminus E$,

$$
\alpha(x+y)\alpha(x)^{-1}\alpha(y)^{-1}\in C
\tag{FM.G1}
$$

for all but countably many $y$ for which $y,x+y\in I$.

Then there are a smaller interval $J$ about $0$ and a countable
subgroup $C'\le G$ containing $C$ such that (FM.G1), with $C'$ in
place of $C$, holds for every $x,y,x+y\in J$.

## proof

Let $q:G\to G/C$ be the quotient map and set $\beta=q\alpha$. Choose
a symmetric interval $J=(-r,r)$ with $12J\subset I$.

First, whenever $x,y,x+y\in5J\setminus E$, one has

$$
\beta(x+y)=\beta(x)\beta(y).
\tag{FM.G2}
$$

To prove this, choose $z\in J$ such that the three relations (FM.G1)
at the pairs $(x+y,z)$, $(y,z)$, and $(x,y+z)$ all hold. The three
first coordinates are outside $E$. Each prohibits only countably
many choices of $z$, including after translating the second input of
the third relation. All required inputs lie in $I$ by the choice of
$J$. Thus such a $z$ exists. In the quotient group the relations give

$$
\beta(x+y)\beta(z)=\beta(x+y+z)
=\beta(x)\beta(y+z)
=\beta(x)\beta(y)\beta(z),
$$

and cancellation proves (FM.G2).

For $t\in J$, choose $s\in J$ such that $s,t+s\notin E$ and define

$$
\widetilde\beta(t)=\beta(t+s)\beta(s)^{-1}.
\tag{FM.G3}
$$

This is independent of $s$. In fact the same value is obtained from
any $s\in2J$ with $s,t+s\notin E$. To compare two such bases $s_1,s_2$,
choose $z\in J$ outside the countably many translated forbidden sets
so that $z,t+z,t+s_i+z\notin E$ for $i=1,2$. All arguments below lie
in $5J$. Equation (FM.G2) gives

$$
\beta(t+s_i)\beta(z)
=\beta(t+s_i+z)
=\beta(s_i)\beta(t+z).
$$

Since the group is abelian, division gives the same ratio
$\beta(t+z)\beta(z)^{-1}$ for both bases, proving the assertion.
When $t\notin E$, (FM.G2) also shows
$\widetilde\beta(t)=\beta(t)$.

The map $\widetilde\beta$ is a local homomorphism on $J$. If
$t,u,t+u\in J$, choose $s\in J$ such that
$s,u+s,t+u+s\notin E$. Formula (FM.G3) can be used with base $s$ for
$u$ and $t+u$, and with base $u+s\in2J$ for $t$. Hence

$$
\widetilde\beta(t)\widetilde\beta(u)
=\frac{\beta(t+u+s)}{\beta(u+s)}
 \frac{\beta(u+s)}{\beta(s)}
=\widetilde\beta(t+u).
\tag{FM.G4}
$$

For each $e\in E\cap J$, fix one admissible $s_e$ in (FM.G3), and put

$$
d_e=\alpha(e)\alpha(s_e)\alpha(e+s_e)^{-1}\in G.
$$

Let $C'$ be the subgroup generated by $C$ and these countably many
$d_e$. It is countable. In the further quotient $G/C'$, the original
map $\alpha$ agrees everywhere on $J$ with the image of
$\widetilde\beta$: agreement already held off $E$, and adjoining
$d_e$ removes the discrepancy at every $e\in E\cap J$. The local
homomorphism identity (FM.G4) now proves (FM.G1) modulo $C'$ for every
triple $x,y,x+y\in J$.

This lemma uses neither injectivity nor any measurable selection. In
the arithmetic application, algebraic independence over one fixed
countable field gives its hypothesis: for a fixed transcendental
$h(x)$, only countably many $h(y)$ are algebraically dependent with it,
and countable fibers of $h$ make their source preimages countable.

# lemma lem:FM-countable-defect-additive-injection

## statement

Suppose $\mathcal D_h$ is countable. There are a symmetric open
interval $I_0$ about $0$ contained in $I$, an additive injection
$B:\mathbb R\to\mathbb R$, and a countable set $W_0\subset\mathbb R$
such that

$$
h(t)-B(t)\in W_0\qquad(t\in I_0).
\tag{FM.3}
$$

## proof

Let $W$ be the $\mathbb Q$-linear span of $\mathcal D_h$. It is
countable. Since the defect at $(0,0)$ equals $-h(0)$, the space $W$
contains $h(0)$. Write $\pi:\mathbb R\to\mathbb R/W$ for the quotient
of $\mathbb Q$-vector spaces. The map $k=\pi h$ satisfies the exact
local Cauchy equation

$$
k(x+y)=k(x)+k(y)
$$

whenever all three inputs belong to $I$. Choose $I_0=(-r,r)\subset I$.
For $x\in\mathbb R$, choose a positive integer $n$ with $x/n\in I_0$
and define

$$
\beta(x)=n k(x/n).
\tag{FM.4}
$$

This is independent of $n$. For two admissible integers $m,n$, repeated
local addition along the segments from $0$ to $x/n$ and $x/m$ gives

$$
k(x/n)=m k(x/(mn)),\qquad
k(x/m)=n k(x/(mn)).
$$

For additivity of $\beta$, take one sufficiently large $n$ so that
$x/n,y/n,(x+y)/n$ all belong to $I_0$ and apply the local equation.
Thus $\beta$ is additive, hence $\mathbb Q$-linear, and agrees with
$k$ on $I_0$.

Choose a $\mathbb Q$-linear section of the quotient map $\pi$, using
vector-space bases, and lift $\beta$ to a $\mathbb Q$-linear map
$A:\mathbb R\to\mathbb R$. Then

$$
h(t)-A(t)\in W\qquad(t\in I_0).
$$

The kernel $K=\ker A$ is countable. Indeed,
$K\cap I_0\subset h^{-1}(W)$ is countable because $W$ and every fiber
of $h$ are countable.
Every point of $K$ is a positive-integer multiple of a point of
$K\cap I_0$, so $K$ is a countable union of countable sets.

Choose a $\mathbb Q$-vector-space complement $U$ to $K$. The space $U$
has uncountable dimension, since $\mathbb R$ is uncountable whereas
$K$ is countable. Choose a countably infinite-dimensional subspace
$V\subset U$, and a complement $U_0$ with $U=U_0\oplus V$. Both
$K\oplus V$ and $A(V)$ have countably infinite $\mathbb Q$-dimension.
Choose any $\mathbb Q$-linear isomorphism

$$
L:K\oplus V\longrightarrow A(V).
$$

Define $B$ to equal $A$ on $U_0$ and $L$ on $K\oplus V$. Since
$A(U_0)\cap A(V)=\{0\}$, the map $B$ is injective and additive. Its
difference from $A$ has image inside the countable set $A(V)$.
Consequently (FM.3) holds with $W_0=W+A(V)$, which is countable.

# lemma lem:FM-local-additive-mobius-cover

## statement

Let $B:\mathbb R\to\mathbb R$ be an additive injection and let
$a\ne0$. Suppose there is a nonempty open interval $J$ and countably
many genuine projectivities $M_i$ such that

$$
B(ax)\in\{M_i B(x):i\in\mathbb N\}\qquad(x\in J).
\tag{FM.5}
$$

There is a unique nonzero real scalar $\lambda_a$ for which

$$
x\longmapsto B(ax)-\lambda_a B(x)
$$

has countable range on all of $\mathbb R$.

## proof

The graph

$$
\Gamma_a=\{(B(x),B(ax)):x\in\mathbb R\}
$$

is an uncountable additive subgroup of $\mathbb R^2$. Choose a compact
subinterval $J_0$ in the interior of $J$ and one covering Möbius graph
$C$ that meets the part parametrized by $J_0$ uncountably. Such choices
exist because $J$ is a countable union of compact subintervals and the
cover is countable. Additivity and injectivity of $B$ ensure that
uncountably many source parameters give uncountably many graph points.

For every sufficiently small real $s$, translation by

$$
v_s=(B(s),B(as))
$$

sends these agreement points into the part of $\Gamma_a$ parametrized
by $J$. The translated curve $C+v_s$ is another genuine Möbius graph.
It must equal one of the covering graphs $M_i$: otherwise its
uncountable intersection with $\Gamma_a$ would be covered by countably
many finite intersections of distinct Möbius graphs. Distinct such
graphs have at most two common points, by clearing denominators.

A nonaffine Möbius graph has a unique finite real pole. A translation
preserving this graph first has zero horizontal component, by the pole,
and then zero vertical component. Its translation stabilizer is
trivial. Since the vectors $v_s$ are all distinct, countably many
possible translates cannot accommodate all small $s$ if $C$ is
nonaffine. Therefore

$$
C:\quad y=\lambda_a x+b,\qquad\lambda_a\ne0.
$$

The intercepts of $C+v_s$ are
$b+B(as)-\lambda_a B(s)$. Their set is countable for all sufficiently
small $s$. The function $s\mapsto B(as)-\lambda_a B(s)$ is additive;
every real $s$ is an integer multiple of a sufficiently small one.
Its global range is therefore countable as well.

If two different scalars worked, their difference times $B$ would have
countable range, contradicting injectivity of $B$. This proves
uniqueness. A zero scalar could not work either, because
$B(a\mathbb R)=B(\mathbb R)$ is uncountable.

# lemma lem:FM-local-conjugacy-gives-standard-scalars

## statement

Let $B:\mathbb R\to\mathbb R$ be an additive injection satisfying a
local relation of the form (FM.2) on some nonempty interval $J$ for an
identity neighborhood $\mathcal G$. Then for every real $a$ there is
an additive countable-range map $E_a$ such that

$$
B(ax)=a B(x)+E_a(x)\qquad(x\in\mathbb R).
\tag{FM.6}
$$

In particular, for every real affine source map $x\mapsto ax+b$ with
$a\ne0$, its transported graph on $B(\mathbb R)$ has a countable cover
by genuine affine graphs.

## proof

Fix any real $q$. For $a$ in an interval about $1$, the maps
$g_a(t)=q+a(t-q)$ belong to $\mathcal G$. Since

$$
B(g_a t)=B(at)+B((1-a)q),
$$

the preceding lemma applies to each such $a$, after a fixed vertical
translation of every target projectivity. It gives a scalar
$\lambda(a)$ and a countable-range additive error.

This extends to every real scalar. For sufficiently small $d$, subtract
the formulas for $1+d$ and $1$ to obtain a formula for $d$. For arbitrary
$a$, choose a positive integer $n$ with $a/n$ sufficiently small and
use $B(ax)=n B((a/n)x)$. The scalar part remains unique, because the
image of $B$ is uncountable. Put $\lambda(0)=0$.

The exact identities for scalar multiplication yield

$$
\lambda(a+b)=\lambda(a)+\lambda(b),\qquad
\lambda(ab)=\lambda(a)\lambda(b),\qquad\lambda(1)=1.
$$

For clarity, multiplication does not require $B$ to be surjective.
If $B(ax)=\lambda(a)B(x)+E_a(x)$ and similarly for $b$, then

$$
B(abx)=\lambda(a)\lambda(b)B(x)
+\lambda(a)E_b(x)+E_a(bx).
$$

The last two terms have countable range, so uniqueness gives the
multiplicative identity. Addition is even more direct. Thus $\lambda$
is a unital field endomorphism of $\mathbb R$. It is injective and
preserves positivity because nonzero squares map to nonzero squares.
It preserves order and fixes the rationals. Rational cuts therefore
force $\lambda(a)=a$ for every real $a$, proving (FM.6).

Finally

$$
B(ax+b)=aB(x)+B(b)+E_a(x)
$$

has a countable affine cover with slope $a$.

# lemma lem:FM-local-conjugacy-gives-global-inversion-cover

## statement

Under the assumptions of the preceding lemma, extend $B$ by
$B(\infty)=\infty$ and put $U=B(\mathbb R)$. The map

$$
J_B:U\cup\{\infty\}\longrightarrow U\cup\{\infty\},
\qquad J_B(B(x))=B(1/x),
$$

has a countable graph cover by genuine projectivities of the ambient
real projective line.

## proof

Fix $t_0\in J$ and $u_0\ne0$. For sufficiently small nonzero $\rho$,
let

$$
C_\rho(t)=u_0+\rho(t-t_0),\qquad
D_\rho(v)=t_0-\frac{u_0^2}{\rho}\left(v-\frac1{u_0}\right).
$$

Writing $j(t)=1/t$, direct calculation gives

$$
g_\rho(t)=D_\rho j C_\rho(t)
=t_0+\frac{t-t_0}{1+(\rho/u_0)(t-t_0)}.
\tag{FM.7}
$$

These projectivities converge to the identity in the projective group
as $\rho\to0$. Choose $\rho$ so that $g_\rho\in\mathcal G$ and
$C_\rho(J)$ avoids $0$. The local countable cover for $B(g_\rho t)$,
together with the global countable affine covers for the transported
maps $C_\rho^{-1}$ and $D_\rho^{-1}$, gives a countable projective cover
for $B(jz)$ as a function of $B(z)$ on $z\in C_\rho(J)$. All substituted
branches used at an actual input are genuine and finite whenever the
actual expression is finite.

The intervals $C_\rho(J)$ obtained this way form an open cover of
$\mathbb R\setminus\{0\}$, because each chosen $u_0$ belongs to its
interval. The real line is second countable, so select a countable
subcover. The union of their projective lists is countable. The two
remaining projective inputs $0$ and $\infty$ can be covered by adding
one suitable projectivity for each prescribed value.

# lemma lem:FM-square-polarization-for-an-injection

## statement

Let $B:\mathbb R\to\mathbb R$ be an additive injection. Suppose
(FM.6) holds for every real scalar and $J_B$ has the global countable
projective cover just described. Then

$$
B(x)=c x+E(x)
\qquad(x\in\mathbb R)
\tag{FM.8}
$$

for a nonzero real $c$ and an additive countable-range map $E$.

## proof

Put $U=B(\mathbb R)$, $c_1=B(1)\ne0$, and
$S(B(x))=B(x^2)$. Although $U$ need not equal $\mathbb R$, it is an
uncountable additive subgroup. The identity

$$
x^2=\left(\frac1x-\frac1{x+1}\right)^{-1}-x
\qquad(x\ne0,-1)
$$

gives, for $y=B(x)$,

$$
S(y)=J_B\bigl(J_B(y)-J_B(y+c_1)\bigr)-y.
\tag{FM.9}
$$

Substituting the countable projective cover for each occurrence of
$J_B$ produces countably many real rational functions $R_i$ covering
$S$ on $U$. Discard any rational expression whose relevant denominator
vanishes identically. This discards no actual finite witness in
(FM.9). Reduced rational functions have finitely many poles, and the
two exceptional inputs can be covered by constant rational functions.

For $u=B(a)\in U$ and $y=B(x)\in U$, polarization and (FM.6) give

$$
S(y+u)-S(y)-S(u)=2B(ax)=2ay+2E_a(x).
\tag{FM.10}
$$

After choosing branches for $S(y+u)$ and $S(y)$ and a value in the
countable range of $E_a$, countably many equations of the form

$$
R_i(y+u)-R_j(y)=S(u)+2ay+d
\tag{FM.11}
$$

cover the uncountable set $U$. A nonzero rational function has only
finitely many zeros. Consequently one such equation is a rational
identity, and differentiation gives

$$
R_i'(z+u)-R_j'(z)=2a.
\tag{FM.12}
$$

For a fixed pair $R_i,R_j$, if one is nonpolynomial, only finitely many
real $u$ can make their derivative difference constant. Indeed,
differentiation preserves every finite complex pole of a rational
function, and their nonempty finite pole sets must be translates of
each other. A chosen pole can match only finitely many poles in the
other set. If exactly one function is nonpolynomial no match is
possible. Complex poles, rather than only real ones, are needed here.

If both functions are polynomials and at least one has degree at least
three, there is at most one possible $u$: matching the leading
derivative coefficients first forces equal degree and equal leading
coefficient, and the next coefficient determines $u$. If their degrees
are at most two, write

$$
R_i(z)=p_i z^2+q_i z+r_i.
$$

Then (FM.12) forces $p_i=p_j=p$ and

$$
B^{-1}(u)=a=p u+\frac{q_i-q_j}{2}.
\tag{FM.13}
$$

The exceptional translations supplied by all nonquadratic pairs form
a countable set. Pairs with $p=0$ in (FM.13) account for at most one
input each, because $B^{-1}$ is injective on $U$. Thus $B^{-1}$ on $U$
has a countable genuine affine graph cover, after separately covering
the countably many exceptional inputs. Inverting those affine maps
gives such a cover for $B$ on all of $\mathbb R$.

Finally apply the graph-translation argument of
`lem:FM-local-additive-mobius-cover` with $B$ there replaced by the
identity map in the first coordinate and $B$ in the second coordinate.
More explicitly, the additive group $\{(x,B(x)):x\in\mathbb R\}$ has
a countable Möbius cover. Choose an uncountably heavy covering curve;
all of its translates by group elements equal covering curves, so its
translation orbit is countable. The curve must be affine of some
nonzero slope $c$, and the countable set of translated intercepts is
exactly a translate of the range of $B-c\operatorname{id}$. This
difference is additive, proving (FM.8).

# lemma lem:FM-multiplicative-graph-stabilizer

## statement

Let $G$ be either the positive multiplicative group $\mathbb R_{>0}$
or the unit circle $\mathbb S^1\subset\mathbb C^\times$. Suppose
$H:(\mathbb R,+)\to G$ is a group homomorphism whose restriction to
every nonempty real interval has uncountable image. Let $a$ be a real
number different from $1$ and $-1$.

There is no nonempty source interval $J$ on which

$$
H(ax)\in\{M_i H(x):i\in\mathbb N\}\qquad(x\in J)
\tag{FM.15}
$$

for countably many genuine complex Möbius transformations $M_i$.

## proof

The graph

$$
\Gamma=\{(H(x),H(ax)):x\in\mathbb R\}
$$

is a multiplicative subgroup of $(\mathbb C^\times)^2$. Choose a
covering Möbius graph $C$ with uncountably many graph agreement points
arising from a compact subinterval $J_0$ in the interior of $J$.
Such a choice exists by countability of the cover and uncountability
of the first-coordinate image on $J$.

For each sufficiently small source shift $s$, multiplication of the
two graph coordinates by

$$
v_s=(H(s),H(as))
$$

sends these agreement points into the graph part parametrized by $J$.
The curve $v_s C$ is another genuine complex Möbius graph. Its
uncountable intersection with that graph part forces it to equal one
of the countably many covering curves, since two distinct Möbius
graphs intersect in at most two points. Thus only countably many
different curves $v_s C$ occur.

If a Möbius graph is neither $w=c z$ nor $w=c/z$, it has a zero or a
pole at a finite nonzero point of the complex projective line. A
coordinate multiplication $(z,w)\mapsto(\zeta z,\eta w)$ preserving
the graph must fix that zero or pole, hence $\zeta=1$, and then
$\eta=1$. Its multiplicative stabilizer is trivial. Since the set of
first coordinates $H(s)$ for small $s$ is uncountable, this contradicts
countability of the curves $v_s C$.

Consequently $C$ has the form $w=c z^\varepsilon$, with
$\varepsilon\in\{1,-1\}$ and $c\ne0$. The coefficients of its
translates are

$$
c\,H(as)H(s)^{-\varepsilon}.
$$

They form a countable set for all sufficiently small $s$. The map
$s\mapsto H(as)H(s)^{-\varepsilon}$ is a homomorphism, so its global
range is a countable union of integer powers of this local range and
is countable. But

$$
H(as)H(s)^{-\varepsilon}=H((a-\varepsilon)s).
$$

As $a-\varepsilon\ne0$, its range equals $H(\mathbb R)$, which is
uncountable. This contradiction proves the assertion.

# proposition prop:FM-split-and-compact-defects-excluded

## statement

Identify the unit circle with the real projective line by a fixed
Cayley transformation; rotations of the circle are then genuine real
projectivities in this coordinate. Consider either of the following
two settings for a trace $\eta$ with countable fibers on an interval
$I$ about $0$:

1. $\eta:I\to\mathbb R^\times$, and

   $$
   \left\{\frac{\eta(x+y)}{\eta(x)\eta(y)}:
   x,y,x+y\in I\right\}
   $$

   is countable.
2. $\eta:I\to\mathbb S^1$, with the same countable multiplicative
   defect condition in the circle group.

In either setting, $\eta$ cannot satisfy local countable projective
conjugacy for an identity neighborhood on arbitrarily small source
subarcs, in the sense of (FM.2).

## proof

In the split multiplicative case, first replace $\eta$ by $|\eta|$.
This retains countable fibers and countable multiplicative defect.
The two possible coordinate changes are $z\mapsto z$ and $z\mapsto-z$,
so local countable projective conjugacy is retained. Now
$k=\log|\eta|$ has countable fibers and countable additive defect. By
`lem:FM-countable-defect-additive-injection`, on a smaller interval
there are an additive injection $B:\mathbb R\to\mathbb R$ and a
countable set $D$ such that $k(t)-B(t)\in D$. Thus

$$
|\eta(t)|\in\{e^d e^{B(t)}:d\in D\}.
$$

Put $H(t)=e^{B(t)}$. This is a homomorphism from the additive reals to
$\mathbb R_{>0}$, and it is injective. The countable coordinate
changes between $\eta$ and $H$ are nonzero real scalings, which are
genuine projectivities. Substitution transfers every local countable
projective-conjugacy relation for $\eta$ to one for $H$.

In the circle case, choose a set-theoretic angle section
$\vartheta:\mathbb S^1\to[0,1)$ with
$e^{2\pi i\vartheta(z)}=z$, and put $k=\vartheta\eta$. The map $k$ has
countable fibers. The additive defect of $k$ lies in the inverse image, under
$t\mapsto e^{2\pi i t}$, of the countable multiplicative defect set.
Each inverse fiber is a coset of $\mathbb Z$, so this inverse image is
countable. Apply the same additive-injection normalization to obtain
$k(t)=B(t)+d(t)$ on a smaller interval, with $B$ additive injective and
$d$ taking countably many values. Then

$$
\eta(t)=e^{2\pi i d(t)}H(t),\qquad
H(t)=e^{2\pi i B(t)}.
$$

The coordinate changes are countably many fixed circle rotations and
therefore genuine projectivities. The homomorphism $H$ has countable
fibers, since $B$ is injective and each exponential fiber is countable.
Its image on every nonempty source interval is uncountable.

In either case choose $a$ sufficiently close to $1$ but different from
$1$ and $-1$ so that the source scaling $t\mapsto at$ belongs to the
local identity neighborhood. The transferred local conjugacy condition
is (FM.15), contradicting
`lem:FM-multiplicative-graph-stabilizer`. In the circle case, conjugating
the real target projectivities by the Cayley coordinate gives genuine
complex Möbius transformations, exactly as allowed in that lemma.

These exclusions do not claim that every countable bi-Möbius addition
law already has a countable defect in one common group. They show
that, if such a normalization is obtained, the split and compact
one-dimensional algebraic-group types cannot occur; the additive type
is handled by the final theorem below.

# theorem thm:FM-local-countable-additive-defect-rigidity

## statement

Let $h:I\to\mathbb R$ have countable fibers on an open interval containing $0$.
Assume its local additive-defect set (FM.1) is countable. Assume also
that the local projective-conjugacy condition (FM.2) is available on a
nonempty relatively compact interval inside each sufficiently small
neighborhood of $0$ in $I$.

Then on some open interval $I_0$ about $0$ there are a nonzero scalar
$c$ and a countable set $D\subset\mathbb R$ such that

$$
h(t)\in\{ct+d:d\in D\}\qquad(t\in I_0).
\tag{FM.14}
$$

In particular $h$ has a countable continuous, indeed affine, graph
cover on that interval. No Baire measurability and no surjectivity of
the local trace are assumed.

## proof

Use `lem:FM-countable-defect-additive-injection` to obtain an additive
injection $B$ satisfying (FM.3). Shrink the local return interval and
identity neighborhood so that both $t$ and $gt$ lie in $I_0$. For each
actual equality $h(gt)=M h(t)$, substitute
$h(t)=B(t)+d$ and $h(gt)=B(gt)+e$, with $d,e\in W_0$. Then

$$
B(gt)=\tau_{-e}M\tau_d B(t),
$$

where $\tau_d$ denotes translation by $d$. The countable choices of
$M,d,e$ give the required local countable projective cover for $B$.

The standard-scalar lemma gives (FM.6). The local-to-global inversion
lemma supplies the global inversion cover on $B(\mathbb R)$. The
square-polarization lemma now yields $B=c\operatorname{id}+E$ with
$c\ne0$ and $E$ of countable range. Combining this with (FM.3) proves
(FM.14), with $D=E(\mathbb R)+W_0$.


# proposition prop:GA-projective-arc-cover-to-isometry

## statement

Let $f$ satisfy `def:FH-setting`. Suppose an arbitrary lift trace $h$ on a nonempty embedded source geodesic arc is pointwise covered by countably many genuine projectivities between its source and target projective lines. Then $f$ is a global hyperbolic isometry.

## proof

Let $L$ be the source actual line, let $M$ be the target actual line, and write the graph-covering projectivities as $Q_i:L\to M$. Choose two centers $a,b\in D$ whose quotient points are distinct and both lie outside the entire carrier $C_L$. Choose a small embedded source disk $U$, disjoint from $L$ and from $a\vee b$, so that both central projections

$$
p_a(x)=(a\vee x)\cap L,\qquad p_b(x)=(b\vee x)\cap L
$$

are defined on $U$ and take their values in the source trace arc. Such configurations exist by taking two transverse pencils meeting a small part of the arc and then choosing centers and a disk in the resulting open configuration. The centers can avoid $C_L$: its full inverse image is a countable union of actual lines and is meager. Their quotient points can also be chosen distinct by avoiding a countable covering fiber.

There are only countably many complete source carriers through the distinct points $\pi a,\pi b$. Indeed, a lift of such a carrier through $a$ contains some deck translate of $b$, and each such point determines at most one actual line. Delete all lifts of those carriers from $U$. Their union is a countable union of lines, so the remaining set $X$ is comeager in $U$. For $x\in X$ the source connector carriers $C_{a\vee x},C_{b\vee x}$ are distinct.

Fix target lifts $A_a,A_b$ of $f(\pi a),f(\pi b)$. For an actual $x\in X$, choose projective branches $Q_i,Q_j$ realizing $h(p_a(x)),h(p_b(x))$. The target image connector through $A_a$ has, for a suitable deck label $\delta$, the actual line

$$
A_a\vee\delta Q_i p_a(x).
$$

The other image connector has a lift $A_b\vee\epsilon Q_jp_b(x)$. After applying another target deck transformation $\gamma$, it passes through the same chosen occurrence of $f(\pi x)$ on the first image line. Therefore some lift of $f(\pi x)$ equals

$$
R_{i,j,\delta,\epsilon,\gamma}(x)
=\bigl(A_a\vee\delta Q_i p_a(x)\bigr)
\cap\gamma\bigl(A_b\vee\epsilon Q_jp_b(x)\bigr).
\tag{GA.1}
$$

The target centers lie outside the whole image trace carrier, so the realizing joins are genuine. The source connector carriers are distinct and the carrier map is injective, so the realizing target lines are distinct. Their meet is defined and belongs to $D'$.

There are countably many branch indices and deck labels. Each formula (GA.1) is rational in homogeneous source coordinates: both intermediate line coordinates are linear in $x$, and their intersection is a cross product. Restrict each formula to the open domain where both joins, their distinct-line meet, and membership of the meet in $D'$ hold. These countably many analytic branches cover $f\circ\pi$ on $X$. The analytic envelope theorem `thm:FH-comeager-analytic-envelope-rigidity` applies and proves the proposition.

# theorem thm:bi-geodesic-closed

## statement

设 $S,T$ 为闭、连通、可定向的双曲曲面。若双射 $f:S\to T$ 将每一条完整测地线的点集恰好映到一条完整测地线的点集，则 $f$ 保持双曲距离。这里不预设连续性、光滑性或逆映射的保测地线性质。

相关工作见 *Bi-geodesic mappings between hyperbolic surfaces with boundary*。公开版在此保留数学问题，省略原生成任务的操作说明。

## proof

设 $f:S\to T$ 是题目所指的测地映射：$f$ 为点双射，每条完整源测地线的点集恰好映为一条完整目标测地线的点集。将两个闭曲面写成 `def:FH-setting` 中的 Klein 商模型。这里不额外假设连续性，也不假设逆映射保持测地线。

在一小段嵌入源测地弧上，任意选择目标实际直线中的提升得到单射 $h$。`prop:JA-local-binary-rational-arithmetic` 选择源坐标、一个正数 $\varepsilon$ 和固定可数系数域，使对所有 $|a|,|t|<\varepsilon$，都有一个矩阵元素关于 $h(a)$ 仿射线性的真正射影变换，满足

$$
h(t+a)=M_i(h(a))h(t).
$$

将系数域扩大为其在 $\mathbb R$ 中的实闭包后仍可数。上述关系正是 `def:CP-local-pencils` 的全部假设。另一方面，`lem:arc-local-projectivities` 与 `lem:arc-countable-projective-branches` 给出 $h$ 在任意足够小源子弧上的局部射影共轭清单。

由 `thm:CP-common-group-countable-defect`，在包含 $0$ 的更小区间上，$h$ 经过可数个固定射影坐标变换，产生纤维可数的群参数 $k$。其群类型只有加法、分裂乘法、圆群三种。对每个可数例外集外的第一参数，除可数个第二参数外，群运算误差落在同一个固定可数子群中。局部射影共轭关系仍然成立。

将 `lem:FM-generic-defect-to-full-local-defect` 应用于群值映射 $t\mapsto K(k(t))$，在更小区间上扩大一次可数误差子群，便得到对全部局部输入三元组成立的群误差关系。若群为分裂乘法群，使用其非零实数参数；若为圆群，则采用

$$
\eta(s)=\frac{1+i s}{1-i s},\qquad \eta(\infty)=-1.
$$

直接相乘可见，此固定 Cayley 变换把参数群律 $(s+t)/(1-st)$ 变成单位圆上的乘法，且是射影直线到单位圆的双射。它将所有目标射影公式共轭为复 Möbius 公式。两种群类型均满足 `prop:FM-split-and-compact-defects-excluded` 的假设，故均不可能。

因此群为加法群。此时 $k$ 是实值函数，纤维可数、局部加法误差值集可数，并继承全部局部射影共轭关系。`thm:FM-local-countable-additive-defect-rigidity` 给出非零常数 $c$ 与可数集 $D$，使

$$
k(t)\in\{ct+d:d\in D\}
$$

在一段非空源开弧上处处成立。又因 $k(t)=\varphi_i(h(t))$，其中 $\varphi_i$ 遍历一份固定可数射影坐标清单，故

$$
h(t)\in\{\varphi_i^{-1}(ct+d):i\in\mathbb N,\ d\in D\}.
$$

每个实现实际值的分支均为真正射影变换，且在该实际输入处有定义。这就给出了 $h$ 的可数射影图像覆盖。最后应用 `prop:GA-projective-arc-cover-to-isometry`，得到 $f$ 是全局双曲等距映射，完成原题。
