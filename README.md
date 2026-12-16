# Low-dimensional topology and geometry in Lean

**English** · [简体中文](README.zh-CN.md) · [Lean library](LowDimensionalTopology.lean) · [License](LICENSE) · [Credits](THIRD_PARTY_NOTICES.md)

This library develops the geometry of discrete groups, Teichmüller theory and rigidity of geodesic maps. It includes formalizations of two books and two papers. The links below lead to the Lean statements and proofs.

[Lean v4.36.0](lean-toolchain) · [Mathlib v4.36.0](lakefile.toml) · [Pinned dependencies](lake-manifest.json)

<!-- reference-acknowledgment:start -->
## The Geometry of Discrete Groups

The formalization of [Alan F. Beardon's book](https://doi.org/10.1007/978-1-4612-1146-4) covers **all 838 selected items** in the main text of the eleven chapters. The library supplies 835 items and reuses existing results for three. These counts include definitions and selected unnumbered results, but exclude exercises and notes on topics beyond the scope of the book.
<!-- reference-acknowledgment:end -->

- **Hyperbolic geometry.** The library defines inversions, cross-ratios and Möbius transformations, relates the [models of hyperbolic space](LowDimensionalTopology/Geometry/Hyperbolic/ModelMaps/) and develops geodesics, distance, area and the action on the ideal boundary.
- **Discrete groups.** The formalization treats elementary groups, [limit sets](LowDimensionalTopology/Geometry/DiscreteGroups/LimitSet/) and discontinuous actions. It proves [Jørgensen's inequality and the sharpness of its constant](LowDimensionalTopology/Geometry/DiscreteGroups/Jorgensen/JorgensenInequality.lean).
- **Fuchsian groups.** The library constructs [Dirichlet domains](LowDimensionalTopology/Geometry/Fuchsian/Dirichlet/), proves a [Poincaré polygon theorem](LowDimensionalTopology/Geometry/Fuchsian/FundamentalDomain/RawVertexChartRecovery.lean) with explicit hypotheses on side pairings, vertex cycles and the developing map, and derives the [finite-area formula](LowDimensionalTopology/Geometry/Fuchsian/Signature/Area/OriginalActualSignatureArea.lean) from the quotient signature.

The [signature realization theorem](LowDimensionalTopology/Geometry/Fuchsian/Signature/Realization/Existence.lean) answers the converse question. A signature of genus $g$ with elliptic orders $m_i\ge 2$, $s$ parabolic ends and $t$ hyperbolic boundary ends occurs for a finitely generated non-elementary Fuchsian group exactly when

$$
2g-2+s+t+\sum_i\left(1-\frac{1}{m_i}\right)>0.
$$

## An Introduction to Teichmüller Spaces

The formalization follows the main text of the book by Y. Imayoshi and M. Taniguchi, principally for closed surfaces of genus $g\ge 2$. Among **224 numbered items**, 181 have proofs in this library, 25 use existing results, 12 are definitions and **six remain open in Lean**. Section 7.2.4 on Kodaira–Spencer deformation theory is outside the scope of this formalization.

### Main definitions and theorems

| Topic | Results |
| --- | --- |
| Markings and coordinates | The [comparison maps between six models](LowDimensionalTopology/Geometry/Teichmuller/OriginalMarkedModelsProved.lean#L99) identify descriptions by marked surfaces, quasiconformal maps and Fuchsian groups. For a positively oriented canonical cut, the library [constructs the normalized models](LowDimensionalTopology/Geometry/Teichmuller/OriginalOrientedCanonicalModelsAvailable.lean#L27). |
| Lengths and twists | A [finite family of disjoint interior geodesics](LowDimensionalTopology/Geometry/Surfaces/Hyperbolic/OriginalPrescribedPantsConstruction.lean#L59) extends to a pants decomposition in the finite-type setting. On closed surfaces, [Fenchel–Nielsen coordinates](LowDimensionalTopology/Geometry/Teichmuller/OriginalFNFullCoordinates.lean#L36) give a homeomorphism onto $(0,\infty)^{3g-3}\times\mathbb R^{3g-3}$. |
| Quasiconformal maps | The [measurable Riemann mapping theorem](LowDimensionalTopology/Geometry/Quasiconformal/MeasurableRiemannMapping.lean) and [Teichmüller's existence and uniqueness theorem](LowDimensionalTopology/Geometry/Teichmuller/NormalizedTeichmullerMaps.lean#L131) lead to a parametrization by the [open $L^1$ unit ball of holomorphic quadratic differentials](LowDimensionalTopology/Geometry/Teichmuller/TeichmullerL1Parameters.lean#L116). The [Teichmüller metric is complete](LowDimensionalTopology/Geometry/Teichmuller/GeneralQCCompleteness.lean#L131). |
| Complex geometry | The Bers embedding gives a complex structure of dimension $3g-3$. Teichmüller space is [Stein](LowDimensionalTopology/Geometry/Teichmuller/TeichmullerGammaSteinProof.lean#L81), and [moduli space is a normal complex analytic space](LowDimensionalTopology/Geometry/Teichmuller/OriginalModuliNormalAnalyticProof.lean#L28). |
| Mapping classes | The library proves [Mumford compactness](LowDimensionalTopology/Geometry/Teichmuller/CompactGenusMumfordCompactnessProof.lean#L93) and the [Nielsen–Thurston classification](LowDimensionalTopology/Geometry/Teichmuller/OriginalNielsenThurstonProved.lean) for closed surfaces. |

**Weil–Petersson geometry.** The metric is [smooth](LowDimensionalTopology/Geometry/Teichmuller/WeilPeterssonLocalCoefficientSmoothnessProof.lean#L102), [Kähler](LowDimensionalTopology/Geometry/Teichmuller/WeilPeterssonBookKahler.lean#L86) and [invariant under the mapping class group](LowDimensionalTopology/Geometry/Teichmuller/WeilPeterssonModularInvariance.lean#L159). The [curvature theorem](LowDimensionalTopology/Geometry/Teichmuller/WeilPeterssonBookCurvatureSigns.lean#L188) gives strictly negative scalar curvature at every point. For every nonzero tangent vector, both the directional Ricci curvature and the holomorphic sectional curvature are strictly negative. With the book's conventions, [Wolpert's formula](LowDimensionalTopology/Geometry/Teichmuller/OriginalFNBookWolpertProof.lean#L66) expresses the symplectic form in length and twist coordinates as

$$
\omega_{\mathrm{WP}}=\sum_{j=1}^{3g-3} d\tau_j\wedge d\ell_j.
$$

### Seven statements still to be proved

Six of the following are numbered results. The identification in item 2 is a supporting statement. Each link gives the precise proposition.

1. [The projective intersection sphere](LowDimensionalTopology/Unproved/Surfaces/ProjectiveIntersectionClosureSphere.lean#L26). The closure of the projective intersection spectra of essential simple closed curves should be homeomorphic to $S^{6g-7}$. Compactness is proved.
2. [Measured foliations](LowDimensionalTopology/Unproved/Surfaces/MeasuredFoliationIntersectionGeometry.lean#L28). Taking the infimum of transverse measure in each curve class should identify nondegenerate measured foliations up to isotopy and Whitehead moves with the nonzero points in the closure of weighted simple-curve intersection spectra.
3. [Pants coordinates for length spectra](LowDimensionalTopology/Unproved/Teichmuller/NativePantsIntersectionChart.lean#L37). The desired chart identifies marked length spectra with the region of the intersection cone where all cuff coordinates are positive, preserving cuff lengths and controlling errors on other curves. It remains to show that every new projective length spectrum is a limit of projective intersection spectra. This [reduces to spectra with discrete values](LowDimensionalTopology/Geometry/Teichmuller/PantsDiscreteRemainderCriterion.lean).
4. [Thurston's closed-ball theorem](LowDimensionalTopology/Unproved/Teichmuller/NativeThurstonClosedBall.lean#L33). The compactification by projective marked length spectra should be a closed $(6g-6)$-ball with Teichmüller space as its interior and the sphere in item 1 as its boundary.
5. [Biholomorphic automorphisms](LowDimensionalTopology/Unproved/Teichmuller/RoydenModularAutomorphisms.lean#L30). Every biholomorphic automorphism of Teichmüller space should come from a mapping class. The action should be faithful for $g>2$ and have kernel of order two for $g=2$.
6. [Kobayashi and Teichmüller distances](LowDimensionalTopology/Unproved/Teichmuller/RoydenKobayashiEquality.lean#L29). The aim is $d_K=d_T$. The library proves $d_T/3\le d_K\le d_T$. The sharp lower bound is missing.
7. [Rigidity of quadratic differentials](LowDimensionalTopology/Unproved/Teichmuller/RoydenQuadraticL1Rigidity.lean#L25). Every complex-linear $L^1$ isometric isomorphism between the spaces of holomorphic quadratic differentials on two surfaces of the same genus should have the form $q\mapsto c\,h^*q$, with $h$ biholomorphic and $|c|=1$.

Results that use an unproved statement take it as an explicit hypothesis. [Unproved](LowDimensionalTopology/Unproved/README.md) also retains two earlier formulations for comparison. Their corrected versions have proofs. The literature inputs for the paper on Weil–Petersson geometry are listed separately below.

## Geodesic maps between closed hyperbolic surfaces

Let $S,T$ be closed, connected, orientable hyperbolic surfaces. Suppose a bijection $f:S\to T$ maps the point set of every complete geodesic onto the point set of a complete geodesic. Then **$f$ is an isometry**. The geodesics may self-intersect or fail to close. The proof assumes neither continuity of $f$ nor preservation of geodesics by its inverse.

The [English paper](docs/geodesic-rigidity/main-20261211.tex) and [Chinese version](docs/geodesic-rigidity/main-zh-20261211.tex) give the argument in the [active Lean proof](LowDimensionalTopology/Geometry/GeodesicRigidity/December2026/Main.lean#L18). The [earlier proof](docs/geodesic-rigidity/main-zh.tex) was also formalized. Its main theorem and corollary are preserved in comments, so Lean compiles these declarations only once. The [proof guide](docs/geodesic-rigidity/PROGRESS.md) relates the two arguments to the source files.

## Geodesic mappings of Kähler manifolds

[Paper](docs/geodesic-rigidity-WP/main-20261215.tex) · [Proof guide](docs/geodesic-rigidity-WP/PROGRESS.md) · [External hypotheses](docs/geodesic-rigidity-WP/unproved.json)

**[Theorem A](LowDimensionalTopology/Geometry/GeodesicRigidityWP/Kahler/MainTheorem.lean#L44) is proved in Lean.** Let $(M,g_1)$ be a connected Kähler manifold of real dimension greater than two with strictly negative real sectional curvature. If a diffeomorphism $F$ to a Riemannian manifold $(N,g_2)$ locally carries nonconstant geodesics to geodesics up to reparametrization, then $F^*g_2=cg_1$ for a single constant $c>0$. Neither metric needs to be complete.

**[Theorem B](LowDimensionalTopology/Geometry/GeodesicRigidityWP/MainTheorem.lean#L44) is conditional on five results from the literature.** For two surfaces with labelled punctures satisfying $3g_i+n_i\ge 5$, such a diffeomorphism between their Weil–Petersson spaces forces $(g_1,n_1)=(g_2,n_2)$ and $F^*G_2=G_1$. The five inputs concern [connectedness and dimension](LowDimensionalTopology/Unproved/GeodesicRigidityWP/FiniteType.lean#L25), [Kähler geometry and negative real sectional curvature](LowDimensionalTopology/Unproved/GeodesicRigidityWP/Curvature.lean#L24), [strata of the metric completion](LowDimensionalTopology/Unproved/GeodesicRigidityWP/Completion.lean#L36), [orbifold pullbacks](LowDimensionalTopology/Unproved/GeodesicRigidityWP/Orbifold.lean#L46) and [Farey distances](LowDimensionalTopology/Unproved/GeodesicRigidityWP/FiniteType.lean#L31). The stratum description of the Weil–Petersson metric completion is an additional input beyond the book’s closed-surface theory.

**The two surfaces of complexity one.** From the covering data, Lean derives [the factor of two](LowDimensionalTopology/Geometry/GeodesicRigidityWP/Models.lean#L33) between the metrics of the once-punctured torus and the four-punctured sphere, $F_0^*G_{0,4}=2G_{1,1}$. The [metric argument](LowDimensionalTopology/Geometry/GeodesicRigidityWP/MetricRigidity.lean#L50) uses these two types of strata to recover the scale and surface type. A sixth input, Weng's curvature bound, is used only for the [separate comparison of scalar-curvature suprema](LowDimensionalTopology/Geometry/GeodesicRigidityWP/ScalarSupremum.lean#L97).
