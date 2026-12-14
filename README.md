# Low-dimensional topology and geometry in Lean

**English** · [简体中文](README.zh-CN.md)

[Lean v4.36.0](lean-toolchain) · [Mathlib v4.36.0](lakefile.toml) · [Library](LowDimensionalTopology.lean) · [License](LICENSE) · [Third-party credits](THIRD_PARTY_NOTICES.md)

<!-- reference-acknowledgment:start -->
## The Geometry of Discrete Groups

The formalization of [Alan F. Beardon's book](https://doi.org/10.1007/978-1-4612-1146-4) covers **all 838 items in the selected main text** across eleven chapters. The project supplies 835 items and uses existing library results for three. The count includes definitions and selected unnumbered results. It excludes exercises and notes on topics beyond the book's scope.
<!-- reference-acknowledgment:end -->

- **Möbius transformations and hyperbolic geometry.** The library defines inversions, cross-ratios and the action of Möbius transformations on the ideal boundary. It relates the [models of hyperbolic space](LowDimensionalTopology/Geometry/Hyperbolic/ModelMaps/) and develops geodesics, distance and area in these models.
- **Discrete groups.** The formalization treats elementary groups, [limit sets](LowDimensionalTopology/Geometry/DiscreteGroups/LimitSet/) and discontinuous actions. It proves [Jørgensen's inequality and its sharpness](LowDimensionalTopology/Geometry/DiscreteGroups/Jorgensen/JorgensenInequality.lean).
- **Fuchsian groups.** The library constructs [Dirichlet domains](LowDimensionalTopology/Geometry/Fuchsian/Dirichlet/) and proves a [Poincaré polygon theorem](LowDimensionalTopology/Geometry/Fuchsian/FundamentalDomain/RawVertexChartRecovery.lean) with explicit conditions on vertex cycles, side pairings and the developing map. It derives the [finite-area formula](LowDimensionalTopology/Geometry/Fuchsian/Signature/Area/OriginalActualSignatureArea.lean) from the genus, cusps and elliptic orders of the quotient.

The [signature realization theorem](LowDimensionalTopology/Geometry/Fuchsian/Signature/Realization/Existence.lean) also answers the converse existence question. A signature with genus $g$, elliptic orders $m_i\ge 2$, $s$ parabolic ends and $t$ hyperbolic boundary ends occurs for a finitely generated non-elementary Fuchsian group exactly when

$$
2g-2+s+t+\sum_i\left(1-\frac{1}{m_i}\right)>0.
$$

## An Introduction to Teichmüller Spaces

The formalization follows the main text of Y. Imayoshi and M. Taniguchi's book, primarily for closed surfaces of genus $g\ge 2$. Of **224 numbered items** in scope, 181 have proofs in this project, 25 use existing results, 12 are definitions and **6 remain to be proved**. The comparison with Kodaira–Spencer deformation theory is outside this scope.

| Topic | Formalized definitions and results |
| --- | --- |
| Marked surfaces | The [marked-surface and Fricke models](LowDimensionalTopology/Geometry/Teichmuller/OriginalMarkedModelsProved.lean) give homeomorphic spaces. The construction uses uniformization and normalized Fuchsian groups. |
| Lengths and twists | The library constructs hyperbolic pairs of pants and treats [pants decompositions of finite-type surfaces](LowDimensionalTopology/Geometry/Surfaces/Hyperbolic/OriginalFiniteTypePantsProved.lean). On closed surfaces, [Fenchel–Nielsen coordinates](LowDimensionalTopology/Geometry/Teichmuller/OriginalFNFullCoordinates.lean) give a homeomorphism onto $(0,\infty)^{3g-3}\times\mathbb R^{3g-3}$. |
| Quasiconformal maps | The [measurable Riemann mapping theorem](LowDimensionalTopology/Geometry/Quasiconformal/MeasurableRiemannMapping.lean) and [Teichmüller's existence and uniqueness theorem](LowDimensionalTopology/Geometry/Teichmuller/NormalizedTeichmullerMaps.lean) lead to a parametrization by the [open $L^1$ unit ball of holomorphic quadratic differentials](LowDimensionalTopology/Geometry/Teichmuller/TeichmullerL1Parameters.lean). The [Teichmüller metric is complete](LowDimensionalTopology/Geometry/Teichmuller/GeneralQCCompleteness.lean). |
| Complex geometry | The Bers embedding gives Teichmüller space a complex structure of dimension $3g-3$. The library proves that it is [Stein](LowDimensionalTopology/Geometry/Teichmuller/TeichmullerGammaSteinProof.lean) and that [moduli space is a normal complex analytic space](LowDimensionalTopology/Geometry/Teichmuller/OriginalModuliNormalAnalyticProof.lean). |
| Mapping classes | The proofs include [Mumford compactness](LowDimensionalTopology/Geometry/Teichmuller/CompactGenusMumfordCompactnessProof.lean) and the [Nielsen–Thurston classification](LowDimensionalTopology/Geometry/Teichmuller/OriginalNielsenThurstonProved.lean) for closed surfaces. |
| Weil–Petersson geometry | The Weil–Petersson metric is [smooth](LowDimensionalTopology/Geometry/Teichmuller/WeilPeterssonLocalCoefficientSmoothnessProof.lean#L104), [Kähler](LowDimensionalTopology/Geometry/Teichmuller/CanonicalHarmonicBookKahler.lean#L47) and [invariant under the mapping class group](LowDimensionalTopology/Geometry/Teichmuller/WeilPeterssonModularInvariance.lean#L164). The [curvature theorem](LowDimensionalTopology/Geometry/Teichmuller/OriginalWPSecondVariationOfFiniteKahler.lean#L47) gives strictly negative scalar curvature at every point. In every nonzero tangent direction, both the Ricci curvature and the holomorphic sectional curvature are strictly negative. In the book's conventions, [Wolpert's formula](LowDimensionalTopology/Geometry/Teichmuller/OriginalFNBookWolpertProof.lean) reads $\omega_{\mathrm{WP}}=\sum_j d\tau_j\wedge d\ell_j$. |

### What remains to be proved in Lean

For closed surfaces of genus $g\ge 2$, **seven statements** still need proofs. Six are numbered results. Item 2 is a supporting identification. Each link opens the precise Lean statement.

1. [The sphere of projective intersection spectra](LowDimensionalTopology/Unproved/Surfaces/ProjectiveIntersectionClosureSphere.lean#L26). The closure of the projective intersection spectra of essential simple closed curves is homeomorphic to $S^{6g-7}$. Compactness is already proved.
2. [Measured foliations and intersection numbers](LowDimensionalTopology/Unproved/Surfaces/MeasuredFoliationIntersectionGeometry.lean#L28). Taking the infimum of transverse measure in each curve class should identify nondegenerate measured foliations up to isotopy and Whitehead moves with the nonzero points in the closure of the weighted simple-curve intersection spectra.
3. [Pants coordinates for length spectra](LowDimensionalTopology/Unproved/Teichmuller/NativePantsIntersectionChart.lean#L37). For a fixed pants decomposition, marked length spectra should be homeomorphic to the part of the intersection cone where every cuff coordinate is positive. The map must preserve cuff coordinates and bound the error for each other curve uniformly when cuff lengths stay bounded away from zero. The remaining step is to show that every new point in the projective length-spectrum closure is a limit of projective intersection spectra.
4. [Thurston's closed-ball theorem](LowDimensionalTopology/Unproved/Teichmuller/NativeThurstonClosedBall.lean#L33). The closure of the projective marked length spectra is homeomorphic to a closed ball of dimension $6g-6$, with Teichmüller space as its interior and the sphere in item 1 as its boundary.
5. [Biholomorphic automorphisms](LowDimensionalTopology/Unproved/Teichmuller/RoydenModularAutomorphisms.lean#L30). Every biholomorphic automorphism of Teichmüller space comes from a mapping class. The action has trivial kernel for $g>2$ and a kernel of order two for $g=2$.
6. [Kobayashi and Teichmüller distances](LowDimensionalTopology/Unproved/Teichmuller/RoydenKobayashiEquality.lean#L29). The two distances coincide. With the library's normalization, $d_T/3\le d_K\le d_T$ is proved. The missing inequality is $d_T\le d_K$.
7. [Rigidity of quadratic differentials](LowDimensionalTopology/Unproved/Teichmuller/RoydenQuadraticL1Rigidity.lean#L25). Every complex-linear $L^1$ isometric isomorphism between the spaces of holomorphic quadratic differentials on two surfaces of the same genus has the form $q\mapsto c\,h^*q$, where $h$ is a biholomorphism and $|c|=1$.

Results that use any of these statements take them as explicit hypotheses. [Unproved](LowDimensionalTopology/Unproved/) also contains two older formulations for comparison. Both corrected versions have proofs.

## Geodesic maps between closed hyperbolic surfaces

Let $S$ and $T$ be closed, connected, orientable hyperbolic surfaces. If a bijection $f:S\to T$ maps the point set of every complete geodesic onto the point set of a complete geodesic, then **$f$ is an isometry**. Geodesics may self-intersect or fail to close. The proof assumes neither continuity of $f$ nor geodesic preservation by its inverse.

The [English](docs/geodesic-rigidity/main-20261211.tex) and [Chinese versions](docs/geodesic-rigidity/main-zh-20261211.tex) of the paper give the argument used in the [active Lean proof](LowDimensionalTopology/Geometry/GeodesicRigidity/December2026/Main.lean). The [earlier proof](docs/geodesic-rigidity/main-zh.tex) is also formalized. The old main theorem and corollary remain in comments. Lean compiles only the December versions of these two declarations. The [proof guide](docs/geodesic-rigidity/PROGRESS.md) relates both arguments to the Lean sources.
