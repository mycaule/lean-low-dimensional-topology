module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeCommonMonotoneArc
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticSegmentUniqueMinimum

/-!
# Native quadratic consumers of the common-arc theorem

The proved common monotone arc supplies the former arc-factorization premise.
The original paths, length infima, clocks and all remaining geometric and
smooth-normalization inputs are retained.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology ENNReal NNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC LowDimensionalTopology.Unproved.Teichmuller

/-- The two finite original paths with interval fibers and the same trace have equal weighted lengths. -/
theorem native_finite_sameTrace_length_eq
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (α β : Path a b), a ≠ b →
        phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) α < ⊤ →
        phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) β < ⊤ →
        NativePathHasIntervalFibers α → NativePathHasIntervalFibers β →
        Set.range α = Set.range β →
        phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) α =
          phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) β := by
  exact native_finite_sameTrace_length_eq_of_common_arc nativeCommonMonotoneArc R q
    (Γ := Γ) (p := p)

/-- The original source-smooth paths have equal weighted lengths on the same nonbacktracking trace. -/
theorem native_sameTrace_length_eq
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (_hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (α β : Path a b), a ≠ b →
        HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface α →
        HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface β →
        NativePathHasIntervalFibers α → NativePathHasIntervalFibers β →
        Set.range α = Set.range β →
        phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) α =
          phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) β := by
  exact native_sameTrace_length_eq_of_common_arc nativeCommonMonotoneArc R q _hq
    (Γ := Γ) (p := p)

/-- The corrected native local/global equivalence uses the explicit normalization, smooth cofinality and finite geometry. -/
theorem native_sourceSmooth_isPhiGeodesic_iff_globalMinimizer_of_normalization
    (happrox : NativeQuadraticSmoothCofinality)
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (g : ℕ) (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X}
    (hregular : QuadraticGeodesicSourceSmoothTrace R q hq (Γ := Γ) (p := p))
    (hbigon : QuadraticGeodesicBigonExtraction R q hq (Γ := Γ) (p := p))
    (hextract : QuadraticGeodesicFinitePolygonExtraction R q hq (Γ := Γ) (p := p))
    (hangle : QuadraticGeodesicLocalAngleBound R q hq (Γ := Γ) (p := p)) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (L : Path a b),
        HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface L →
        (IsNativeQuadraticLocalGeodesic (qH : UpperHalfPlane → ℂ → ℂ) L ↔
          IsGlobalQuadraticMinimizer upperHalfNativeSurface qH L ∧
            NativeQuadraticPathClock L) := by
  exact native_sourceSmooth_isPhiGeodesic_iff_globalMinimizer nativeCommonMonotoneArc happrox
    R g hg hgenus q hq hregular hbigon hextract hangle

/-- The normalized source-smooth minimum has the unique native local-geodesic range under the remaining explicit inputs. -/
theorem native_sourceSmooth_lifted_geodesic_exists_unique_minimum_of_normalization
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (g : ℕ) (_hg : 2 ≤ g) (_hgenus : R.HasGenus g)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X}
    (hregular : QuadraticGeodesicSourceSmoothTrace R q hq (Γ := Γ) (p := p))
    (hbigon : QuadraticGeodesicBigonExtraction R q hq (Γ := Γ) (p := p))
    (_hextract : QuadraticGeodesicFinitePolygonExtraction R q hq (Γ := Γ) (p := p))
    (hangle : QuadraticGeodesicLocalAngleBound R q hq (Γ := Γ) (p := p)) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ a b : UpperHalfPlane, a ≠ b → ∃ δ : Path a b,
        IsNativeQuadraticLocalGeodesic (qH : UpperHalfPlane → ℂ → ℂ) δ ∧
        IsGlobalQuadraticMinimizer upperHalfNativeSurface qH δ ∧
        ∀ η : Path a b, IsNativeQuadraticLocalGeodesic (qH : UpperHalfPlane → ℂ → ℂ) η →
          Set.range δ = Set.range η := by
  exact native_sourceSmooth_lifted_geodesic_exists_unique_minimum nativeCommonMonotoneArc
    R g _hg _hgenus q hq hregular hbigon _hextract hangle

/-- The supplied smooth quadratic segment has the unique minimizing range under the remaining normalization and geometric inputs. -/
theorem native_sourceSmooth_segment_uniqueGlobalMinimizer_of_normalization
    (happrox : NativeQuadraticSmoothCofinality)
    (hordinary : NativeQuadraticOrdinaryEndpointRay) (hzero : NativeQuadraticZeroEndpointRay)
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (g : ℕ) (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X}
    (hregular : QuadraticGeodesicSourceSmoothTrace R q hq (Γ := Γ) (p := p))
    (hbigon : QuadraticGeodesicBigonExtraction R q hq (Γ := Γ) (p := p))
    (hextract : QuadraticGeodesicFinitePolygonExtraction R q hq (Γ := Γ) (p := p))
    (hangle : QuadraticGeodesicLocalAngleBound R q hq (Γ := Γ) (p := p)) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (L : Path a b),
        HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface L →
        IsQuadraticSegment upperHalfNativeSurface qH L.toContinuousMap →
        IsGlobalQuadraticMinimizer upperHalfNativeSurface qH L ∧
          ∀ δ : Path a b, IsGlobalQuadraticMinimizer upperHalfNativeSurface qH δ →
            Set.range δ = Set.range L := by
  exact native_sourceSmooth_segment_uniqueGlobalMinimizer nativeCommonMonotoneArc happrox
    hordinary hzero R g hg hgenus q hq hregular hbigon hextract hangle

end LowDimensionalTopology.Geometry.Teichmuller
