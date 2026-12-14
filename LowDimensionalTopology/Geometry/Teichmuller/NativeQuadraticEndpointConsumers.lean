module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticOrdinaryEndpointConsumers
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticZeroEndpointRay

/-!
# Native segment consumers of both endpoint-ray theorems

Both exact endpoint-ray inputs are supplied directly. All normalization,
cofinality and finite geometric inputs remain explicit, with the same
original paths and native geodesic clock.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC LowDimensionalTopology.Unproved.Teichmuller

/-- Every supplied source-smooth quadratic segment is a native local
geodesic of the same differential, with its original parameter. -/
theorem native_sourceSmooth_segment_isNativeGeodesic
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (L : Path a b),
        HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface L →
        IsQuadraticSegment upperHalfNativeSurface qH L.toContinuousMap →
        IsNativeQuadraticLocalGeodesic (qH : UpperHalfPlane → ℂ → ℂ) L := by
  exact native_sourceSmooth_segment_isPhiGeodesic_of_zeroEndpointRay
    nativeQuadraticZeroEndpointRay R q hq (Γ := Γ) (p := p)

/-- The supplied segment has the same unique minimizing range under the
remaining normalization, cofinality and finite geometric inputs. -/
theorem native_sourceSmooth_segment_uniqueGlobalMinimizer_of_normalization_and_geometry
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
        IsQuadraticSegment upperHalfNativeSurface qH L.toContinuousMap →
        IsGlobalQuadraticMinimizer upperHalfNativeSurface qH L ∧
          ∀ δ : Path a b, IsGlobalQuadraticMinimizer upperHalfNativeSurface qH δ →
            Set.range δ = Set.range L := by
  exact native_sourceSmooth_segment_uniqueGlobalMinimizer_of_zeroEndpointRay happrox
    nativeQuadraticZeroEndpointRay R g hg hgenus q hq hregular hbigon hextract hangle

end LowDimensionalTopology.Geometry.Teichmuller
