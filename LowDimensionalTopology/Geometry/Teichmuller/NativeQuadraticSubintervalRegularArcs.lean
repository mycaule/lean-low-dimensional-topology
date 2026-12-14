/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLocalPolygonSubdivision
public import LowDimensionalTopology.Geometry.Teichmuller.NativeSmoothQuadraticLocalGlobal
import all LowDimensionalTopology.Geometry.Teichmuller.NativeSmoothQuadraticLocalGlobal

/-! Affine restriction of the actual local geodesic retains literal regular
sides and the original parameter interval. The existing private affine
length-transport proof is exposed here without any polygon hypothesis. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology ENNReal Manifold

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC Surfaces

theorem isPhiGeodesicRS_subpath_of_lt
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    (q : S → ℂ → ℂ) {a b : S} (γ : Path a b) (hγ : IsPhiGeodesicRS q γ)
    (s t : unitInterval) (hst : s < t) : IsPhiGeodesicRS q (γ.subpath s t) :=
  isPhiGeodesic_subpath_of_lt q γ hγ s t hst

/-- Finite regular sides of the original closed subinterval, with exact
strictly increasing clocks in the original unreplaced local geodesic. -/
theorem native_quadratic_localGeodesic_subinterval_polygon_cover
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (γ : Path a b),
        IsPhiGeodesicRS (qH : UpperHalfPlane → ℂ → ℂ) γ → NativePathHasNoPause γ →
        ∀ s t : unitInterval, s < t → HasFiniteActualRegularQuadraticCover ψ γ s t := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b γ hgeo hclock s t hst
  have hsub := isPhiGeodesicRS_subpath_of_lt (qH : UpperHalfPlane → ℂ → ℂ) γ hgeo s t hst
  have h := native_quadratic_localGeodesic_polygon_cover R q hq hp (γ.subpath s t)
    hsub (hclock.subpath s t hst)
  simpa only [Icc.convexComb_zero, Icc.convexComb_one] using h.map_subpath hst

end LowDimensionalTopology.Geometry.Teichmuller
