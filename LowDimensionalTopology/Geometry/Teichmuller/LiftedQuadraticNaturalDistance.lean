module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticNaturalCoordinateMetric
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticSegmentLocalGeodesic
import all LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticSegmentLocalGeodesic

/-! Exact natural-coordinate distances for the original lifted differential. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- The supplied normalized coordinate computes the original lifted distance
on an actual neighborhood, including an ordinary or singular center. -/
theorem exists_lifted_phiDistRS_eq_naturalCoordinate
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ (z₀ : ℍ) (m : ℕ) (ξ : ℂ → ℂ),
        AnalyticAt ℂ ξ (z₀ : ℂ) → ξ (z₀ : ℂ) = 0 → deriv ξ (z₀ : ℂ) ≠ 0 →
        (∀ᶠ z in 𝓝 (z₀ : ℂ), ψ z = (((m : ℂ) + 2) / 2) ^ 2 * ξ z ^ m * deriv ξ z ^ 2) →
        ∃ U ∈ 𝓝 z₀, ∀ a ∈ U, ∀ b ∈ U,
          phiDistRS (qH : ℍ → ℂ → ℂ) a b = metricDist univ
            (phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m)) (ξ (a : ℂ)) (ξ (b : ℂ)) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  let := upperHalfNativeSurface.toRiemannAtlas.isManifold
  let := upperHalfNativeSurface.t2Space
  let := upperHalfNativeSurface.connectedSpace
  dsimp only
  intro z₀ m ξ hξ hξ0 hξd hform
  have hqH := native_lifted_coefficient_ne_zero R q hq hp
  have hfamily : ∀ᶠ z in 𝓝 (z₀ : ℂ),
      (qH : ℍ → ℂ → ℂ) z₀ z = (((m : ℂ) + 2) / 2) ^ 2 * ξ z ^ m * deriv ξ z ^ 2 := by
    filter_upwards [hform, isOpen_upperHalf.mem_nhds z₀.im_pos] with z hz hzH
    change upperHalf.indicator ψ z = _
    rw [indicator_of_mem hzH]
    exact hz
  have hchart := native_chartAt_fun z₀
  obtain ⟨U, hU, hdist⟩ := exists_phiDistRS_eq_naturalCoordinate qH.property hqH z₀ m ξ
    (by simpa only [hchart] using hξ) (by simpa only [hchart] using hξ0)
    (by simpa only [hchart] using hξd) (by simpa only [hchart] using hfamily)
  refine ⟨U, hU, ?_⟩
  intro a ha b hb
  simpa only [hchart] using hdist a ha b hb

end LowDimensionalTopology.Geometry.Teichmuller
