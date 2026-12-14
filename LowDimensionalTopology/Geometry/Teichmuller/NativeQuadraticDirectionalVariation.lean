module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticDirectionalVariation
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticSegmentLocalGeodesic
import all LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticSegmentLocalGeodesic

/-! Directional variation bounds in the actual native lifted quadratic metric. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane ENNReal NNReal Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- Both directional variations are controlled by the same native length,
and positive native length forces at least one directional variation. -/
theorem native_quadratic_variations_bounds
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : ℍ} (γ : Path a b), phiLengthPath (qH : ℍ → ℂ → ℂ) γ < ⊤ →
        let c := fun u : ℝ => (γ.extend u : ℂ)
        quadraticHorizontalVariation ψ c ≤
            ENNReal.ofReal (Real.sqrt 2) * phiLengthPath (qH : ℍ → ℂ → ℂ) γ ∧
        quadraticVerticalVariation ψ c ≤
            ENNReal.ofReal (Real.sqrt 2) * phiLengthPath (qH : ℍ → ℂ → ℂ) γ ∧
        phiLengthPath (qH : ℍ → ℂ → ℂ) γ ≤
            quadraticHorizontalVariation ψ c + quadraticVerticalVariation ψ c := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b γ hfinite
  obtain ⟨C, hC⟩ := nativeH_lipschitz_of_length_lt_top (qH : ℍ → ℂ → ℂ) γ hfinite
  have heq : phiLengthPath (qH : ℍ → ℂ → ℂ) γ =
      ∫⁻ t in Ioo (0 : ℝ) 1, phiDensity ψ (γ.extend t : ℂ) *
        ‖deriv (fun u => (γ.extend u : ℂ)) t‖ₑ :=
    liftedQuadraticLengthOn_eq_integral_of_lipschitz R.toRiemannSurface q hp
      a b γ 0 1 le_rfl zero_lt_one le_rfl ⟨C, hC⟩
  have hcont : Continuous (fun u : ℝ => ψ (γ.extend u : ℂ)) :=
    (utm_liftQD_differentiableOn q.property hp).continuousOn.comp_continuous
      (UpperHalfPlane.continuous_coe.comp γ.continuous_extend) (fun u => (γ.extend u).im_pos)
  rw [heq]
  obtain ⟨hH, hV⟩ := quadratic_variations_le_integral ψ (fun u => (γ.extend u : ℂ))
  exact ⟨hH, hV, quadratic_integral_le_variations ψ _ hcont.measurable⟩

end LowDimensionalTopology.Geometry.Teichmuller
