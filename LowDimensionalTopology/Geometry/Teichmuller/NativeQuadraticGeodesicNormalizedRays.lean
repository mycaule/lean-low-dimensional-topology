module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticGeodesicNormalizedRay

/-! Two normalized rays in the original unit-interval clock, including endpoints. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology ENNReal NNReal Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- Every actual local geodesic has two normalized ray tails relative to
its original parameter interval. A missing endpoint side is vacuous. -/
theorem native_quadratic_localGeodesic_normalized_rays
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
        ∀ (τ : unitInterval) (m : ℕ) (ξ : ℂ → ℂ),
          AnalyticAt ℂ ξ (γ τ : ℂ) → ξ (γ τ : ℂ) = 0 → deriv ξ (γ τ : ℂ) ≠ 0 →
          (∀ᶠ z in 𝓝 (γ τ : ℂ),
            ψ z = (((m : ℂ) + 2) / 2) ^ 2 * ξ z ^ m * deriv ξ z ^ 2) →
          ∃ ε : ℝ, 0 < ε ∧ ∃ vL vR : ℂ, ‖vL‖ = 1 ∧ ‖vR‖ = 1 ∧
            (∀ u ∈ Icc (0 : ℝ) 1, (τ : ℝ) - ε ≤ u → u ≤ τ →
              ∃ ρ : ℝ, 0 ≤ ρ ∧ ξ (γ.extend u : ℂ) = (ρ : ℂ) * vL) ∧
            (∀ u ∈ Icc (0 : ℝ) 1, (τ : ℝ) ≤ u → u ≤ τ + ε →
              ∃ ρ : ℝ, 0 ≤ ρ ∧ ξ (γ.extend u : ℂ) = (ρ : ℂ) * vR) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b γ hgeo hclock τ m ξ hξ hξ0 hξd hform
  have hL : ∃ ε : ℝ, 0 < ε ∧ ∃ v : ℂ, ‖v‖ = 1 ∧
      ∀ u ∈ Icc (0 : ℝ) 1, (τ : ℝ) - ε ≤ u → u ≤ τ →
        ∃ ρ : ℝ, 0 ≤ ρ ∧ ξ (γ.extend u : ℂ) = (ρ : ℂ) * v := by
    by_cases hτ : 0 < (τ : ℝ)
    · obtain ⟨ε, hε, _, v, hv, h⟩ := native_quadratic_localGeodesic_oneSided_normalized_ray
        R q hq hp γ hgeo hclock τ false hτ m ξ hξ hξ0 hξd hform
      refine ⟨ε, hε, v, hv, ?_⟩
      intro u _ huL huR
      have he := h ((τ : ℝ) - u) ⟨by linarith, by linarith⟩
      simpa only [Bool.false_eq_true, ↓reduceIte, sub_sub_cancel] using he
    · have hτ0 : (τ : ℝ) = 0 := le_antisymm (le_of_not_gt hτ) τ.property.1
      refine ⟨1, one_pos, 1, norm_one, ?_⟩
      intro u hu _ huR
      have he : γ.extend u = γ τ := by
        rw [γ.extend_apply hu]
        apply congrArg γ
        apply Subtype.ext
        linarith [hu.1]
      exact ⟨0, le_rfl, by rw [he, hξ0]; simp⟩
  have hR : ∃ ε : ℝ, 0 < ε ∧ ∃ v : ℂ, ‖v‖ = 1 ∧
      ∀ u ∈ Icc (0 : ℝ) 1, (τ : ℝ) ≤ u → u ≤ τ + ε →
        ∃ ρ : ℝ, 0 ≤ ρ ∧ ξ (γ.extend u : ℂ) = (ρ : ℂ) * v := by
    by_cases hτ : (τ : ℝ) < 1
    · obtain ⟨ε, hε, _, v, hv, h⟩ := native_quadratic_localGeodesic_oneSided_normalized_ray
        R q hq hp γ hgeo hclock τ true hτ m ξ hξ hξ0 hξd hform
      refine ⟨ε, hε, v, hv, ?_⟩
      intro u _ huL huR
      have he := h (u - (τ : ℝ)) ⟨by linarith, by linarith⟩
      simpa only [↓reduceIte, add_sub_cancel] using he
    · have hτ1 : (τ : ℝ) = 1 := le_antisymm τ.property.2 (le_of_not_gt hτ)
      refine ⟨1, one_pos, 1, norm_one, ?_⟩
      intro u hu huL _
      have he : γ.extend u = γ τ := by
        rw [γ.extend_apply hu]
        apply congrArg γ
        apply Subtype.ext
        linarith [hu.2]
      exact ⟨0, le_rfl, by rw [he, hξ0]; simp⟩
  obtain ⟨εL, hεL, vL, hvL, hL⟩ := hL
  obtain ⟨εR, hεR, vR, hvR, hR⟩ := hR
  refine ⟨min εL εR, lt_min hεL hεR, vL, vR, hvL, hvR, ?_, ?_⟩
  · intro u hu hleft hright
    exact hL u hu (by linarith [min_le_left εL εR]) hright
  · intro u hu hleft hright
    exact hR u hu hleft (by linarith [min_le_right εL εR])

end LowDimensionalTopology.Geometry.Teichmuller
