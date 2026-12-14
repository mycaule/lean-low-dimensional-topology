module

public import LowDimensionalTopology.Geometry.Teichmuller.UniformizedSelfQuadraticVelocity
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticDirectionalVariation

/-! Exact directional variation scaling in the original lifted path parameter. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology UpperHalfPlane ENNReal NNReal Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- Integrating the actual velocity law needs only the two Lipschitz
clocks; no transverse-arc decomposition or regularity at zeros is assumed. -/
theorem uniformizedSelfTeichmuller_directional_variations
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {f : X ≃ₜ X} {k : ℝ}
    (hf : let := R.toRiemannAtlas.toChartedSpace
      IsTeichmullerMap f (q : X → ℂ → ℂ)
        ((((1 + k) / (1 - k) : ℝ) : ℂ) • (q : X → ℂ → ℂ)) k)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ (_hp : IsUniformization Γ p) (F : ℍ ≃ₜ ℍ) (_hF : ∀ z, p (F z) = f (p z))
      (γ : ℝ → ℍ),
      (∃ C : ℝ≥0, LipschitzOnWith C (fun u => (γ u : ℂ)) (Icc (0 : ℝ) 1)) →
      (∃ C : ℝ≥0, LipschitzOnWith C (fun u => (F (γ u) : ℂ)) (Icc (0 : ℝ) 1)) →
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      quadraticHorizontalVariation ψ (fun u => (F (γ u) : ℂ)) =
        ENNReal.ofReal (Real.sqrt ((1 + k) / (1 - k))) *
          quadraticHorizontalVariation ψ (fun u => (γ u : ℂ)) ∧
      quadraticVerticalVariation ψ (fun u => (F (γ u) : ℂ)) =
        ENNReal.ofReal (Real.sqrt (((1 + k) / (1 - k))⁻¹)) *
          quadraticVerticalVariation ψ (fun u => (γ u : ℂ)) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp F hF γ hγ hδ
  let K : ℝ := (1 + k) / (1 - k)
  have hK : 0 < K := div_pos (by linarith [hf.k_nonneg]) (by linarith [hf.k_lt_one])
  obtain ⟨C, hC⟩ := hγ
  obtain ⟨D, hD⟩ := hδ
  have hcae : ∀ᵐ u, u ∈ Icc (0 : ℝ) 1 →
      DifferentiableAt ℝ (fun v => (γ v : ℂ)) u := by
    simpa only [uIcc_of_le zero_le_one] using
      ae_differentiableAt_of_lipschitzOn (K := C) (a := 0) (b := 1)
        (by rw [uIcc_of_le zero_le_one]; exact hC)
  have hdae : ∀ᵐ u, u ∈ Icc (0 : ℝ) 1 →
      DifferentiableAt ℝ (fun v => (F (γ v) : ℂ)) u := by
    simpa only [uIcc_of_le zero_le_one] using
      ae_differentiableAt_of_lipschitzOn (K := D) (a := 0) (b := 1)
        (by rw [uIcc_of_le zero_le_one]; exact hD)
  have hscale : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      quadraticHorizontalSquare (ψ (F (γ u) : ℂ) * deriv (fun v => (F (γ v) : ℂ)) u ^ 2) =
          K * quadraticHorizontalSquare (ψ (γ u : ℂ) * deriv (fun v => (γ v : ℂ)) u ^ 2) ∧
      quadraticVerticalSquare (ψ (F (γ u) : ℂ) * deriv (fun v => (F (γ v) : ℂ)) u ^ 2) =
          K⁻¹ * quadraticVerticalSquare (ψ (γ u : ℂ) * deriv (fun v => (γ v : ℂ)) u ^ 2) := by
    filter_upwards [ae_restrict_of_ae hcae, ae_restrict_of_ae hdae,
      ae_restrict_mem measurableSet_Ioo] with u hu hv hmem
    exact uniformizedSelfTeichmuller_quadratic_velocity_all R q hf hp F hF γ u
      (hu (Ioo_subset_Icc_self hmem)) (hv (Ioo_subset_Icc_self hmem))
  dsimp only
  constructor
  · unfold quadraticHorizontalVariation
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [hscale] with u hu
    dsimp only at hu
    rw [hu.1, Real.sqrt_mul hK.le, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  · unfold quadraticVerticalVariation
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [hscale] with u hu
    dsimp only at hu
    rw [hu.2, Real.sqrt_mul (inv_nonneg.mpr hK.le), ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

end LowDimensionalTopology.Geometry.Teichmuller
