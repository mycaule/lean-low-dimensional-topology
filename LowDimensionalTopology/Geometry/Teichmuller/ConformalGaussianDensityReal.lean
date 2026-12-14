module

public import LowDimensionalTopology.Geometry.Teichmuller.LocalConformalAnalytic
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.ConformalGaussianDensity

/-!
# Gaussian density covariance for both conformal orientations

The actual real derivative determines the scale. Local conformality yields
one of the two analytic branches, and reflection preserves the same scalar
formula in the antiholomorphic case.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology
open scoped ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller

open Auxiliary.Analysis

private theorem realFDeriv_one_eq_deriv {F : ℂ → ℂ} {z : ℂ}
    (hF : AnalyticAt ℂ F z) : fderiv ℝ F z 1 = deriv F z := by
  rw [hF.differentiableAt.fderiv_restrictScalars ℝ]
  rfl

private theorem deriv_comp_conj_eq_realFDeriv_one {F : ℂ → ℂ} {z : ℂ}
    (hF : AnalyticAt ℂ (F ∘ conj) z) :
    deriv (F ∘ conj) z = fderiv ℝ F (conj z) 1 := by
  rw [← realFDeriv_one_eq_deriv hF]
  have hD : fderiv ℝ (F ∘ conj) z =
      (fderiv ℝ F (conj z)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
    Complex.conjCLE.comp_right_fderiv
  have h1 : (Complex.conjCLE : ℂ →L[ℝ] ℂ) (1 : ℂ) = 1 := by
    change Complex.conjCLE (1 : ℂ) = 1
    rw [Complex.conjCLE_apply, map_one]
  rw [hD]
  simp only [ContinuousLinearMap.comp_apply, h1]

/-- A genuine real conformal density pullback preserves the Gaussian value
with no choice of orientation and no covariance premise. -/
theorem gaussianDensityValue_comp_locally_conformal {ρ σ : ℂ → ℝ} {F : ℂ → ℂ} {z : ℂ}
    (hσ : ContDiffAt ℝ 2 σ (F z)) (hσpos : 0 < σ (F z))
    (hF : ContDiffAt ℝ 2 F z)
    (hc : ∀ᶠ w in 𝓝 z, IsConformalMap (fderiv ℝ F w))
    (hscale : ∀ᶠ w in 𝓝 z, ρ w = σ (F w) * ‖fderiv ℝ F w 1‖ ^ 2) :
    gaussianDensityValue ρ z = gaussianDensityValue σ (F z) := by
  have hDne : fderiv ℝ F z 1 ≠ 0 := by
    intro hzero
    exact one_ne_zero (hc.self_of_nhds.injective (hzero.trans (map_zero _).symm))
  rcases analyticAt_or_analyticAt_comp_conj_of_locally_conformal hF hc with hA | hA
  · have hd : deriv F z ≠ 0 := by rwa [realFDeriv_one_eq_deriv hA] at hDne
    apply gaussianDensityValue_comp_analyticAt hσ hσpos hA hd
    filter_upwards [hscale, hA.eventually_analyticAt] with w hw hAw
    simpa only [realFDeriv_one_eq_deriv hAw] using hw
  · let G : ℂ → ℂ := F ∘ conj
    have hσ' : ContDiffAt ℝ 2 σ (G (conj z)) := by
      simpa only [G, Function.comp_apply, Complex.conj_conj] using hσ
    have hσpos' : 0 < σ (G (conj z)) := by
      simpa only [G, Function.comp_apply, Complex.conj_conj] using hσpos
    have hd : deriv G (conj z) ≠ 0 := by
      rw [deriv_comp_conj_eq_realFDeriv_one hA]
      simpa only [Complex.conj_conj] using hDne
    have hconj : ContinuousAt (conj : ℂ → ℂ) (conj z) :=
      Complex.continuous_conj.continuousAt
    have ht : Tendsto (conj : ℂ → ℂ) (𝓝 (conj z)) (𝓝 z) := by
      simpa only [Complex.conj_conj] using hconj.tendsto
    have hscale' : ∀ᶠ w in 𝓝 (conj z),
        ρ (conj w) = σ (G w) * ‖deriv G w‖ ^ 2 := by
      filter_upwards [ht hscale, hA.eventually_analyticAt] with w hw hAw
      rw [deriv_comp_conj_eq_realFDeriv_one hAw]
      exact hw
    calc
      _ = gaussianDensityValue (fun w => ρ (conj w)) (conj z) := by
        simpa only [Complex.conj_conj] using (gaussianDensityValue_comp_conj ρ (conj z)).symm
      _ = gaussianDensityValue σ (G (conj z)) :=
        gaussianDensityValue_comp_analyticAt hσ' hσpos' hA hd hscale'
      _ = _ := by simp only [G, Function.comp_apply, Complex.conj_conj]

end LowDimensionalTopology.Geometry.Teichmuller
