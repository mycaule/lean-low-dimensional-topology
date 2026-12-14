module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.ConformalLaplacianConjugation
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Gaussian log-density values under a holomorphic coordinate change

The equality uses the actual positive density change near the point. No
curvature covariance is assumed, and no global extension of a chart density
or of the holomorphic coordinate map is needed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology InnerProductSpace

namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis

/-- The ordinary planar Gaussian expression for a positive metric density. -/
def gaussianDensityValue (ρ : ℂ → ℝ) (z : ℂ) : ℝ :=
  -Laplacian.laplacian (fun w => Real.log (ρ w)) z / (2 * ρ z)

/-- A genuine local holomorphic density change preserves the Gaussian
log-density value at the same point. -/
theorem gaussianDensityValue_comp_analyticAt {ρ σ : ℂ → ℝ} {F : ℂ → ℂ} {z : ℂ}
    (hσ : ContDiffAt ℝ 2 σ (F z)) (hσpos : 0 < σ (F z))
    (hF : AnalyticAt ℂ F z) (hd : deriv F z ≠ 0)
    (hscale : ∀ᶠ w in 𝓝 z, ρ w = σ (F w) * ‖deriv F w‖ ^ 2) :
    gaussianDensityValue ρ z = gaussianDensityValue σ (F z) := by
  let H : ℂ → ℝ := fun w => 2 * Real.log ‖deriv F w‖
  have hσnear : ∀ᶠ w in 𝓝 z, 0 < σ (F w) :=
    (hσ.continuousAt.comp hF.continuousAt).preimage_mem_nhds
      (isOpen_Ioi.mem_nhds hσpos)
  have hdnear : ∀ᶠ w in 𝓝 z, deriv F w ≠ 0 := hF.deriv.continuousAt.eventually_ne hd
  have hlog : (fun w => Real.log (ρ w)) =ᶠ[𝓝 z]
      ((fun w => Real.log (σ (F w))) + H) := by
    filter_upwards [hscale, hσnear, hdnear] with w hw hsw hdw
    change Real.log (ρ w) = Real.log (σ (F w)) + 2 * Real.log ‖deriv F w‖
    rw [hw, Real.log_mul hsw.ne' (pow_ne_zero 2 (norm_ne_zero_iff.mpr hdw)), Real.log_pow]
    norm_num only [Nat.cast_ofNat]
  have hH : HarmonicAt H z := by
    simpa only [H, Pi.smul_def, smul_eq_mul] using
      (hF.deriv.harmonicAt_log_norm hd).const_smul (c := (2 : ℝ))
  have hlogσ : ContDiffAt ℝ 2 (fun w => Real.log (σ w)) (F z) := hσ.log hσpos.ne'
  have hcomp : ContDiffAt ℝ 2 (fun w => Real.log (σ (F w))) z :=
    hlogσ.comp z (hF.contDiffAt.restrict_scalars ℝ)
  have hzero : Laplacian.laplacian H z = 0 := hH.2.self_of_nhds
  have hLap : Laplacian.laplacian (fun w => Real.log (ρ w)) z =
      ‖deriv F z‖ ^ 2 * Laplacian.laplacian (fun w => Real.log (σ w)) (F z) := by
    calc
      _ = Laplacian.laplacian ((fun w => Real.log (σ (F w))) + H) z :=
        (laplacian_congr_nhds hlog).self_of_nhds
      _ = Laplacian.laplacian (fun w => Real.log (σ (F w))) z +
          Laplacian.laplacian H z := hcomp.laplacian_add hH.1
      _ = _ := by rw [laplacian_comp_analyticAt hlogσ hF, hzero, add_zero]
  have hρpos : 0 < ρ z := by
    rw [hscale.self_of_nhds]
    exact mul_pos hσpos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd))
  unfold gaussianDensityValue
  apply (div_eq_div_iff (mul_ne_zero (by norm_num) hρpos.ne')
    (mul_ne_zero (by norm_num) hσpos.ne')).2
  rw [hLap, hscale.self_of_nhds]
  ring

/-- Reflection also preserves the Gaussian log-density value. -/
theorem gaussianDensityValue_comp_conj (ρ : ℂ → ℝ) (z : ℂ) :
    gaussianDensityValue (fun w => ρ (starRingEnd ℂ w)) z =
      gaussianDensityValue ρ (starRingEnd ℂ z) := by
  unfold gaussianDensityValue
  rw [laplacian_comp_conj (fun w => Real.log (ρ w)) z]

end LowDimensionalTopology.Geometry.Auxiliary.Analysis
