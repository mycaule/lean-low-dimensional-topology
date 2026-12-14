/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.DiscGaussianDensity
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PoincareTensorCovariance
public import LowDimensionalTopology.Geometry.Teichmuller.AtlasMetricLocalForms

/-! Actual analytic disc-coordinate maps produce positive smooth local
Poincaré densities. Their curvature and exact changes under genuine local
coordinate germs are derived directly from those maps. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Auxiliary.Analysis

/-- The actual Poincaré disk tensor density pulled back by a complex map. -/
def localPoincarePullbackDensity (F : ℂ → ℂ) (z : ℂ) : ℝ :=
  poincareLengthDensity (F z) ^ 2 * ‖deriv F z‖ ^ 2

/-- A genuine local analytic disc coordinate gives a positive smooth density. -/
theorem localPoincarePullbackDensity_smooth_pos
    (F : OpenPartialHomeomorph ℂ ℂ) (hF : AnalyticOnNhd ℂ F F.source)
    (hdisc : ∀ z ∈ F.source, ‖F z‖ < 1) :
    ContDiffOn ℝ ∞ (localPoincarePullbackDensity F) F.source ∧
      ∀ z ∈ F.source, 0 < localPoincarePullbackDensity F z := by
  refine ⟨?_, ?_⟩
  · intro z hz
    have hFr : ContDiffAt ℝ ∞ F z := (hF z hz).contDiffAt.restrict_scalars ℝ
    have hDr : ContDiffAt ℝ ∞ (deriv F) z := (hF z hz).deriv.contDiffAt.restrict_scalars ℝ
    have hNF : ContDiffAt ℝ ∞ (fun w : ℂ => ‖F w‖ ^ 2) z :=
      (contDiff_norm_sq ℝ).contDiffAt.comp z hFr
    have hND : ContDiffAt ℝ ∞ (fun w : ℂ => ‖deriv F w‖ ^ 2) z :=
      (contDiff_norm_sq ℝ).contDiffAt.comp z hDr
    have hden : 1 - ‖F z‖ ^ 2 ≠ 0 := by nlinarith [hdisc z hz, norm_nonneg (F z)]
    have hρ : ContDiffAt ℝ ∞ (fun w : ℂ => poincareLengthDensity (F w)) z := by
      simpa only [poincareLengthDensity, Pi.div_def] using
        (contDiffAt_const (c := (2 : ℝ))).div (contDiffAt_const.sub hNF) hden
    exact ((hρ.pow 2).mul hND).contDiffWithinAt
  · intro z hz
    exact mul_pos (sq_pos_of_pos (poincareLengthDensity_pos (hdisc z hz)))
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
        (openPartialHomeomorph_analytic_forward_deriv_ne_zero F hF z hz)))

/-- The Gaussian curvature of this actual pulled-back density is minus one. -/
theorem localPoincarePullbackDensity_gaussian
    (F : OpenPartialHomeomorph ℂ ℂ) (hF : AnalyticOnNhd ℂ F F.source)
    (hdisc : ∀ z ∈ F.source, ‖F z‖ < 1) (z : ℂ) (hz : z ∈ F.source) :
    gaussianDensityValue (localPoincarePullbackDensity F) z = -1 := by
  have hden : 1 - ‖F z‖ ^ 2 ≠ 0 := by nlinarith [hdisc z hz, norm_nonneg (F z)]
  have hρ : ContDiffAt ℝ 2 (fun w : ℂ => poincareLengthDensity w ^ 2) (F z) := by
    exact ((contDiffAt_const (c := (2 : ℝ))).div
      (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt) hden).pow 2
  unfold localPoincarePullbackDensity
  rw [gaussianDensityValue_comp_analyticAt hρ
    (sq_pos_of_pos (poincareLengthDensity_pos (hdisc z hz))) (hF z hz)
    (openPartialHomeomorph_analytic_forward_deriv_ne_zero F hF z hz)
    (Filter.Eventually.of_forall (fun _ => rfl))]
  exact gaussianDensityValue_poincareLengthDensity_sq (hdisc z hz)

/-- Germwise composition gives the exact ordinary density transformation. -/
theorem localPoincarePullbackDensity_comp_germ
    {F G T : ℂ → ℂ} {z : ℂ} (hnear : F =ᶠ[𝓝 z] G ∘ T)
    (hG : DifferentiableAt ℂ G (T z)) (hT : DifferentiableAt ℂ T z) :
    localPoincarePullbackDensity F z =
      localPoincarePullbackDensity G (T z) * ‖deriv T z‖ ^ 2 := by
  unfold localPoincarePullbackDensity
  rw [hnear.eq_of_nhds, hnear.deriv_eq, deriv_comp z hG hT, norm_mul, mul_pow]
  simp only [Function.comp_apply]
  ring

/-- Actual normalized disk Möbius transition germs preserve the full local
Poincaré density; equality of final metric or lengths is not an input. -/
theorem localPoincarePullbackDensity_eq_of_normalized_germ
    {F G : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℂ F z) (hdisc : ‖F z‖ < 1)
    (a c : ℂ) (hdet : Complex.normSq a - Complex.normSq c = 1)
    (hnear : G =ᶠ[𝓝 z] discFractionalMap a c ∘ F) :
    localPoincarePullbackDensity F z = localPoincarePullbackDensity G z := by
  let w : Complex.UnitDisc := Complex.UnitDisc.mk (F z) hdisc
  have hderiv : deriv G z = deriv (discFractionalMap a c) (F z) * deriv F z :=
    hnear.deriv_eq.trans (deriv_comp z (normalizedDisc_analyticAt a c hdet w).differentiableAt hF)
  have hvalue : G z = (discFractionalHomeomorph a c hdet w : ℂ) := hnear.eq_of_nhds
  have hcov := normalizedDisc_discPoincareTensor_self a c hdet w (deriv F z)
  simp only [discPoincareTensor_apply, poincareDensityDisc_eq_poincareLengthDensity,
    real_inner_self_eq_norm_sq] at hcov
  unfold localPoincarePullbackDensity
  rw [hvalue, hderiv]
  exact hcov.symm

end LowDimensionalTopology.Geometry.Teichmuller
