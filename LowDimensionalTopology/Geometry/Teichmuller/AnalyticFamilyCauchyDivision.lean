/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamilyPolynomial
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! Cauchy decomposition of boundary values into a quotient and polynomial remainder. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "S" => sphere (0 : ℂ)

open Finset
variable {R : ℝ}

def cauchyMean (hR : 0 < R) : C(S R, ℂ) →L[ℂ] ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • boundaryIntegral hR.le

def circleLinear (R : ℝ) (t : ℂ) : C(S R, ℂ) := circleVar R - t • (1 : C(S R, ℂ))

theorem circleLinear_apply (t : ℂ) (w : S R) : circleLinear R t w = w.val - t := by
  simp [circleLinear, circleVar]

theorem circleLinear_unit {t : ℂ} (ht : t ∈ ball (0 : ℂ) R) : IsUnit (circleLinear R t) := by
  apply isUnit_of_nonvanishing
  intro w
  rw [circleLinear_apply, sub_ne_zero]
  exact fun h => (mem_ball.mp ht).ne (h ▸ mem_sphere.mp w.property)

theorem cauchyMean_eq (hR : 0 < R) (F : C(S R, ℂ)) {f : ℂ → ℂ}
    (he : ∀ w : S R, F w = f w.val) (hf : DifferentiableOn ℂ f (closedBall (0 : ℂ) R))
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) R) :
    cauchyMean hR (F * Ring.inverse (circleLinear R t)) = f t := by
  rw [cauchyMean, smul_apply,
    boundaryIntegral_eq hR.le _ (fun z => (z - t)⁻¹ • f z)]
  · exact (hf.mono closure_ball_subset_closedBall).diffContOnCl
      |>.two_pi_i_inv_smul_circleIntegral_sub_inv_smul ht
  intro w
  rw [ContinuousMap.mul_apply, he, inverse_apply _ (circleLinear_unit ht),
    circleLinear_apply, smul_eq_mul, mul_comm]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem divide_boundary (n : ℕ) (c : ℕ → E → ℂ) (x : E) (F : C(S R, ℂ))
    (hu : IsUnit (circlePoly (R := R) n c x)) {t : ℂ} (ht : t ∈ ball (0 : ℂ) R) :
    let H := F * Ring.inverse (circlePoly n c x)
    F * Ring.inverse (circleLinear R t) =
      poly n c x t • (H * Ring.inverse (circleLinear R t)) +
      ∑ j ∈ range n, t ^ j • (H * circleDiff n c x j) := by
  intro H
  have hH : F = H * circlePoly n c x := by
    dsimp [H]
    rw [ mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]
  nth_rw 1 [hH]
  ext w
  simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    smul_eq_mul, ContinuousMap.sum_apply, circlePoly_apply, circleDiff_apply,
    inverse_apply _ (circleLinear_unit ht), circleLinear_apply]
  have hn : w.val - t ≠ 0 := by
    exact sub_ne_zero.mpr fun h => (mem_ball.mp ht).ne (h ▸ mem_sphere.mp w.property)
  have hsum : (∑ j ∈ range n, t ^ j * (H w * diffCoeff n c x j w)) =
      H w * ∑ j ∈ range n, t ^ j * diffCoeff n c x j w := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [hsum]
  apply mul_right_cancel₀ hn
  rw [add_mul, mul_assoc (H w) (∑ j ∈ range n, _), poly_sub]
  field_simp
  ring

end LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamily
