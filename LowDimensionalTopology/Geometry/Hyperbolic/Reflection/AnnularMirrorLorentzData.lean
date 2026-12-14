/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularReturningSeamClocks

/-! Literal signed Lorentz data for all three unchanged annular mirrors. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Hyperbolic

variable (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
  (hin : 1 + r < x) (hout : x + r < E)
local notation "S" => annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr
local notation "h" => annularHalfCuffLength E r x hE hr

include hin hout in
/-- The signs of all three mirror pairings in the actual half cuff periods. -/
theorem annularMirror_normalPairings :
    (S 0).normalPairing (S 1) = Real.cosh (h 0) ∧
    (S 0).normalPairing (S 2) = -Real.cosh (h 1) ∧
    (S 1).normalPairing (S 2) = Real.cosh (h 2) := by
  obtain ⟨h₀, h₁⟩ := annularCircle_signed_pairings E r x hE hr hin hout
  obtain ⟨hb, hc⟩ := annularHalfCuffLength_one_two_lineDist E r x hE hr hin hout
  refine ⟨?_, ?_, ?_⟩
  · rw [annularHalfCuffLength_zero_eq_log E r x hE hr hin hout,
      Real.cosh_log (zero_lt_one.trans hE)]
    change (HalfPlaneLine.circle 0 1 zero_lt_one).normalPairing
      (HalfPlaneLine.circle 0 E (zero_lt_one.trans hE)) = _
    rw [HalfPlaneLine.circle_normalPairing_formula]
    field_simp
    ring
  · simpa [hb, annularPairReflectionMirrors] using h₀
  · simpa [hc, annularPairReflectionMirrors] using h₁

include hin in
/-- The actual time-coordinate signs select the same future ordinary feet
for each of the three different cuff axes. -/
theorem annularMirror_offset_signs :
    (S 0).incenterOffset = 0 ∧ 0 < (S 1).incenterOffset ∧ (S 2).incenterOffset < 0 := by
  refine ⟨by norm_num [annularPairReflectionMirrors, HalfPlaneLine.incenterOffset], ?_, ?_⟩
  · change 0 < -(1 + 0 ^ 2 - E ^ 2) / (2 * E)
    apply div_pos _ (by positivity)
    nlinarith [sq_nonneg (E - 1)]
  · change -(1 + x ^ 2 - r ^ 2) / (2 * r) < 0
    have hx : r < x := by linarith
    have hsq : r ^ 2 < x ^ 2 := (sq_lt_sq₀ hr.le (by linarith)).mpr hx
    exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)

end LowDimensionalTopology.Geometry.Hyperbolic
