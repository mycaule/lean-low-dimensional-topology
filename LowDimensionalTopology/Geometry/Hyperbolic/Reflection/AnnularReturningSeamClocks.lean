/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularSignedSeamClocks
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalParameterRigidity
public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.PantsReturnReflectionClocks
public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.PantsReturnDistanceBounds

/-! Actual same-cuff returning clocks in the literal original annular model.
Clock zero is the ordinary unit-circle seam foot, not the return foot. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian

variable (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
  (hin : 1 + r < x) (hout : x + r < E)
local notation "S" => annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr
local notation "h" => annularHalfCuffLength E r x hE hr

include hin hout in
/-- The first actual half cuff period is the logarithmic unit-to-outer foot distance. -/
theorem annularHalfCuffLength_zero_eq_log : h 0 = Real.log E := by
  rw [annularHalfCuffLength, annularPeripheralMatrix_translationLength_eq E r x hE hr hin hout]
  change 2 * (S 1).lineDist (S 0) / 2 = _
  rw [(S 1).lineDist_comm (S 0)]
  change 2 * (HalfPlaneLine.circle 0 1 zero_lt_one).lineDist
    (HalfPlaneLine.circle 0 E (zero_lt_one.trans hE)) / 2 = _
  rw [concentric_lineDist, one_div, Real.log_inv, abs_neg, abs_of_pos (Real.log_pos hE)]
  ring

include hin hout in
/-- The other two half periods are the actual corresponding mirror distances. -/
theorem annularHalfCuffLength_one_two_lineDist :
    h 1 = (S 0).lineDist (S 2) ∧ h 2 = (S 1).lineDist (S 2) := by
  constructor
  · rw [annularHalfCuffLength, annularPeripheralMatrix_translationLength_eq E r x hE hr hin hout]
    change 2 * (S 0).lineDist (S 2) / 2 = _
    ring
  · rw [annularHalfCuffLength, annularPeripheralMatrix_translationLength_eq E r x hE hr hin hout]
    change 2 * (S 2).lineDist (S 1) / 2 = _
    rw [(S 2).lineDist_comm (S 1)]
    ring

/-- The actual return clock lies on the reflection of the original first
cuff lift in the third actual original mirror. -/
def annularReturningCuffClock (r x : ℝ) (hr : 0 < r) (u : ℝ) : ℍ :=
  (HalfPlaneLine.circle x r hr).reflection (imaginaryAxisParam u)

include hin hout in
/-- The precise signed return distance in the original actual half periods,
with both clocks based at the ordinary first seam foot and its reflection. -/
theorem annularReturningCuffClock_cosh_dist (u v : ℝ) :
    Real.cosh (dist (imaginaryAxisParam u) (annularReturningCuffClock r x hr v)) =
      Real.cosh (u - v) + 2 * pantsReturnProfile (h 0) (h 1) (h 2) u *
        pantsReturnProfile (h 0) (h 1) (h 2) v := by
  obtain ⟨h₀, h₁⟩ := annularCircle_signed_pairings E r x hE hr hin hout
  obtain ⟨hb, hc⟩ := annularHalfCuffLength_one_two_lineDist E r x hE hr hin hout
  have hEexp : Real.exp (h 0) = E := by
    rw [annularHalfCuffLength_zero_eq_log E r x hE hr hin hout, Real.exp_log (zero_lt_one.trans hE)]
  apply cosh_dist_pantsReturn_reflection (HalfPlaneLine.circle x r hr)
    (annularHalfCuffLength_pos E r x hE hr hin hout 0)
  · simpa [hb, annularPairReflectionMirrors] using h₀
  · simpa [hEexp, hc, annularPairReflectionMirrors] using h₁

include hin hout in
/-- The original return clocks satisfy the uniform convex homogeneous model,
with an error depending only on a lower bound for the returning cuff. -/
theorem annularReturningCuffClock_distance_bounds (ε : ℝ) (hε : 0 < ε) (ha : ε ≤ h 0)
    (u v : ℝ) :
    pantsReturnDistanceModel (h 0) (h 1) (h 2) u v ≤
      dist (imaginaryAxisParam u) (annularReturningCuffClock r x hr v) ∧
    dist (imaginaryAxisParam u) (annularReturningCuffClock r x hr v) ≤
      pantsReturnDistanceModel (h 0) (h 1) (h 2) u v + pantsReturnDistanceError ε := by
  have hpos (i : Fin 3) := annularHalfCuffLength_pos E r x hE hr hin hout i
  have hcosh := annularReturningCuffClock_cosh_dist E r x hE hr hin hout u v
  exact ⟨pantsReturnDistanceModel_le (hpos 0) (hpos 1).le (hpos 2).le dist_nonneg hcosh,
    pantsReturnDistance_le_model_add_error hε ha (hpos 1).le (hpos 2).le hcosh⟩

end LowDimensionalTopology.Geometry.Hyperbolic
