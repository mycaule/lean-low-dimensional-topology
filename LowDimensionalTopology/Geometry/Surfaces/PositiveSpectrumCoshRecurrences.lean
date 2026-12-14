/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.PositiveSpectrumNormalization
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.CoshMeanRootContinuity

/-! Four actual spectrum coordinates provide a trace recurrence that
detects common positive scale. The assertion below states the remaining
geometric recurrence explicitly; it is separate from its topological use.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces

open Auxiliary.Analysis

universe u v

/-- At each point, four fixed original source classes satisfy the same
actual trace recurrence everywhere, nondegenerately at that point. -/
def PositiveSpectrumCoshRecurrences
    {X : Type u} [TopologicalSpace X] {Y : Type v} (L : Y → PositiveSpectrum X) : Prop :=
  ∀ p : Y, ∃ a b c d : EssentialSimpleFreeClass X,
    (∀ y : Y, Real.cosh ((L y a : ℝ) / 2) + Real.cosh ((L y b : ℝ) / 2) =
      2 * Real.cosh ((L y c : ℝ) / 2) * Real.cosh ((L y d : ℝ) / 2)) ∧
    max (L p a : ℝ) (L p b : ℝ) ≠ (L p c : ℝ) + (L p d : ℝ)

/-- The literal trace recurrence is the equal-cosine-mean equation. -/
theorem coshMeanDifference_half_eq (a b c d s : ℝ) :
    coshMeanDifference (a / 2) (b / 2) ((c + d) / 2) ((c - d) / 2) s =
      Real.cosh (s * a / 2) + Real.cosh (s * b / 2) -
        2 * Real.cosh (s * c / 2) * Real.cosh (s * d / 2) := by
  have hplus : s * ((c + d) / 2) = s * c / 2 + s * d / 2 := by ring
  have hminus : s * ((c - d) / 2) = s * c / 2 - s * d / 2 := by ring
  dsimp [coshMeanDifference]
  rw [hplus, hminus, Real.cosh_add, Real.cosh_sub]
  simp only [← mul_div_assoc]
  ring

/-- Positivity translates the nondegenerate trace recurrence into the
spread condition for absolute cosine coefficients. -/
theorem coshMean_half_spread_ne (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hneq : max a b ≠ c + d) :
    max |a / 2| |b / 2| ≠ max |(c + d) / 2| |(c - d) / 2| := by
  have hab : max |a / 2| |b / 2| = max a b / 2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ a / 2), abs_of_nonneg (by positivity : 0 ≤ b / 2)]
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (by linarith : a / 2 ≤ b / 2)]
    · rw [max_eq_left h, max_eq_left (by linarith : b / 2 ≤ a / 2)]
  have hcd : max |(c + d) / 2| |(c - d) / 2| = (c + d) / 2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ (c + d) / 2), max_eq_left]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [hab, hcd]
  exact fun h => hneq (by linarith)

end LowDimensionalTopology.Geometry.Surfaces
