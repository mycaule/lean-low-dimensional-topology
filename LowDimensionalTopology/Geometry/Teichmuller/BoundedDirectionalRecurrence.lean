module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-! A bounded two-sided orbit cannot have expanding and contracting positive components. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller

/-- A bounded nonnegative geometric progression with factor greater than one vanishes. -/
theorem ennreal_zero_of_bounded_expanding_recurrence
    {L : ℝ} (hL : 1 < L) (f : ℕ → ℝ≥0∞) {B : ℝ≥0∞} (hB : B < ⊤)
    (hbound : ∀ n, f n ≤ B)
    (hstep : ∀ n, f (n + 1) = ENNReal.ofReal L * f n) : f 0 = 0 := by
  have hL0 : 0 ≤ L := (zero_lt_one.trans hL).le
  have hformula (n : ℕ) : f n = ENNReal.ofReal L ^ n * f 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [hstep, ih, pow_succ]; ac_rfl
  by_contra hzero
  have hfinite : f 0 ≠ ⊤ := ne_top_of_le_ne_top hB.ne (hbound 0)
  have hpos : 0 < (f 0).toReal := ENNReal.toReal_pos hzero hfinite
  apply (Filter.not_bddAbove_of_tendsto_atTop (tendsto_pow_atTop_atTop_of_one_lt hL))
  refine ⟨B.toReal / (f 0).toReal, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hle := ENNReal.toReal_mono hB.ne (hbound n)
  rw [hformula, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hL0] at hle
  exact (le_div_iff₀ hpos).mpr hle


/-- The horizontal and vertical components of a uniformly bounded
bilateral orbit both vanish when their factors are reciprocal. -/
theorem ennreal_bounded_reciprocal_components_zero
    {L : ℝ} (hL : 1 < L) (H V : ℤ → ℝ≥0∞) {B : ℝ≥0∞} (hB : B < ⊤)
    (hH : ∀ j, H j ≤ B) (hV : ∀ j, V j ≤ B)
    (hHstep : ∀ j, H (j + 1) = ENNReal.ofReal L * H j)
    (hVstep : ∀ j, V (j + 1) = (ENNReal.ofReal L)⁻¹ * V j) :
    H 0 = 0 ∧ V 0 = 0 := by
  have ha : ENNReal.ofReal L ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact zero_lt_one.trans hL
  constructor
  · exact ennreal_zero_of_bounded_expanding_recurrence hL
      (fun n => H (n : ℤ)) hB (fun n => hH n) (fun n => by
        simpa only [Nat.cast_add, Nat.cast_one] using hHstep (n : ℤ))
  · apply ennreal_zero_of_bounded_expanding_recurrence hL
      (fun n => V (-(n : ℤ))) hB (fun n => hV (-(n : ℤ)))
    intro n
    have hh := hVstep (-((n + 1 : ℕ) : ℤ))
    have he : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by omega
    rw [he] at hh
    calc
      V (-((n + 1 : ℕ) : ℤ)) = ENNReal.ofReal L *
          ((ENNReal.ofReal L)⁻¹ * V (-((n + 1 : ℕ) : ℤ))) :=
        (ENNReal.mul_inv_cancel_left ha ENNReal.ofReal_ne_top).symm
      _ = ENNReal.ofReal L * V (-(n : ℤ)) := congrArg (ENNReal.ofReal L * ·) hh.symm

end LowDimensionalTopology.Geometry.Teichmuller
