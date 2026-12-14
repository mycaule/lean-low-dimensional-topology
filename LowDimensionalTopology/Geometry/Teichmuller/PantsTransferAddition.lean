/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsReturnGapCost

/-! Exact elimination of a common crossing clock in two adjacent hyperbolic lengths. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

open Real


/-- Coefficients of twice the hyperbolic cosine as one endpoint
varies. The positive cross term records the side of the cuff. -/
structure CuffDistanceProfile where
  p : ℝ
  q : ℝ
  h : ℝ
  hp : 0 < p
  hq : 0 < q
  hh : 0 < h
  relation : p * q = 1 + h ^ 2

namespace CuffDistanceProfile

variable (A B : CuffDistanceProfile)

def len (z : ℝ) := arcosh ((A.p * exp z + A.q * exp (-z)) / 2)
def slope (z : ℝ) := A.p * exp z - A.q * exp (-z)

theorem product (z : ℝ) : A.p * exp z * (A.q * exp (-z)) = 1 + A.h ^ 2 := by
  rw [mul_mul_mul_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one, A.relation]

theorem bound (z : ℝ) : 1 ≤ (A.p * exp z + A.q * exp (-z)) / 2 := by
  have hp := mul_pos A.hp (exp_pos z)
  have hq := mul_pos A.hq (exp_pos (-z))
  nlinarith [A.product z, sq_nonneg (A.p * exp z - A.q * exp (-z)), sq_nonneg A.h]

theorem nonneg (z : ℝ) : 0 ≤ A.len z := arcosh_nonneg (A.bound z)

theorem cosh_len (z : ℝ) : 2 * cosh (A.len z) = A.p * exp z + A.q * exp (-z) := by
  rw [len, cosh_arcosh (A.bound z)]
  ring

theorem sinh_len (z : ℝ) : (2 * sinh (A.len z)) ^ 2 = A.slope z ^ 2 + (2 * A.h) ^ 2 := by
  rw [mul_pow, sinh_sq, mul_sub, ← mul_pow, A.cosh_len]
  unfold slope
  nlinarith [A.product z]

private theorem join_square (z : ℝ) :
    (4 * sinh (A.len z) * sinh (B.len z)) ^ 2 -
      (4 * A.h * B.h - A.slope z * B.slope z) ^ 2 =
      4 * (B.h * A.slope z + A.h * B.slope z) ^ 2 := by
  rw [show 4 * sinh (A.len z) * sinh (B.len z) =
    2 * sinh (A.len z) * (2 * sinh (B.len z)) by ring, mul_pow, A.sinh_len, B.sinh_len]
  ring

private theorem join_cosh (z : ℝ) :
    2 * (2 * cosh (A.len z + B.len z) - (A.p * B.q + A.q * B.p + 2 * A.h * B.h)) =
      4 * sinh (A.len z) * sinh (B.len z) - (4 * A.h * B.h - A.slope z * B.slope z) := by
  have he : 2 * cosh (A.len z) * (2 * cosh (B.len z)) - A.slope z * B.slope z =
      2 * (A.p * B.q + A.q * B.p) := by
    rw [A.cosh_len, B.cosh_len, slope, slope, exp_neg]
    field_simp
    ring
  rw [cosh_add]
  linarith

theorem add_lower (z : ℝ) :
    A.p * B.q + A.q * B.p + 2 * A.h * B.h ≤ 2 * cosh (A.len z + B.len z) := by
  have hs := sinh_nonneg_iff.mpr (A.nonneg z)
  have ht := sinh_nonneg_iff.mpr (B.nonneg z)
  have he : 4 * A.h * B.h - A.slope z * B.slope z ≤ 4 * sinh (A.len z) * sinh (B.len z) := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [A.join_square B z, sq_nonneg (B.h * A.slope z + A.h * B.slope z)]
  linarith [A.join_cosh B z]

private theorem exists_balanced :
    ∃ z : ℝ, B.h * A.slope z + A.h * B.slope z = 0 := by
  let r := B.h * A.p + A.h * B.p
  let s := B.h * A.q + A.h * B.q
  have hr : 0 < r := add_pos (mul_pos B.hh A.hp) (mul_pos A.hh B.hp)
  have hs : 0 < s := add_pos (mul_pos B.hh A.hq) (mul_pos A.hh B.hq)
  let z := log (s / r) / 2
  have he : exp z * exp z = s / r := by
    rw [← exp_add, show z + z = log (s / r) by unfold z; ring, exp_log (by positivity)]
  refine ⟨z,?_⟩
  apply mul_right_cancel₀ (exp_pos z).ne'
  calc
    _ = r * (exp z * exp z) - s := by
      unfold slope r s
      rw [exp_neg]
      field_simp
      ring
    _ = _ := by rw [he, mul_div_cancel₀ _ hr.ne', sub_self, zero_mul]

theorem add_attained :
    ∃ z : ℝ, 2 * cosh (A.len z + B.len z) = A.p * B.q + A.q * B.p + 2 * A.h * B.h := by
  obtain ⟨z,hz⟩ := A.exists_balanced B
  have hnp : A.slope z * B.slope z ≤ 0 := by
    apply nonpos_of_mul_nonpos_left _ A.hh
    nlinarith only [congrArg (· * A.slope z) hz, mul_nonneg B.hh.le (sq_nonneg (A.slope z))]
  have hs := sinh_nonneg_iff.mpr (A.nonneg z)
  have ht := sinh_nonneg_iff.mpr (B.nonneg z)
  have he := A.join_square B z
  rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_eq_zero,
    sq_eq_sq₀ (by positivity) (sub_nonneg.mpr (hnp.trans (by have := A.hh; have := B.hh; positivity)))] at he
  exact ⟨z,by linarith [A.join_cosh B z]⟩

end CuffDistanceProfile

end LowDimensionalTopology.Geometry.Teichmuller
