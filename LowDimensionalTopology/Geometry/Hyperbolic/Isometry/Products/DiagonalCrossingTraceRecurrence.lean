/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Products.IntersectingHyperbolicProducts

/-! A diagonal normalized generator and a genuinely crossing generator
have a sign-independent absolute trace recurrence. Both product words
remain hyperbolic, and the original determinant-one signs are unrestricted.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Hyperbolic

private theorem abs_add_of_mul_pos {x y : ℝ} (hxy : 0 < x * y) :
    |x + y| = |x| + |y| := by
  rcases mul_pos_iff.mp hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [abs_of_pos hx, abs_of_pos hy, abs_of_pos (add_pos hx hy)]
  · rw [abs_of_neg hx, abs_of_neg hy, abs_of_neg (add_neg hx hy)]
    ring

private theorem crossing_diagonal_product_trace_sq
    (x w u v : ℝ) (hxw : 1 < x * w) (huv : u * v = 1) :
    4 < (x * u + w * v) ^ 2 := by
  have he : (x * u + w * v) ^ 2 = (x * u - w * v) ^ 2 + 4 * (x * w) := by
    calc
      _ = (x * u - w * v) ^ 2 + 4 * (x * w) * (u * v) := by ring
      _ = _ := by rw [huv, mul_one]
  rw [he]
  nlinarith [sq_nonneg (x * u - w * v)]

/-- The actual normalized crossing coefficient yields hyperbolicity
and the exact absolute trace recurrence for the four original words. -/
theorem diagonal_crossing_absolute_trace_recurrence
    (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : 0 < A 0 1 * A 1 0) (hB01 : B 0 1 = 0) (hB10 : B 1 0 = 0)
    (hBexp : 1 < B 0 0 ^ 2) :
    4 < (Matrix.trace A.val) ^ 2 ∧ 4 < (Matrix.trace B.val) ^ 2 ∧
      4 < (Matrix.trace (A * B).val) ^ 2 ∧ 4 < (Matrix.trace (A * B⁻¹).val) ^ 2 ∧
      |Matrix.trace (A * B).val| + |Matrix.trace (A * B⁻¹).val| =
        |Matrix.trace A.val| * |Matrix.trace B.val| := by
  have hdA : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using A.det_coe
  have hxw : 1 < A 0 0 * A 1 1 := by linarith
  have hdB : B 0 0 * B 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, hB01, hB10, mul_zero, sub_zero] using B.det_coe
  have htA : 4 < (Matrix.trace A.val) ^ 2 := by
    rw [Matrix.trace_fin_two]
    nlinarith [sq_nonneg (A 0 0 - A 1 1)]
  have hBne : B 0 0 ≠ B 1 1 := by
    intro he
    rw [← he] at hdB
    nlinarith
  have htB : 4 < (Matrix.trace B.val) ^ 2 := by
    rw [Matrix.trace_fin_two]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hBne)]
  have hp : Matrix.trace (A * B).val = A 0 0 * B 0 0 + A 1 1 * B 1 1 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, hB01, hB10]
  have hm : Matrix.trace (A * B⁻¹).val = A 0 0 * B 1 1 + A 1 1 * B 0 0 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      hB01, hB10]
  have hplus : 4 < (Matrix.trace (A * B).val) ^ 2 := by
    rw [hp]
    exact crossing_diagonal_product_trace_sq _ _ _ _ hxw hdB
  have hminus : 4 < (Matrix.trace (A * B⁻¹).val) ^ 2 := by
    rw [hm]
    exact crossing_diagonal_product_trace_sq _ _ _ _ hxw (by nlinarith [hdB])
  have hpq : 0 < Matrix.trace (A * B).val * Matrix.trace (A * B⁻¹).val := by
    rw [hp, hm]
    have he : (A 0 0 * B 0 0 + A 1 1 * B 1 1) * (A 0 0 * B 1 1 + A 1 1 * B 0 0) =
        (A 0 0 ^ 2 + A 1 1 ^ 2) + (A 0 0 * A 1 1) * (B 0 0 ^ 2 + B 1 1 ^ 2) := by
      calc
        _ = (A 0 0 ^ 2 + A 1 1 ^ 2) * (B 0 0 * B 1 1) +
          (A 0 0 * A 1 1) * (B 0 0 ^ 2 + B 1 1 ^ 2) := by ring
        _ = _ := by rw [hdB, mul_one]
    rw [he]
    have hfirst : 0 ≤ A 0 0 ^ 2 + A 1 1 ^ 2 := by positivity
    have hsecond : 0 < (A 0 0 * A 1 1) * (B 0 0 ^ 2 + B 1 1 ^ 2) :=
      mul_pos (lt_trans zero_lt_one hxw) (by nlinarith [sq_nonneg (B 1 1)])
    linarith
  refine ⟨htA, htB, hplus, hminus, ?_⟩
  rw [← abs_add_of_mul_pos hpq, hSL_trace_product_add_inverse, abs_mul]

end LowDimensionalTopology.Geometry.Hyperbolic
