/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Products.DiagonalCrossingTraceRecurrence

/-! The actual crossing coefficient gives a nondegenerate four-word
length recurrence. Both product lengths are strictly less than the sum
of the original two full translation lengths; matrix signs are unrestricted.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic

set_option maxHeartbeats 500000 in
/-- A genuine normalized crossing pair has an exact cosine recurrence
whose larger product length is strictly below the sum of the original lengths. -/
theorem diagonal_crossing_length_recurrence
    (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : 0 < A 0 1 * A 1 0) (hB01 : B 0 1 = 0) (hB10 : B 1 0 = 0)
    (hBexp : 1 < B 0 0 ^ 2) :
    let T := fun D : Matrix.SpecialLinearGroup (Fin 2) ℝ => hTranslationLength (hSLIsometry D)
    Real.cosh (T (A * B) / 2) + Real.cosh (T (A * B⁻¹) / 2) =
      2 * Real.cosh (T A / 2) * Real.cosh (T B / 2) ∧
      max (T (A * B)) (T (A * B⁻¹)) < T A + T B := by
  let T := fun D : Matrix.SpecialLinearGroup (Fin 2) ℝ => hTranslationLength (hSLIsometry D)
  obtain ⟨htA, htB, htP, htM, hrec⟩ :=
    diagonal_crossing_absolute_trace_recurrence A B hA hB01 hB10 hBexp
  have hne (D : Matrix.SpecialLinearGroup (Fin 2) ℝ) (ht : 4 < (Matrix.trace D.val) ^ 2) :
      realSLMobius D ≠ 1 := by
    intro he
    have hh := hSL_trace_sq_of_projection_one D he
    linarith
  have hpos (D : Matrix.SpecialLinearGroup (Fin 2) ℝ) (ht : 4 < (Matrix.trace D.val) ^ 2) :
      0 < T D := hHyperbolic_translationLength_pos D (hne D ht) ht
  have htrace (D : Matrix.SpecialLinearGroup (Fin 2) ℝ) (ht : 4 < (Matrix.trace D.val) ^ 2) :
      |Matrix.trace D.val| / 2 = Real.cosh (T D / 2) :=
    hHyperbolic_translation_abs_trace D (hne D ht) ht
  have htrace2 (D : Matrix.SpecialLinearGroup (Fin 2) ℝ) (ht : 4 < (Matrix.trace D.val) ^ 2) :
      |Matrix.trace D.val| = 2 * Real.cosh (T D / 2) := by linarith [htrace D ht]
  have hmean : Real.cosh (T (A * B) / 2) + Real.cosh (T (A * B⁻¹) / 2) =
      2 * Real.cosh (T A / 2) * Real.cosh (T B / 2) := by
    rw [htrace2 A htA, htrace2 B htB, htrace2 (A * B) htP, htrace2 (A * B⁻¹) htM] at hrec
    nlinarith
  have hdA : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using A.det_coe
  have hdB : B 0 0 * B 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, hB01, hB10, mul_zero, sub_zero] using B.det_coe
  have htrAsq : (A 0 0 + A 1 1) ^ 2 = 4 * Real.cosh (T A / 2) ^ 2 := by
    have h := congrArg (fun x : ℝ => x ^ 2) (htrace2 A htA)
    rw [Matrix.trace_fin_two] at h
    nlinarith [sq_abs (A 0 0 + A 1 1)]
  have htrBsq : (B 0 0 + B 1 1) ^ 2 = 4 * Real.cosh (T B / 2) ^ 2 := by
    have h := congrArg (fun x : ℝ => x ^ 2) (htrace2 B htB)
    rw [Matrix.trace_fin_two] at h
    nlinarith [sq_abs (B 0 0 + B 1 1)]
  have hsA : 0 < Real.sinh (T A / 2) := Real.sinh_pos_iff.mpr (by linarith [hpos A htA])
  have hsB : 0 < Real.sinh (T B / 2) := Real.sinh_pos_iff.mpr (by linarith [hpos B htB])
  have hdiffA : |A 0 0 - A 1 1| / 2 < Real.sinh (T A / 2) := by
    apply (sq_lt_sq₀ (by positivity) hsA.le).mp
    nlinarith [Real.cosh_sq_sub_sinh_sq (T A / 2), sq_abs (A 0 0 - A 1 1)]
  have hdiffB : |B 0 0 - B 1 1| / 2 = Real.sinh (T B / 2) := by
    apply (sq_eq_sq₀ (by positivity) hsB.le).mp
    nlinarith [Real.cosh_sq_sub_sinh_sq (T B / 2), sq_abs (B 0 0 - B 1 1)]
  let Z := (Matrix.trace A.val / 2) * (Matrix.trace B.val / 2)
  let W := ((A 0 0 - A 1 1) / 2) * ((B 0 0 - B 1 1) / 2)
  have hZ : |Z| = Real.cosh (T A / 2) * Real.cosh (T B / 2) := by
    dsimp [Z]
    rw [abs_mul, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), htrace A htA, htrace B htB]
  have hW : |W| < Real.sinh (T A / 2) * Real.sinh (T B / 2) := by
    dsimp [W]
    rw [abs_mul, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), hdiffB]
    exact mul_lt_mul_of_pos_right hdiffA hsB
  have hp : Matrix.trace (A * B).val / 2 = Z + W := by
    dsimp [Z, W]
    simp only [Matrix.trace_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, hB01, hB10, mul_zero, zero_add, add_zero]
    ring
  have hm : Matrix.trace (A * B⁻¹).val / 2 = Z - W := by
    dsimp [Z, W]
    simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      hB01, hB10]
    ring
  have hbound (D : Matrix.SpecialLinearGroup (Fin 2) ℝ)
      (hD : |Matrix.trace D.val / 2| ≤ |Z| + |W|) :
      |Matrix.trace D.val| / 2 < Real.cosh (T A / 2 + T B / 2) := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hD
    rw [Real.cosh_add]
    rw [hZ] at hD
    linarith
  have hP := hbound (A * B) (by rw [hp]; exact abs_add_le Z W)
  have hM := hbound (A * B⁻¹) (by
    rw [hm]
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le Z (-W))
  have hlength (D : Matrix.SpecialLinearGroup (Fin 2) ℝ) (ht : 4 < (Matrix.trace D.val) ^ 2)
      (hb : |Matrix.trace D.val| / 2 < Real.cosh (T A / 2 + T B / 2)) : T D < T A + T B := by
    rw [htrace D ht] at hb
    have h := Real.cosh_lt_cosh.mp hb
    rw [abs_of_pos (by linarith [hpos D ht]), abs_of_pos (by linarith [hpos A htA, hpos B htB])] at h
    linarith
  exact ⟨hmean, max_lt_iff.mpr ⟨hlength (A * B) htP hP, hlength (A * B⁻¹) htM hM⟩⟩

end LowDimensionalTopology.Geometry.Hyperbolic
