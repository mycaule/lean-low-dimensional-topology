/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.PantsPeripheralDiagonalNormalization
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Mobius Fuchsian

/-- Positive real traces remove the sign ambiguity between actual SL lifts. -/
theorem realSL_positive_trace_eq_of_projection_eq
    (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : 0 < Matrix.trace A.val) (hB : 0 < Matrix.trace B.val)
    (he : realSLMobius A = realSLMobius B) : A = B := by
  rcases (realSLMobius_eq_iff_sign A B).mp he with h | h
  · exact h.symm
  · rw [h, Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg] at hB
    linarith

/-- A hyperbolic positive-trace period has an actual positive logarithmic
SL normal form, rather than merely the same projective action. -/
theorem realSL_positive_trace_exact_log_normal_form
    (D : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (htr : 0 < Matrix.trace D.val) (ht : 4 < (Matrix.trace D.val) ^ 2) :
    ∃ (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (t : ℝ),
      0 < t ∧ Q * D * Q⁻¹ = hLogDilationSL t := by
  have hD : realSLMobius D ≠ 1 := by
    intro h
    have hsq := hSL_trace_sq_of_projection_one D h
    linarith
  obtain ⟨Q, t, htp, he⟩ := realSLMobius_hyperbolic_positive_log_normal_form D
    ((realSLMobius_hyperbolic_iff D hD).mpr ht)
  refine ⟨Q, t, htp, realSL_positive_trace_eq_of_projection_eq _ _ ?_ ?_ he⟩
  · rwa [hSL_trace_conjugation]
  · simpa [hLogDilationSL, Matrix.trace_fin_two] using add_pos (Real.exp_pos t) (Real.exp_pos (-t))

/-- The same coherent pair, or its simultaneous inverse pair, admits one
actual conformal coordinate with a contraction first diagonal and a positive
lower-left coefficient for the second period. No positional input is needed. -/
theorem pantsPeripheral_exists_contraction_positive_frame
    (D A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (htrD : 0 < Matrix.trace D.val) (htD : 4 < (Matrix.trace D.val) ^ 2)
    (htrA : 0 < Matrix.trace A.val) (htA : 4 < (Matrix.trace A.val) ^ 2)
    (hprod : Matrix.trace (A * D).val < 0) :
    ∃ (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (κ : ℝ) (hκ : 1 < κ)
      (B : Matrix.SpecialLinearGroup (Fin 2) ℝ),
      ((Q * D * Q⁻¹ = pantsPositiveDiagonal κ (by linarith) ∧ B = Q * A * Q⁻¹) ∨
        (Q * D⁻¹ * Q⁻¹ = pantsPositiveDiagonal κ (by linarith) ∧ B = Q * A⁻¹ * Q⁻¹)) ∧
      0 < B 1 0 ∧ Matrix.trace B.val = Matrix.trace A.val ∧
      0 < Matrix.trace B.val ∧ 4 < (Matrix.trace B.val) ^ 2 ∧
      Matrix.trace (B * pantsPositiveDiagonal κ (by linarith)).val < 0 := by
  obtain ⟨Q, t, ht, hD⟩ := realSL_positive_trace_exact_log_normal_form D htrD htD
  let C := Q * A * Q⁻¹
  have htrC : Matrix.trace C.val = Matrix.trace A.val := hSL_trace_conjugation A Q
  have hprodC : Matrix.trace (C * hLogDilationSL t).val < 0 := by
    have he : C * hLogDilationSL t = Q * (A * D) * Q⁻¹ := by rw [← hD]; dsimp only [C]; group
    rwa [he, hSL_trace_conjugation]
  have hsum : 0 < C 0 0 + C 1 1 := by
    rw [← Matrix.trace_fin_two, htrC]
    exact htrA
  have hprodEntries : C 0 0 * Real.exp t + C 1 1 * Real.exp (-t) < 0 := by
    change Matrix.trace (C.val * !![Real.exp t, 0; 0, Real.exp (-t)]) < 0 at hprodC
    simpa [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] using hprodC
  have hediff : 0 < Real.exp t - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have h00 : C 0 0 < 0 := by
    by_contra hn
    have hv := mul_pos hsum (Real.exp_pos (-t))
    have hw := mul_nonneg (le_of_not_gt hn) hediff.le
    nlinarith
  have h11 : 0 < C 1 1 := by linarith
  have hdet := C.property
  rw [Matrix.det_fin_two] at hdet
  have hbc : C 0 1 * C 1 0 < 0 := by nlinarith [mul_neg_of_neg_of_pos h00 h11]
  have hcne : C 1 0 ≠ 0 := by intro h; rw [h, mul_zero] at hbc; linarith
  let κ := Real.exp t
  have hκ : 1 < κ := Real.one_lt_exp_iff.mpr ht
  have hκpos : 0 < κ := Real.exp_pos t
  have hi : (hLogDilationSL t)⁻¹ = pantsPositiveDiagonal κ hκpos := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change (Matrix.adjugate !![Real.exp t, 0; 0, Real.exp (-t)]) i j =
      (!![(Real.exp t)⁻¹, 0; 0, Real.exp t] : Matrix (Fin 2) (Fin 2) ℝ) i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.adjugate_fin_two, Real.exp_neg]
  rcases lt_or_gt_of_ne hcne with hc | hc
  · let B := C⁻¹
    have hB10 : 0 < B 1 0 := by
      change 0 < (Matrix.adjugate C.val) 1 0
      simpa [Matrix.adjugate_fin_two] using neg_pos.mpr hc
    have hBD : Q * D⁻¹ * Q⁻¹ = pantsPositiveDiagonal κ hκpos := by
      rw [← hi, ← hD]
      group
    have hBdef : B = Q * A⁻¹ * Q⁻¹ := by dsimp only [B, C]; group
    have hBtrace : Matrix.trace B.val = Matrix.trace A.val := by
      dsimp only [B]
      rw [hSL_trace_inverse, htrC]
    have hpB : Matrix.trace (B * pantsPositiveDiagonal κ hκpos).val < 0 := by
      rw [← hi]
      have he : B * (hLogDilationSL t)⁻¹ = (hLogDilationSL t * C)⁻¹ := by dsimp only [B]; group
      rw [he, hSL_trace_inverse]
      have hetrace : Matrix.trace (hLogDilationSL t * C).val = Matrix.trace (C * hLogDilationSL t).val :=
        Matrix.trace_mul_comm _ _
      rwa [hetrace]
    exact ⟨Q, κ, hκ, B, Or.inr ⟨hBD, hBdef⟩, hB10, hBtrace,
      hBtrace.symm ▸ htrA, hBtrace.symm ▸ htA, hpB⟩
  · let S := hRotationSL 0 1 (by norm_num)
    let B := S * C * S⁻¹
    have hb : C 0 1 < 0 := by nlinarith
    have hB10 : B 1 0 = -C 0 1 := by
      change (((!![(0 : ℝ), 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * C.val *
        (Matrix.adjugate (!![(0 : ℝ), 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ))) :
        Matrix (Fin 2) (Fin 2) ℝ) 1 0 = -C 0 1
      norm_num [Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    have hSD : S * hLogDilationSL t * S⁻¹ = pantsPositiveDiagonal κ hκpos := by
      dsimp only [S]
      rw [hLogDilationSL_rotation_conjugation]
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      change (!![Real.exp (-t), 0; 0, Real.exp (- -t)] : Matrix (Fin 2) (Fin 2) ℝ) i j =
        (!![(Real.exp t)⁻¹, 0; 0, Real.exp t] : Matrix (Fin 2) (Fin 2) ℝ) i j
      fin_cases i <;> fin_cases j <;> norm_num [Real.exp_neg]
    have hQD : (S * Q) * D * (S * Q)⁻¹ = pantsPositiveDiagonal κ hκpos := by
      rw [← hSD, ← hD]
      group
    have hBdef : B = (S * Q) * A * (S * Q)⁻¹ := by dsimp only [B, C]; group
    have hBtrace : Matrix.trace B.val = Matrix.trace A.val := by
      dsimp only [B]
      rw [hSL_trace_conjugation, htrC]
    have hpB : Matrix.trace (B * pantsPositiveDiagonal κ hκpos).val < 0 := by
      rw [← hSD]
      have he : B * (S * hLogDilationSL t * S⁻¹) = S * (C * hLogDilationSL t) * S⁻¹ := by
        dsimp only [B]
        group
      rwa [he, hSL_trace_conjugation]
    exact ⟨S * Q, κ, hκ, B, Or.inl ⟨hQD, hBdef⟩, hB10 ▸ neg_pos.mpr hb,
      hBtrace, hBtrace.symm ▸ htrA, hBtrace.symm ▸ htA, hpB⟩

end LowDimensionalTopology.Geometry.Hyperbolic
