module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PositiveDisjointAxisProduct
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.Pencils.PencilRatioClassification

/-! The coherent negative off-diagonal matrices produced by actual positive
twist crossings have the same disjoint-axis length growth as positive matrices. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- The actual product of two positive-diagonal, negative-off-diagonal
matrices has the same strict entry signs. -/
theorem coherent_negative_product_signs
    (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : 0 < A 0 0 ∧ 0 < A 1 1 ∧ A 0 1 < 0 ∧ A 1 0 < 0)
    (hB : 0 < B 0 0 ∧ 0 < B 1 1 ∧ B 0 1 < 0 ∧ B 1 0 < 0) :
    0 < (A * B) 0 0 ∧ 0 < (A * B) 1 1 ∧ (A * B) 0 1 < 0 ∧ (A * B) 1 0 < 0 := by
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨add_pos (mul_pos hA.1 hB.1) (mul_pos_of_neg_of_neg hA.2.2.1 hB.2.2.2),
    add_pos (mul_pos_of_neg_of_neg hA.2.2.2 hB.2.2.1) (mul_pos hA.2.1 hB.2.1),
    add_neg (mul_neg_of_pos_of_neg hA.1 hB.2.2.1) (mul_neg_of_neg_of_pos hA.2.2.1 hB.2.1),
    add_neg (mul_neg_of_neg_of_pos hA.2.2.2 hB.1) (mul_neg_of_pos_of_neg hA.2.1 hB.2.2.2)⟩

private theorem inverse_positive_of_coherent_negative
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : 0 < A 0 0 ∧ 0 < A 1 1 ∧ A 0 1 < 0 ∧ A 1 0 < 0) :
    ∀ i j, 0 < A⁻¹ i j := by
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] using hA.2.1
  · simpa [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] using neg_pos.mpr hA.2.2.1
  · simpa [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] using neg_pos.mpr hA.2.2.2
  · simpa [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] using hA.1

set_option backward.isDefEq.respectTransparency false in
/-- Coherent actual negative off-diagonal translations on two genuinely
disjoint axes have product length at least their full length sum. -/
theorem hTranslationLength_add_le_coherent_negative_disjoint_product
    (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : realSLMobius A ≠ 1) (hB : realSLMobius B ≠ 1)
    (htA : 4 < (Matrix.trace A.val) ^ 2) (htB : 4 < (Matrix.trace B.val) ^ 2)
    (hAsign : 0 < A 0 0 ∧ 0 < A 1 1 ∧ A 0 1 < 0 ∧ A 1 0 < 0)
    (hBsign : 0 < B 0 0 ∧ 0 < B 1 1 ∧ B 0 1 < 0 ∧ B 1 0 < 0)
    (hdis : (hHyperbolicAxis A hA htA).HDisjoint (hHyperbolicAxis B hB htB)) :
    hTranslationLength (hSLIsometry A) + hTranslationLength (hSLIsometry B) ≤
      hTranslationLength (hSLIsometry (A * B)) := by
  have hAi : realSLMobius A⁻¹ ≠ 1 := by simpa only [map_inv] using inv_ne_one.mpr hA
  have hBi : realSLMobius B⁻¹ ≠ 1 := by simpa only [map_inv] using inv_ne_one.mpr hB
  have htAi : 4 < (Matrix.trace A⁻¹.val) ^ 2 := by rwa [hSL_trace_inverse]
  have htBi : 4 < (Matrix.trace B⁻¹.val) ^ 2 := by rwa [hSL_trace_inverse]
  have hiDis : (hHyperbolicAxis A⁻¹ hAi htAi).HDisjoint (hHyperbolicAxis B⁻¹ hBi htBi) := by
    rw [hHyperbolicAxis_inverse A hA htA, hHyperbolicAxis_inverse B hB htB]
    exact hdis
  have h := hTranslationLength_add_le_positive_disjoint_product A⁻¹ B⁻¹ hAi hBi htAi htBi
    (inverse_positive_of_coherent_negative A hAsign) (inverse_positive_of_coherent_negative B hBsign) hiDis
  rw [hSL_translationLength_inverse, hSL_translationLength_inverse,
    show A⁻¹ * B⁻¹ = (B * A)⁻¹ by group, hSL_translationLength_inverse] at h
  have hBA : hTranslationLength (hSLIsometry (B * A)) = hTranslationLength (hSLIsometry (A * B)) := by
    have he := hSL_translationLength_conjugation (A * B) A⁻¹
    rw [inv_inv, show A⁻¹ * (A * B) * A = B * A by group] at he
    exact he
  rwa [hBA] at h

set_option backward.isDefEq.respectTransparency false in
/-- A coherent actual hyperbolic matrix has an axis meeting the vertical
line. This remains true for the whole ordered product, by the entry-sign law. -/
theorem hHyperbolicAxis_meets_vertical_of_coherent_negative
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : realSLMobius A ≠ 1) (htA : 4 < (Matrix.trace A.val) ^ 2)
    (hAsign : 0 < A 0 0 ∧ 0 < A 1 1 ∧ A 0 1 < 0 ∧ A 1 0 < 0) :
    ∃ p : ℍ, p ∈ (hHyperbolicAxis A hA htA).carrier ∧ p.re = 0 := by
  have hAi : realSLMobius A⁻¹ ≠ 1 := by simpa only [map_inv] using inv_ne_one.mpr hA
  have htAi : 4 < (Matrix.trace A⁻¹.val) ^ 2 := by rwa [hSL_trace_inverse]
  have hpos := inverse_positive_of_coherent_negative A hAsign
  obtain ⟨c, r, hr, haxis, hc⟩ := hHyperbolicAxis_circle_containing_zero_of_positive_entries
    A⁻¹ hAi htAi (hpos 0 1) (hpos 1 0)
  obtain ⟨p, hp, hpre⟩ := circle_exists_point_real_part c r hr 0 (by simpa only [zero_sub, abs_neg] using hc)
  refine ⟨p, ?_, hpre⟩
  rw [← hHyperbolicAxis_inverse A hA htA, haxis]
  exact hp

end LowDimensionalTopology.Geometry.Hyperbolic
