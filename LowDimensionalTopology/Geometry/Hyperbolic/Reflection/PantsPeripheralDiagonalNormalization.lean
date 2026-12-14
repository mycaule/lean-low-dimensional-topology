/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.PantsPeripheralTraceSign
public import LowDimensionalTopology.Geometry.Fuchsian.Displacement.EllipticFree.EllipticFreeDisplacementBounds
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Mobius Fuchsian

/-- A genuine positive determinant-one contraction diagonal. -/
def pantsPositiveDiagonal (s : ℝ) (hs : 0 < s) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![s⁻¹, 0; 0, s], by simp [Matrix.det_fin_two, hs.ne']⟩

theorem pantsPositiveDiagonal_commute (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    Commute (pantsPositiveDiagonal s hs) (pantsPositiveDiagonal t ht) := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change ((!![s⁻¹, 0; 0, s] : Matrix (Fin 2) (Fin 2) ℝ) * !![t⁻¹, 0; 0, t]) i j =
    (!![t⁻¹, 0; 0, t] * !![s⁻¹, 0; 0, s]) i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem pantsPositiveDiagonal_conjugation (s : ℝ) (hs : 0 < s)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (pantsPositiveDiagonal s hs * A * (pantsPositiveDiagonal s hs)⁻¹).val =
      !![A 0 0, A 0 1 / s ^ 2; A 1 0 * s ^ 2, A 1 1] := by
  change ((!![s⁻¹, 0; 0, s] : Matrix (Fin 2) (Fin 2) ℝ) * A.val *
    Matrix.adjugate !![s⁻¹, 0; 0, s]) = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_two] <;> field_simp [hs.ne']

/-- Once the first actual period is a contraction diagonal, the negative
product trace derives the required signs of the second diagonal entries. -/
theorem pantsPeripheral_contraction_diagonal_signs
    (κ : ℝ) (hκ : 1 < κ) (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (htr : 0 < Matrix.trace A.val)
    (hp : Matrix.trace (A * pantsPositiveDiagonal κ (by linarith)).val < 0)
    (hc : 0 < A 1 0) : 0 < A 0 0 ∧ A 1 1 < 0 ∧ A 0 1 < 0 := by
  have hκpos : 0 < κ := by linarith
  have hdiff : 0 < κ - κ⁻¹ := by
    have hki : κ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hκ
    linarith
  have htrace : 0 < A 0 0 + A 1 1 := by simpa only [Matrix.trace_fin_two] using htr
  have hprod : A 0 0 * κ⁻¹ + A 1 1 * κ < 0 := by
    change Matrix.trace (A.val * !![κ⁻¹, 0; 0, κ]) < 0 at hp
    simpa [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] using hp
  have hd : A 1 1 < 0 := by
    by_contra hn
    have hv := mul_pos htrace (inv_pos.mpr hκpos)
    have hdv := mul_nonneg (le_of_not_gt hn) hdiff.le
    nlinarith
  have ha : 0 < A 0 0 := by linarith
  have hdet := A.property
  rw [Matrix.det_fin_two] at hdet
  have hb : A 0 1 < 0 := by
    have had := mul_neg_of_pos_of_neg ha hd
    nlinarith
  exact ⟨ha, hd, hb⟩

/-- Positive diagonal scaling fixes the first period and puts the second
actual hyperbolic period at the required fixed point 1. Every sign and the
other fixed root in (0,1) follow from the negative coherent product trace. -/
theorem pantsPeripheral_normalize_second_by_positive_diagonal
    (κ : ℝ) (hκ : 1 < κ) (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (htr : 0 < Matrix.trace A.val) (ht : 4 < (Matrix.trace A.val) ^ 2)
    (hp : Matrix.trace (A * pantsPositiveDiagonal κ (by linarith)).val < 0)
    (hc : 0 < A 1 0) :
    ∃ (s : ℝ) (hs : 0 < s),
      let B := pantsPositiveDiagonal s hs * A * (pantsPositiveDiagonal s hs)⁻¹
      B 0 0 + B 0 1 = B 1 0 + B 1 1 ∧ 1 < B 1 0 + B 1 1 ∧
      0 < B 1 0 ∧ 0 < -(B 0 1) / B 1 0 ∧ -(B 0 1) / B 1 0 < 1 ∧
      0 < Matrix.trace B.val ∧
      Matrix.trace (B * pantsPositiveDiagonal κ (by linarith)).val < 0 := by
  obtain ⟨ha, hd, hb⟩ := pantsPeripheral_contraction_diagonal_signs κ hκ A htr hp hc
  let T := Matrix.trace A.val
  have hT : 2 < T := by dsimp only [T]; nlinarith
  have hdisc : 0 ≤ T ^ 2 - 4 := by dsimp only [T]; linarith
  let eta := (T + Real.sqrt (T ^ 2 - 4)) / 2
  have heta : 1 < eta := by dsimp only [eta]; nlinarith [Real.sqrt_nonneg (T ^ 2 - 4)]
  have hetapoly : eta ^ 2 - T * eta + 1 = 0 := by
    have hsq := Real.sq_sqrt hdisc
    dsimp only [eta]
    nlinarith
  let v := (eta - A 1 1) / A 1 0
  have hv : 0 < v := div_pos (by linarith) hc
  let s := Real.sqrt v
  have hs : 0 < s := Real.sqrt_pos.mpr hv
  let B := pantsPositiveDiagonal s hs * A * (pantsPositiveDiagonal s hs)⁻¹
  have hBval : B.val = !![A 0 0, A 0 1 / v; A 1 0 * v, A 1 1] := by
    rw [pantsPositiveDiagonal_conjugation, Real.sq_sqrt hv.le]
  have h00 : B 0 0 = A 0 0 := congrFun (congrFun hBval 0) 0
  have h01 : B 0 1 = A 0 1 / v := congrFun (congrFun hBval 0) 1
  have h10 : B 1 0 = A 1 0 * v := congrFun (congrFun hBval 1) 0
  have h11 : B 1 1 = A 1 1 := congrFun (congrFun hBval 1) 1
  have hcv : A 1 0 * v = eta - A 1 1 := by dsimp only [v]; exact mul_div_cancel₀ _ hc.ne'
  have hrow1 : B 1 0 + B 1 1 = eta := by rw [h10, h11, hcv]; ring
  have hdet := A.property
  rw [Matrix.det_fin_two] at hdet
  have hrel : (A 0 0 - eta) * (eta - A 1 1) + A 0 1 * A 1 0 = 0 := by
    dsimp only [T] at hetapoly
    rw [Matrix.trace_fin_two] at hetapoly
    nlinarith
  have hrelv : (A 0 0 - eta) * v + A 0 1 = 0 := by
    dsimp only [v]
    field_simp [hc.ne']
    nlinarith [hrel]
  have hrow0 : B 0 0 + B 0 1 = eta := by
    rw [h00, h01]
    have hdiv : A 0 1 / v = eta - A 0 0 := (div_eq_iff hv.ne').mpr (by nlinarith [hrelv])
    rw [hdiv]
    ring
  have hB10 : 0 < B 1 0 := by rw [h10]; exact mul_pos hc hv
  have hB01 : B 0 1 < 0 := by rw [h01]; exact div_neg_of_neg_of_pos hb hv
  have hBdet := B.property
  rw [Matrix.det_fin_two] at hBdet
  have hsum : 0 < B 0 1 + B 1 0 := by
    by_contra hn
    have hn' : B 0 1 + B 1 0 ≤ 0 := le_of_not_gt hn
    have hm := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ eta) hn'
    have h00' : B 0 0 = eta - B 0 1 := by linarith
    have h11' : B 1 1 = eta - B 1 0 := by linarith
    rw [h00', h11'] at hBdet
    nlinarith
  have hrootpos : 0 < -(B 0 1) / B 1 0 := div_pos (neg_pos.mpr hB01) hB10
  have hrootlt : -(B 0 1) / B 1 0 < 1 := (div_lt_one hB10).mpr (by linarith)
  have htrB : 0 < Matrix.trace B.val := by dsimp only [B]; rwa [hSL_trace_conjugation]
  have hpB : Matrix.trace (B * pantsPositiveDiagonal κ (by linarith)).val < 0 := by
    have he : Matrix.trace (B * pantsPositiveDiagonal κ (by linarith)).val =
        Matrix.trace (A * pantsPositiveDiagonal κ (by linarith)).val := by
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_fin_two,
        Matrix.mul_apply, Fin.sum_univ_two]
      simp only [pantsPositiveDiagonal, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add]
      rw [h00, h11]
    rwa [he]
  exact ⟨s, hs, hrow0.trans hrow1.symm, hrow1.symm ▸ heta, hB10, hrootpos, hrootlt, htrB, hpB⟩

end LowDimensionalTopology.Geometry.Hyperbolic
