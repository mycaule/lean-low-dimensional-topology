module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.IntersectingCoverProductLength
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalParameterRigidity

/-!
# Positive matrices with disjoint axes add their translation lengths

Strictly positive matrix entries specify the same attractive direction along
two disjoint geodesics crossing the imaginary axis. Their actual product has
translation length at least the sum of the two original translation lengths.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Hyperbolic

set_option backward.isDefEq.respectTransparency false in
/-- Positive off-diagonal entries force the actual axis to be a semicircle
whose two ideal endpoints straddle zero. -/
theorem hHyperbolicAxis_circle_containing_zero_of_positive_entries
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : realSLMobius A ≠ 1) (htA : 4 < (Matrix.trace A.val) ^ 2)
    (h01 : 0 < A 0 1) (h10 : 0 < A 1 0) :
    ∃ (c r : ℝ) (hr : 0 < r),
      hHyperbolicAxis A hA htA = HalfPlaneLine.circle c r hr ∧ |c| < r := by
  let L := hHyperbolicAxis A hA htA
  have hfixed : ∀ p ∈ L.idealEndpoints, (realSLMobius A).val p = p := by
    rw [show L = hHyperbolicAxis A hA htA from rfl, hHyperbolicAxis_idealEndpoints]
    exact fun _ h => h
  have hdecomp := hSL_axis_reflection_decomposition A L hfixed
  cases hL : L with
  | vertical c =>
    rw [hL] at hdecomp
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) hdecomp
    simp [HalfPlaneLine.reflectionMatrix, verticalReflectionMatrix,
      Matrix.smul_apply, hAxisReflectionCoefficient] at h
    linarith
  | circle c r hr =>
    refine ⟨c, r, hr, hL, ?_⟩
    rw [hL] at hdecomp
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hdecomp
    simp [HalfPlaneLine.reflectionMatrix, circleReflectionMatrix,
      Matrix.smul_apply, hAxisReflectionCoefficient] at h
    have hs : c ^ 2 < r ^ 2 := by nlinarith
    exact (sq_lt_sq₀ (abs_nonneg c) hr.le).mp (by simpa only [sq_abs] using hs)

set_option backward.isDefEq.respectTransparency false in
/-- Disjoint semicircles that both straddle zero have positive signed
pairing. This excludes the opposite-arrow branch of the product formula. -/
theorem hAxisPairing_ge_one_of_disjoint_circles_containing_zero
    (c d r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hc : |c| < r) (hd : |d| < s)
    (hdis : (HalfPlaneLine.circle c r hr).HDisjoint (HalfPlaneLine.circle d s hs)) :
    1 ≤ hAxisPairing (HalfPlaneLine.circle c r hr) (HalfPlaneLine.circle d s hs) := by
  let L := HalfPlaneLine.circle c r hr
  let M := HalfPlaneLine.circle d s hs
  have habs : 1 ≤ |hAxisPairing L M| := by
    have he := (halfPlane_inversiveProduct_eq_normal_product L M).symm.trans
      (halfPlane_inversiveProduct_eq_cosh_lineDist L M hdis)
    exact he ▸ Real.one_le_cosh (L.lineDist M)
  have hform : hAxisPairing L M = (r ^ 2 + s ^ 2 - (c - d) ^ 2) / (2 * r * s) :=
    HalfPlaneLine.circle_normalPairing_formula c d r s hr hs
  have hcd : |c - d| < r + s := lt_of_le_of_lt (abs_sub c d) (add_lt_add hc hd)
  have hsquare : (c - d) ^ 2 < (r + s) ^ 2 := by
    nlinarith [sq_abs (c - d), mul_pos (show 0 < r + s - |c - d| by linarith)
      (show 0 < r + s + |c - d| by positivity)]
  have hpair : -1 < hAxisPairing L M := by
    rw [hform]
    apply (lt_div_iff₀ (by positivity : 0 < 2 * r * s)).mpr
    nlinarith
  rcases le_abs.mp habs with h | h
  · exact h
  · linarith

set_option backward.isDefEq.respectTransparency false in
/-- Two positive matrices with genuinely disjoint actual axes have product
translation length at least the sum of their full translation lengths. -/
theorem hTranslationLength_add_le_positive_disjoint_product
    (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : realSLMobius A ≠ 1) (hB : realSLMobius B ≠ 1)
    (htA : 4 < (Matrix.trace A.val) ^ 2) (htB : 4 < (Matrix.trace B.val) ^ 2)
    (hApos : ∀ i j, 0 < A i j) (hBpos : ∀ i j, 0 < B i j)
    (hdis : (hHyperbolicAxis A hA htA).HDisjoint (hHyperbolicAxis B hB htB)) :
    hTranslationLength (hSLIsometry A) + hTranslationLength (hSLIsometry B) ≤
      hTranslationLength (hSLIsometry (A * B)) := by
  obtain ⟨c, r, hr, hL, hc⟩ :=
    hHyperbolicAxis_circle_containing_zero_of_positive_entries A hA htA (hApos 0 1) (hApos 1 0)
  obtain ⟨d, s, hs, hM, hd⟩ :=
    hHyperbolicAxis_circle_containing_zero_of_positive_entries B hB htB (hBpos 0 1) (hBpos 1 0)
  have hpair : 1 ≤ hAxisPairing (hHyperbolicAxis A hA htA) (hHyperbolicAxis B hB htB) := by
    rw [hL, hM] at hdis ⊢
    exact hAxisPairing_ge_one_of_disjoint_circles_containing_zero c d r s hr hs hc hd hdis
  have htrA : 0 < Matrix.trace A.val := by rw [Matrix.trace_fin_two]; exact add_pos (hApos 0 0) (hApos 1 1)
  have htrB : 0 < Matrix.trace B.val := by rw [Matrix.trace_fin_two]; exact add_pos (hBpos 0 0) (hBpos 1 1)
  have hsinA : 0 < hAxisSignedSine A (hHyperbolicAxis A hA htA) := by
    rw [hL]
    exact mul_pos (hApos 1 0) hr
  have hsinB : 0 < hAxisSignedSine B (hHyperbolicAxis B hB htB) := by
    rw [hM]
    exact mul_pos (hBpos 1 0) hs
  have hsign : hRelativeAxisSign A B (hHyperbolicAxis A hA htA) (hHyperbolicAxis B hB htB) = 1 := by
    apply ite_eq_left
    exact mul_nonneg (mul_nonneg (half_pos htrA).le (half_pos htrB).le)
      (mul_nonneg (mul_nonneg hsinA.le hsinB.le) (by linarith))
  have he := hHyperbolic_product_abs_trace_axis_pairing A B hA hB htA htB
  dsimp only at he
  rw [hsign, one_mul, abs_of_nonneg (by linarith : 0 ≤ hAxisPairing
    (hHyperbolicAxis A hA htA) (hHyperbolicAxis B hB htB))] at he
  have hTA := hHyperbolic_translationLength_pos A hA htA
  have hTB := hHyperbolic_translationLength_pos B hB htB
  have hsa : 0 < Real.sinh (hTranslationLength (hSLIsometry A) / 2) :=
    Real.sinh_pos_iff.mpr (half_pos hTA)
  have hsb : 0 < Real.sinh (hTranslationLength (hSLIsometry B) / 2) :=
    Real.sinh_pos_iff.mpr (half_pos hTB)
  have hEpos : 0 < Real.cosh (hTranslationLength (hSLIsometry A) / 2) *
      Real.cosh (hTranslationLength (hSLIsometry B) / 2) +
      Real.sinh (hTranslationLength (hSLIsometry A) / 2) *
        Real.sinh (hTranslationLength (hSLIsometry B) / 2) *
        hAxisPairing (hHyperbolicAxis A hA htA) (hHyperbolicAxis B hB htB) := by
    have hp : 0 < hAxisPairing (hHyperbolicAxis A hA htA) (hHyperbolicAxis B hB htB) := by
      linarith
    exact add_pos (mul_pos (Real.cosh_pos _) (Real.cosh_pos _)) (mul_pos (mul_pos hsa hsb) hp)
  rw [abs_of_pos hEpos] at he
  have hcosh : Real.cosh ((hTranslationLength (hSLIsometry A) +
      hTranslationLength (hSLIsometry B)) / 2) ≤ |Matrix.trace (A * B).val| / 2 := by
    rw [show (hTranslationLength (hSLIsometry A) + hTranslationLength (hSLIsometry B)) / 2 =
      hTranslationLength (hSLIsometry A) / 2 + hTranslationLength (hSLIsometry B) / 2 by ring,
      Real.cosh_add, he]
    nlinarith [mul_nonneg (mul_pos hsa hsb).le (show 0 ≤ hAxisPairing
      (hHyperbolicAxis A hA htA) (hHyperbolicAxis B hB htB) - 1 by linarith)]
  have hone : 1 < Real.cosh ((hTranslationLength (hSLIsometry A) +
      hTranslationLength (hSLIsometry B)) / 2) :=
    Real.one_lt_cosh.mpr (by linarith)
  have hprod := hSL_hyperbolic_of_two_lt_abs_trace (A * B) (by linarith)
  have htAB : 4 < (Matrix.trace (A * B).val) ^ 2 :=
    (realSLMobius_hyperbolic_iff (A * B) hprod.1.1).mp hprod
  rw [hHyperbolic_translation_abs_trace (A * B) hprod.1.1 htAB] at hcosh
  have h := Real.cosh_le_cosh.mp hcosh
  rw [abs_of_pos (by linarith), abs_of_pos
    (half_pos (hHyperbolic_translationLength_pos (A * B) hprod.1.1 htAB))] at h
  linarith

end LowDimensionalTopology.Geometry.Hyperbolic
