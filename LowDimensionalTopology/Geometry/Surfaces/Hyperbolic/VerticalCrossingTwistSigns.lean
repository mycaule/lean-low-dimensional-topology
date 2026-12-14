module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SingleCrossingTwistLength

/-! The actual bank speed gives coherent matrix signs at every crossing
of a positively oriented vertical clock. These signs do not assume that the
crossing axes are concentric or orthogonal. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

private theorem inverse_imaginaryAxisParam_re (Q : Deck) (u : ℝ) :
    (Q⁻¹ • imaginaryAxisParam u).re =
      (-(Q 1 1 * Q 1 0) * Real.exp u ^ 2 - Q 0 1 * Q 0 0) /
        (Q 1 0 ^ 2 * Real.exp u ^ 2 + Q 0 0 ^ 2) := by
  have he : imaginaryAxisParam u = metricProbe 0 (Real.exp u) (Real.exp_pos u) := by
    apply UpperHalfPlane.ext
    rw [imaginaryAxisParam_coe]
    apply Complex.ext <;> simp [metricProbe, Complex.exp_re]
  rw [he, hSL_imaginaryAxis_image_re]
  simp
  ring

private theorem inverse_imaginary_denominator_pos (Q : Deck) (u : ℝ) :
    0 < Q 1 0 ^ 2 * Real.exp u ^ 2 + Q 0 0 ^ 2 := by
  have hdet : Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using Q.det_coe
  by_cases h0 : Q 0 0 = 0
  · have h1 : Q 1 0 ≠ 0 := by intro h; rw [h0, h] at hdet; norm_num at hdet
    rw [h0, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    exact mul_pos (sq_pos_of_ne_zero h1) (sq_pos_of_pos (Real.exp_pos u))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (sq_pos_of_ne_zero h0)

set_option backward.isDefEq.respectTransparency false in
/-- The forward bank speed has the sign opposite to the actual normalizer
coefficient. In particular the coefficient cannot vanish at a crossing. -/
theorem crossingSpeed_vertical_coefficient_sign
    (Q : Deck) (x : ℝ) (hx : imaginaryAxisParam x ∈ range (stripClock Q))
    (hne : range imaginaryAxisParam ≠ range (stripClock Q)) :
    (0 < Q 1 0 * Q 1 1 ∧ crossingSpeed imaginaryAxisParam Q x = -(1 / 2)) ∨
      (Q 1 0 * Q 1 1 < 0 ∧ crossingSpeed imaginaryAxisParam Q x = 1 / 2) := by
  have hcross : Q 1 0 * Q 1 1 * Real.exp x ^ 2 + Q 0 0 * Q 0 1 = 0 := by
    have h := (stripClock_iff Q (imaginaryAxisParam x)).mp hx
    rw [inverse_imaginaryAxisParam_re, div_eq_zero_iff] at h
    rcases h with h | h
    · nlinarith
    · exact False.elim ((ne_of_gt (inverse_imaginary_denominator_pos Q x)) h)
  have hfuture := strip_crossing_ne imaginaryAxisParam_isHGeodesicParam Q hx hne
    (by linarith : x + 1 ≠ x)
  have hnecoef : Q 1 0 * Q 1 1 ≠ 0 := by
    intro h
    have hab : Q 0 0 * Q 0 1 = 0 := by simpa only [h, zero_mul, zero_add] using hcross
    apply hfuture
    rw [inverse_imaginaryAxisParam_re]
    rw [mul_comm (Q 1 1), h, mul_comm (Q 0 1), hab]
    norm_num
  have hsq : Real.exp x ^ 2 < Real.exp (x + 1) ^ 2 := by
    exact (sq_lt_sq₀ (Real.exp_pos x).le (Real.exp_pos (x + 1)).le).mpr
      (Real.exp_lt_exp.mpr (lt_add_one x))
  rcases hnecoef.lt_or_gt with hn | hp
  · right
    have hnum : 0 < -(Q 1 1 * Q 1 0) * Real.exp (x + 1) ^ 2 - Q 0 1 * Q 0 0 := by
      nlinarith [mul_pos_of_neg_of_neg hn (show Real.exp x ^ 2 - Real.exp (x + 1) ^ 2 < 0 by linarith)]
    have hre : 0 < (Q⁻¹ • imaginaryAxisParam (x + 1)).re := by
      rw [inverse_imaginaryAxisParam_re]
      exact div_pos hnum (inverse_imaginary_denominator_pos Q (x + 1))
    refine ⟨hn, ?_⟩
    simp [crossingSpeed, stripSide, stripSpeed, not_lt.mpr hre.le]
  · left
    have hnum : -(Q 1 1 * Q 1 0) * Real.exp (x + 1) ^ 2 - Q 0 1 * Q 0 0 < 0 := by
      nlinarith [mul_pos hp (show 0 < Real.exp (x + 1) ^ 2 - Real.exp x ^ 2 by linarith)]
    have hre : (Q⁻¹ • imaginaryAxisParam (x + 1)).re < 0 := by
      rw [inverse_imaginaryAxisParam_re]
      exact div_neg_of_neg_of_pos hnum (inverse_imaginary_denominator_pos Q (x + 1))
    refine ⟨hp, ?_⟩
    simp [crossingSpeed, stripSide, stripSpeed, hre]

set_option backward.isDefEq.respectTransparency false in
/-- For positive time every actual vertical crossing contributes a matrix
with positive diagonal and strictly negative off-diagonal entries. -/
theorem axisTwistMatrix_signs_of_vertical_crossing
    (Q : Deck) (x : ℝ) (hx : imaginaryAxisParam x ∈ range (stripClock Q))
    (hne : range imaginaryAxisParam ≠ range (stripClock Q))
    (t : ℝ) (ht : 0 < t) :
    let W := axisTwistMatrix Q (crossingSpeed imaginaryAxisParam Q x) t
    0 < W 0 0 ∧ 0 < W 1 1 ∧ W 0 1 < 0 ∧ W 1 0 < 0 := by
  have hcross : Q 1 0 * Q 1 1 * Real.exp x ^ 2 + Q 0 0 * Q 0 1 = 0 := by
    have h := (stripClock_iff Q (imaginaryAxisParam x)).mp hx
    rw [inverse_imaginaryAxisParam_re, div_eq_zero_iff] at h
    rcases h with h | h
    · nlinarith
    · exact False.elim ((ne_of_gt (inverse_imaginary_denominator_pos Q x)) h)
  have hsign := crossingSpeed_vertical_coefficient_sign Q x hx hne
  have hcd : Q 1 0 * Q 1 1 ≠ 0 := by rcases hsign with h | h; exact h.1.ne'; exact h.1.ne
  have hprod : (Q 0 0 * Q 1 1) * (Q 0 1 * Q 1 0) < 0 := by
    have he := congrArg (fun y : ℝ => y * (Q 1 0 * Q 1 1)) hcross
    have hp := mul_pos (sq_pos_of_ne_zero hcd) (sq_pos_of_pos (Real.exp_pos x))
    nlinarith
  have hdet : Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using Q.det_coe
  have hdiag : 0 < Q 0 0 * Q 1 1 ∧ Q 0 1 * Q 1 0 < 0 := by
    rcases mul_neg_iff.mp hprod with h | h
    · exact h
    · exfalso; linarith [h.1, h.2]
  have hentries (v : ℝ) :
      let W := axisTwistMatrix Q v t
      W 0 0 = (Q 0 0 * Q 1 1) * Real.exp (v * t) -
          (Q 0 1 * Q 1 0) * Real.exp (-(v * t)) ∧
      W 1 1 = (Q 0 0 * Q 1 1) * Real.exp (-(v * t)) -
          (Q 0 1 * Q 1 0) * Real.exp (v * t) ∧
      W 0 1 = (Q 0 0 * Q 0 1) * (Real.exp (-(v * t)) - Real.exp (v * t)) ∧
      W 1 0 = (Q 1 0 * Q 1 1) * (Real.exp (v * t) - Real.exp (-(v * t))) := by
    dsimp only
    simp [axisTwistMatrix, Matrix.mul_apply, Fin.sum_univ_two, hLogDilationSL, Matrix.adjugate_fin_two]
    constructor; ring
    constructor; ring
    constructor <;> ring
  dsimp only
  obtain ⟨h00, h11, h01, h10⟩ := hentries (crossingSpeed imaginaryAxisParam Q x)
  rw [h00, h11, h01, h10]
  refine ⟨sub_pos.mpr (lt_trans (mul_neg_of_neg_of_pos hdiag.2 (Real.exp_pos _))
    (mul_pos hdiag.1 (Real.exp_pos _))),
    sub_pos.mpr (lt_trans (mul_neg_of_neg_of_pos hdiag.2 (Real.exp_pos _))
      (mul_pos hdiag.1 (Real.exp_pos _))), ?_, ?_⟩
  all_goals
    rcases hsign with ⟨hcd, hv⟩ | ⟨hcd, hv⟩
    · rw [hv]
      have he : Real.exp ((-(1 / 2)) * t) < Real.exp (-(-(1 / 2) * t)) :=
        Real.exp_lt_exp.mpr (by linarith)
      have hab : Q 0 0 * Q 0 1 < 0 := by
        nlinarith [mul_pos hcd (sq_pos_of_pos (Real.exp_pos x))]
      first
      | exact mul_neg_of_neg_of_pos hab (sub_pos.mpr he)
      | exact mul_neg_of_pos_of_neg hcd (sub_neg.mpr he)
    · rw [hv]
      have he : Real.exp (-(1 / 2 * t)) < Real.exp (1 / 2 * t) :=
        Real.exp_lt_exp.mpr (by linarith)
      have hab : 0 < Q 0 0 * Q 0 1 := by
        nlinarith [mul_neg_of_neg_of_pos hcd (sq_pos_of_pos (Real.exp_pos x))]
      first
      | exact mul_neg_of_pos_of_neg hab (sub_neg.mpr he)
      | exact mul_neg_of_neg_of_pos hcd (sub_pos.mpr he)

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
