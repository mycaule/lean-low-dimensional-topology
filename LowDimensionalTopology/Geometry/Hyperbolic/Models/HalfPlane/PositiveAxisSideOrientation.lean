/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.AxisSideOrientation

/-! A positive real Möbius transformation preserving the vertical axis
and one actual side point preserves the full logarithmic axis clock.
The positive scale is derived from the matrix and the physical side,
not supplied as an orientation certificate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Complex
open scoped UpperHalfPlane ComplexConjugate
namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- Positive determinant gives either a negative reciprocal or a positive
real dilation on the whole upper half-plane. -/
theorem positive_realGL_vertical_axis_normal_forms (g : GL (Fin 2) ℝ)
    (hpos : 0 < g.val.det)
    (h1 : (g • metricProbe 0 1 (by norm_num)).re = 0)
    (h2 : (g • metricProbe 0 2 (by norm_num)).re = 0) :
    (∃ k : ℝ, 0 < k ∧ ∀ z : ℍ, ((g • z : ℍ) : ℂ) = -(k : ℂ) / (z : ℂ)) ∨
    (∃ k : ℝ, 0 < k ∧ ∀ z : ℍ, ((g • z : ℍ) : ℂ) = (k : ℂ) * z) := by
  rcases realGL_vertical_axis_matrix_cases g h1 h2 with ⟨ha, hd⟩ | ⟨hb, hc⟩
  · left
    have hbc : g 0 1 * g 1 0 < 0 := by
      rw [Matrix.det_fin_two, ha, hd] at hpos
      nlinarith only [hpos]
    have hk : 0 < -(g 0 1 / g 1 0) :=
      neg_pos.mpr ((div_neg_iff).mpr ((mul_neg_iff).mp hbc))
    refine ⟨-(g 0 1 / g 1 0), hk, ?_⟩
    intro z
    simp [UpperHalfPlane.coe_smul, UpperHalfPlane.σ, hpos,
      UpperHalfPlane.num, UpperHalfPlane.denom, ha, hd, div_div]
  · right
    have had : 0 < g 0 0 * g 1 1 := by
      simpa only [Matrix.det_fin_two, hb, hc, zero_mul, sub_zero] using hpos
    have hk : 0 < g 0 0 / g 1 1 := (div_pos_iff).mpr ((mul_pos_iff).mp had)
    refine ⟨g 0 0 / g 1 1, hk, ?_⟩
    intro z
    simp [UpperHalfPlane.coe_smul, UpperHalfPlane.σ, hpos,
      UpperHalfPlane.num, UpperHalfPlane.denom, hb, hc, div_eq_mul_inv,
      mul_comm, mul_assoc]

/-- One point with the same nonzero side sign excludes the reciprocal
normal form and produces the actual positive dilation. -/
theorem positive_realGL_vertical_axis_dilation_of_sign_product (g : GL (Fin 2) ℝ)
    (hpos : 0 < g.val.det)
    (h1 : (g • metricProbe 0 1 (by norm_num)).re = 0)
    (h2 : (g • metricProbe 0 2 (by norm_num)).re = 0)
    (w : ℍ) (hside : 0 < w.re * (g • w).re) :
    ∃ k : ℝ, 0 < k ∧ ∀ z : ℍ, ((g • z : ℍ) : ℂ) = (k : ℂ) * z := by
  rcases positive_realGL_vertical_axis_normal_forms g hpos h1 h2 with
    ⟨k, hk, hform⟩ | hscale
  · have hden : 0 < Complex.normSq (w : ℂ) := by
      apply Complex.normSq_pos.mpr
      intro heq
      have him := congrArg Complex.im heq
      exact w.im_ne_zero (by simpa only [Complex.zero_im, UpperHalfPlane.coe_im] using him)
    have hcalc : (g • w).re = -k * w.re / Complex.normSq (w : ℂ) := by
      simpa [Complex.div_re, UpperHalfPlane.coe_re] using congrArg Complex.re (hform w)
    have hnum : w.re * (-k * w.re) ≤ 0 := by
      nlinarith [mul_nonneg hk.le (sq_nonneg w.re)]
    have hle : w.re * (g • w).re ≤ 0 := by
      rw [hcalc, ← mul_div_assoc]
      exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
    exact (not_lt_of_ge hle hside).elim
  · exact hscale

/-- Axis preservation and an actual same-side point force a positive
translation of the complete logarithmic axis parameter. The same scale
formula holds at every upper-half-plane point. -/
theorem positive_realSL_vertical_axis_translation_of_sign_product
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (haxis : ∀ z : ℍ, z.re = 0 → (A • z).re = 0)
    (w : ℍ) (hside : 0 < w.re * (A • w).re) :
    ∃ c : ℝ,
      (∀ z : ℍ, ((A • z : ℍ) : ℂ) = (Real.exp c : ℂ) * z) ∧
      ∀ t : ℝ, A • imaginaryAxisParam t = imaginaryAxisParam (c + t) := by
  obtain ⟨k, hk, hform⟩ := positive_realGL_vertical_axis_dilation_of_sign_product
    (Matrix.SpecialLinearGroup.toGL A) (by simp)
    (haxis _ rfl) (haxis _ rfl) w hside
  have hformA (z : ℍ) : ((A • z : ℍ) : ℂ) = (k : ℂ) * z := hform z
  refine ⟨Real.log k, ?_, ?_⟩
  · intro z
    rw [Real.exp_log hk]
    exact hformA z
  · intro t
    apply UpperHalfPlane.ext
    rw [hformA]
    apply Complex.ext <;> simp [imaginaryAxisParam, Real.exp_add, Real.exp_log hk]

end LowDimensionalTopology.Geometry.Hyperbolic
