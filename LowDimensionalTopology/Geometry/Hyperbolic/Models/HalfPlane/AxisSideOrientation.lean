module
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.IsometryClassification

/-!
# Coupled orientation along and across an actual invariant axis

A negative-determinant real fractional transformation taking two distinct
vertical-axis points back to the axis has exactly two actual normal forms.
It either preserves the two physical sides and reverses the axis parameter,
or swaps the sides and preserves that parameter. No choice of orientation
sign or axis-reversal certificate is supplied. The later FN application must
still identify the actual intrinsic-copy action of the original map.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Complex
open scoped UpperHalfPlane ComplexConjugate
namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- Two actual axis images force the real matrix to be diagonal or antidiagonal. -/
theorem realGL_vertical_axis_matrix_cases (g : GL (Fin 2) ℝ)
    (h1 : (g • metricProbe 0 1 (by norm_num)).re = 0)
    (h2 : (g • metricProbe 0 2 (by norm_num)).re = 0) :
    (g 0 0 = 0 ∧ g 1 1 = 0) ∨ (g 0 1 = 0 ∧ g 1 0 = 0) := by
  have hn1 := UpperHalfPlane.normSq_denom_ne_zero g
    (metricProbe 0 1 (by norm_num)).im_ne_zero
  have hn2 := UpperHalfPlane.normSq_denom_ne_zero g
    (metricProbe 0 2 (by norm_num)).im_ne_zero
  rw [UpperHalfPlane.re_smul, Complex.div_re] at h1 h2
  rw [← add_div] at h1 h2
  have he1 := (div_eq_zero_iff).mp h1
  have he2 := (div_eq_zero_iff).mp h2
  have hN1 : g 0 0 * g 1 0 + g 0 1 * g 1 1 = 0 := by
    rcases he1 with h | h
    · norm_num [UpperHalfPlane.num, UpperHalfPlane.denom, metricProbe] at h
      nlinarith only [h]
    · exact (hn1 h).elim
  have hN2 : 4 * (g 0 0 * g 1 0) + g 0 1 * g 1 1 = 0 := by
    rcases he2 with h | h
    · norm_num [UpperHalfPlane.num, UpperHalfPlane.denom, metricProbe] at h
      nlinarith only [h]
    · exact (hn2 h).elim
  have hac : g 0 0 * g 1 0 = 0 := by nlinarith only [hN1,hN2]
  have hbd : g 0 1 * g 1 1 = 0 := by nlinarith only [hN1,hN2]
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 := by
    simpa only [Matrix.det_fin_two] using g.det_ne_zero
  rcases mul_eq_zero.mp hac with ha | hc
  · left
    refine ⟨ha, ?_⟩
    rcases mul_eq_zero.mp hbd with hb | hd
    · exfalso
      apply hdet
      simp [ha,hb]
    · exact hd
  · right
    refine ⟨?_,hc⟩
    rcases mul_eq_zero.mp hbd with hb | hd
    · exact hb
    · exfalso
      apply hdet
      simp [hc,hd]

/-- The full negative-determinant action has one of the two positive-scale forms. -/
theorem negative_realGL_vertical_axis_normal_forms (g : GL (Fin 2) ℝ)
    (hneg : g.val.det < 0)
    (h1 : (g • metricProbe 0 1 (by norm_num)).re = 0)
    (h2 : (g • metricProbe 0 2 (by norm_num)).re = 0) :
    (∃ k : ℝ, 0 < k ∧ ∀ z : ℍ, ((g • z : ℍ) : ℂ) = (k : ℂ) / conj (z : ℂ)) ∨
    (∃ k : ℝ, 0 < k ∧ ∀ z : ℍ, ((g • z : ℍ) : ℂ) = -(k : ℂ) * conj (z : ℂ)) := by
  rcases realGL_vertical_axis_matrix_cases g h1 h2 with ⟨ha, hd⟩ | ⟨hb, hc⟩
  · left
    have hbc : 0 < g 0 1 * g 1 0 := by
      rw [Matrix.det_fin_two, ha, hd] at hneg
      nlinarith only [hneg]
    have hk : 0 < g 0 1 / g 1 0 := (div_pos_iff).mpr ((mul_pos_iff).mp hbc)
    refine ⟨g 0 1 / g 1 0, hk, ?_⟩
    intro z
    simp [UpperHalfPlane.coe_smul, UpperHalfPlane.σ, hneg.not_gt,
      UpperHalfPlane.num, UpperHalfPlane.denom, ha, hd, div_div]
  · right
    have had : g 0 0 * g 1 1 < 0 := by
      simpa only [Matrix.det_fin_two, hb, hc, zero_mul, sub_zero] using hneg
    have hk : 0 < -(g 0 0 / g 1 1) :=
      neg_pos.mpr ((div_neg_iff).mpr ((mul_neg_iff).mp had))
    refine ⟨-(g 0 0 / g 1 1), hk, ?_⟩
    intro z
    simp [UpperHalfPlane.coe_smul, UpperHalfPlane.σ, hneg.not_gt,
      UpperHalfPlane.num, UpperHalfPlane.denom, hb, hc, div_eq_mul_inv,
      mul_comm, mul_assoc]


/-- Along-axis direction and the physical right-side direction have opposite signs. -/
theorem negative_realGL_vertical_axis_orientation_cases (g : GL (Fin 2) ℝ)
    (hneg : g.val.det < 0)
    (h1 : (g • metricProbe 0 1 (by norm_num)).re = 0)
    (h2 : (g • metricProbe 0 2 (by norm_num)).re = 0) :
    (∃ c : ℝ, (∀ t : ℝ, g • imaginaryAxisParam t = imaginaryAxisParam (c - t)) ∧
      ∀ z : ℍ, 0 < z.re → 0 < (g • z).re) ∨
    (∃ c : ℝ, (∀ t : ℝ, g • imaginaryAxisParam t = imaginaryAxisParam (c + t)) ∧
      ∀ z : ℍ, 0 < z.re → (g • z).re < 0) := by
  rcases negative_realGL_vertical_axis_normal_forms g hneg h1 h2 with
    ⟨k, hk, hform⟩ | ⟨k, hk, hform⟩
  · left
    refine ⟨Real.log k, ?_, ?_⟩
    · intro t
      apply UpperHalfPlane.ext
      rw [hform]
      apply Complex.ext
      · simp [imaginaryAxisParam, Complex.div_re]
      · simp [imaginaryAxisParam, Complex.div_im, Complex.normSq_apply,
          Real.exp_sub, Real.exp_log hk]
        field_simp
    · intro z hz
      have he := congrArg Complex.re (hform z)
      have hden : 0 < Complex.normSq (z : ℂ) := by
        apply Complex.normSq_pos.mpr
        intro heq
        have him := congrArg Complex.im heq
        exact z.im_ne_zero (by simpa only [Complex.zero_im, UpperHalfPlane.coe_im] using him)
      have hcalc : (g • z).re = k * z.re / Complex.normSq (z : ℂ) := by
        simpa [Complex.div_re, UpperHalfPlane.coe_re] using he
      rw [hcalc]
      exact div_pos (mul_pos hk hz) hden
  · right
    refine ⟨Real.log k, ?_, ?_⟩
    · intro t
      apply UpperHalfPlane.ext
      rw [hform]
      apply Complex.ext <;>
        simp [imaginaryAxisParam, Real.exp_add, Real.exp_log hk]
    · intro z hz
      have he := congrArg Complex.re (hform z)
      have hcalc : (g • z).re = -k * z.re := by simpa [UpperHalfPlane.coe_re] using he
      rw [hcalc]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hk) hz


/-- One genuine same-side point rules out the side-swapping normal form. -/
theorem negative_realGL_vertical_axis_reversal_of_same_side (g : GL (Fin 2) ℝ)
    (hneg : g.val.det < 0)
    (h1 : (g • metricProbe 0 1 (by norm_num)).re = 0)
    (h2 : (g • metricProbe 0 2 (by norm_num)).re = 0)
    (z : ℍ) (hz : 0 < z.re) (hgz : 0 < (g • z).re) :
    ∃ c : ℝ, ∀ t : ℝ, g • imaginaryAxisParam t = imaginaryAxisParam (c - t) := by
  rcases negative_realGL_vertical_axis_orientation_cases g hneg h1 h2 with
    ⟨c, haxis, _hside⟩ | ⟨_c, _haxis, hside⟩
  · exact ⟨c, haxis⟩
  · exact (lt_asymm hgz (hside z hz)).elim

end LowDimensionalTopology.Geometry.Hyperbolic
