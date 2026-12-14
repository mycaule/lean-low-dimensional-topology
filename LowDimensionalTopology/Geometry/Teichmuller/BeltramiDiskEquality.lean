module

public import LowDimensionalTopology.Geometry.Teichmuller.AxisTeichmullerMaps

/-! Equality in the disk addition bound fixes the Beltrami direction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex
open scoped ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller

/-- Equality in the maximal disk addition bound forces equal directions. -/
theorem beltramiDisk_equality_direction {a b : ℂ}
    (ha : 0 < ‖a‖) (ha1 : ‖a‖ < 1) (hb : 0 < ‖b‖) (hb1 : ‖b‖ < 1)
    (h : ‖(a + b) / (1 + conj a * b)‖ = (‖a‖ + ‖b‖) / (1 + ‖a‖ * ‖b‖)) :
    b = ((‖b‖ / ‖a‖ : ℝ) : ℂ) * a := by
  let x := ‖a‖
  let y := ‖b‖
  let w := (a * conj b).re
  have hx : 0 < x := ha
  have hy : 0 < y := hb
  have hx1 : x < 1 := ha1
  have hy1 : y < 1 := hb1
  have hxy : x * y < 1 := by nlinarith [mul_pos (sub_pos.mpr hx1) hy]
  have hden : (1 : ℂ) + conj a * b ≠ 0 := by
    intro hz
    have hz' : conj a * b = -1 := by linear_combination hz
    have hn := congrArg norm hz'
    rw [norm_mul, norm_conj, norm_neg, norm_one] at hn
    exact hxy.ne hn
  have hdenR : 0 < 1 + x * y := by positivity
  have he : ‖a + b‖ * (1 + x * y) = (x + y) * ‖1 + conj a * b‖ := by
    rw [norm_div] at h
    exact (div_eq_div_iff (norm_ne_zero_iff.mpr hden) hdenR.ne').mp h
  have hn : ‖a + b‖ ^ 2 = x ^ 2 + y ^ 2 + 2 * w := by
    rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
  have hd : ‖1 + conj a * b‖ ^ 2 = 1 + x ^ 2 * y ^ 2 + 2 * w := by
    rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_one,
      Complex.normSq_mul, Complex.normSq_conj, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    simp only [one_mul, map_mul, Complex.conj_conj]
    dsimp only [x, y, w]
  have hesq := congrArg (fun z : ℝ => z ^ 2) he
  rw [mul_pow, hn, mul_pow, hd] at hesq
  have hprod : (1 - x ^ 2) * (1 - y ^ 2) * (x * y - w) = 0 := by
    linear_combination -(1 / 2) * hesq
  have hfactor : (1 - x ^ 2) * (1 - y ^ 2) ≠ 0 := by
    apply ne_of_gt
    apply mul_pos <;> nlinarith
  have hw : w = x * y := (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hfactor)).symm
  have hdot : (((x : ℂ) * b) * conj ((y : ℂ) * a)).re = x * y * w := by
    simp only [map_mul, Complex.conj_ofReal, mul_re, mul_im, ofReal_re, ofReal_im,
      conj_re, conj_im]
    dsimp only [w]
    simp only [mul_re, conj_re, conj_im]
    ring
  have hz : Complex.normSq ((x : ℂ) * b - (y : ℂ) * a) = 0 := by
    rw [Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_mul,
      Complex.normSq_ofReal, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, hdot, hw]
    change x * x * y ^ 2 + y * y * x ^ 2 - 2 * (x * y * (x * y)) = 0
    ring
  have heq := sub_eq_zero.mp (Complex.normSq_eq_zero.mp hz)
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  apply (mul_left_cancel₀ hxc)
  change (x : ℂ) * b = (x : ℂ) * (((y / x : ℝ) : ℂ) * a)
  rw [heq]
  push_cast
  field_simp

/-- The disk sum in the equality case has the same normalized direction. -/
theorem beltramiDisk_equality_normalized {a b : ℂ}
    (ha : 0 < ‖a‖) (ha1 : ‖a‖ < 1) (hb : 0 < ‖b‖) (hb1 : ‖b‖ < 1)
    (h : ‖(a + b) / (1 + conj a * b)‖ = (‖a‖ + ‖b‖) / (1 + ‖a‖ * ‖b‖)) :
    a / (‖a‖ : ℂ) = ((a + b) / (1 + conj a * b)) /
      (‖(a + b) / (1 + conj a * b)‖ : ℂ) := by
  have hab := beltramiDisk_equality_direction ha ha1 hb hb1 h
  have ha0 : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hasum : (‖a‖ + ‖b‖ : ℝ) ≠ 0 := ne_of_gt (add_pos ha hb)
  have hden : (1 + ‖a‖ * ‖b‖ : ℝ) ≠ 0 := by positivity
  have hmul : conj a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have hprod : conj a * b =
      ((‖a‖ * ‖b‖ : ℝ) : ℂ) := by
    conv_lhs => rw [hab]
    calc
      _ = ((‖b‖ / ‖a‖ : ℝ) : ℂ) * (conj a * a) := by ring
      _ = ((‖a‖ * ‖b‖ : ℝ) : ℂ) := by rw [hmul]; push_cast; field_simp
  have hsum : a + b = (1 + ((‖b‖ / ‖a‖ : ℝ) : ℂ)) * a := by
    conv_lhs => rw [hab]
    ring
  have hsumc : (‖a‖ : ℂ) + (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast hasum
  have hdenc : (1 : ℂ) + (‖a‖ : ℂ) * (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast hden
  rw [h, hsum, hprod]
  push_cast
  field_simp [ha0, hsumc, hdenc]

end LowDimensionalTopology.Geometry.Teichmuller
