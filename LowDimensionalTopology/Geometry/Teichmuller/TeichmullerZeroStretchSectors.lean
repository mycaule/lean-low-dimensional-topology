module

public import LowDimensionalTopology.External.LiZhongQC.Ch07.S26_TeichmullerUniqueness
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! The angular shortest-path threshold is invariant under a zero stretch. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Filter
open scoped Topology ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC

private theorem re_eq_cos_mul_norm_iff (θ : ℝ) (z : ℂ) :
    z.re = Real.cos θ * ‖z‖ ↔
      z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∨
      z = (‖z‖ : ℂ) * conj (Complex.exp ((θ : ℂ) * Complex.I)) := by
  constructor
  · intro hr
    have hi : z.im ^ 2 = (‖z‖ * Real.sin θ) ^ 2 := by
      have htrig := congrArg (fun r : ℝ => ‖z‖ ^ 2 * r) (Real.sin_sq_add_cos_sq θ)
      have hnorm := Complex.sq_norm_sub_sq_re z
      rw [hr] at hnorm
      nlinarith
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hi) with hi | hi
    · left
      apply Complex.ext
      · simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          zero_mul, sub_zero] using hr.trans (mul_comm _ _)
      · simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          zero_mul, add_zero] using hi
    · right
      apply Complex.ext
      · simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.conj_re, Complex.conj_im, Complex.exp_ofReal_mul_I_re,
          zero_mul, sub_zero] using hr.trans (mul_comm _ _)
      · simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.conj_re, Complex.conj_im, Complex.exp_ofReal_mul_I_im,
          zero_mul, add_zero, mul_neg] using hi
  · rintro (h | h)
    · have hr := congrArg Complex.re h
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero] at hr
      nlinarith
    · have hr := congrArg Complex.re h
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.exp_ofReal_mul_I_re,
        zero_mul, sub_zero] at hr
      nlinarith

private theorem angular_boundary_iff (θ : ℝ) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (b / a).re = Real.cos θ * ‖b / a‖ ↔
      ∃ r : ℝ, 0 < r ∧
        (b = (r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * a) ∨
          b = (r : ℂ) * (conj (Complex.exp ((θ : ℂ) * Complex.I)) * a)) := by
  constructor
  · intro h
    refine ⟨‖b / a‖, norm_pos_iff.mpr (div_ne_zero hb ha), ?_⟩
    rcases (re_eq_cos_mul_norm_iff θ (b / a)).mp h with h | h
    · left
      have hm := congrArg (fun z : ℂ => z * a) h
      rw [div_mul_cancel₀ _ ha] at hm
      simpa only [mul_assoc] using hm
    · right
      have hm := congrArg (fun z : ℂ => z * a) h
      rw [div_mul_cancel₀ _ ha] at hm
      simpa only [mul_assoc] using hm
  · rintro ⟨r, hr, h | h⟩
    · rw [h, ← mul_assoc, mul_div_cancel_right₀ _ ha]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hr.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      ring
    · rw [h, ← mul_assoc, mul_div_cancel_right₀ _ ha]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero,
        norm_mul, norm_conj, Complex.norm_real, Real.norm_of_nonneg hr.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      ring

private theorem angular_boundary_map_iff (θ : ℝ) (H : ℂ → ℂ)
    (hinj : Function.Injective H) (hzero : H 0 = 0)
    (hscale : ∀ (r : ℝ), 0 < r → ∀ z : ℂ, H ((r : ℂ) * z) = (r : ℂ) * H z)
    (hrot : ∀ z : ℂ, H (Complex.exp ((θ : ℂ) * Complex.I) * z) =
      Complex.exp ((θ : ℂ) * Complex.I) * H z)
    (hconj : ∀ z : ℂ, H (conj (Complex.exp ((θ : ℂ) * Complex.I)) * z) =
      conj (Complex.exp ((θ : ℂ) * Complex.I)) * H z)
    {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (H b / H a).re = Real.cos θ * ‖H b / H a‖ ↔
      (b / a).re = Real.cos θ * ‖b / a‖ := by
  have hane : H a ≠ 0 := fun h => ha (hinj (h.trans hzero.symm))
  have hbne : H b ≠ 0 := fun h => hb (hinj (h.trans hzero.symm))
  rw [angular_boundary_iff θ hane hbne, angular_boundary_iff θ ha hb]
  constructor
  · rintro ⟨r, hr, h | h⟩
    · exact ⟨r, hr, Or.inl (hinj (by rw [hscale r hr, hrot]; exact h))⟩
    · exact ⟨r, hr, Or.inr (hinj (by rw [hscale r hr, hconj]; exact h))⟩
  · rintro ⟨r, hr, h | h⟩
    · exact ⟨r, hr, Or.inl (by rw [h, hscale r hr, hrot])⟩
    · exact ⟨r, hr, Or.inr (by rw [h, hscale r hr, hconj])⟩

/-- For a fixed nonzero point, the actual zero stretch is continuous in its
real parameter throughout the allowed compact parameter interval. -/
theorem continuousOn_teichStretchZero_parameter {k : ℝ} (hk : k < 1)
    (m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ContinuousOn (fun t : ℝ => teichStretchZero t m z) (Icc 0 k) := by
  let v : ℂ := (conj z / (‖z‖ : ℂ)) ^ (m + 2)
  have hv : ‖v‖ = 1 := norm_conj_div_norm_pow hz (m + 2)
  have hnum : ContinuousOn (fun t : ℝ => (1 + (t : ℂ) * v) ^
      ((2 : ℂ) / ((m : ℂ) + 2))) (Icc 0 k) := by
    have hbase : Continuous (fun t : ℝ => 1 + (t : ℂ) * v) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    apply hbase.continuousOn.cpow_const
    intro t ht
    apply Complex.mem_slitPlane_iff.mpr
    left
    have hre := (abs_le.mp (Complex.abs_re_le_norm v)).1
    rw [hv] at hre
    simp only [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul]
    nlinarith [ht.2, mul_nonneg ht.1 (by linarith : 0 ≤ v.re + 1)]
  have hden : ContinuousOn (fun t : ℝ => ((1 : ℂ) - t) ^
      ((2 : ℂ) / ((m : ℂ) + 2))) (Icc 0 k) := by
    have hbase : Continuous (fun t : ℝ => (1 : ℂ) - t) :=
      continuous_const.sub Complex.continuous_ofReal
    apply hbase.continuousOn.cpow_const
    intro t ht
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by
      simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
      linarith [ht.2]))
  have hdenne : ∀ t ∈ Icc (0 : ℝ) k,
      ((1 : ℂ) - t) ^ ((2 : ℂ) / ((m : ℂ) + 2)) ≠ 0 := by
    intro t ht
    apply Complex.cpow_ne_zero_iff.mpr
    left
    exact_mod_cast (ne_of_gt (by linarith [ht.2] : 0 < 1 - t))
  have hconst : ContinuousOn (fun _ : ℝ => z) (Icc 0 k) := continuousOn_const
  exact ((hconst.mul hnum).div hden hdenne).congr fun t _ => by
    simp only [teichStretchZero, hz, ↓reduceIte, v]
    rfl

private theorem zero_stretch_rotation_pow (m : ℕ) :
    Complex.exp (((2 * Real.pi / ((m : ℝ) + 2) : ℝ) : ℂ) * Complex.I) ^ (m + 2) = 1 := by
  rw [← Complex.exp_nat_mul]
  have hm : ((m : ℂ) + 2) ≠ 0 := by
    exact_mod_cast (ne_of_gt (by positivity : 0 < (m : ℝ) + 2))
  have harg : ((m + 2 : ℕ) : ℂ) *
      (((2 * Real.pi / ((m : ℝ) + 2) : ℝ) : ℂ) * Complex.I) =
        2 * Real.pi * Complex.I := by
    push_cast
    field_simp
  rw [harg, Complex.exp_two_pi_mul_I]

/-- The two limiting rays of a shortest cone sector are preserved exactly. -/
theorem teichStretchZero_sector_boundary_iff {k : ℝ} (hk0 : 0 ≤ k) (hk : k < 1)
    (m : ℕ) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (teichStretchZero k m b / teichStretchZero k m a).re =
        Real.cos (2 * Real.pi / ((m : ℝ) + 2)) *
          ‖teichStretchZero k m b / teichStretchZero k m a‖ ↔
      (b / a).re = Real.cos (2 * Real.pi / ((m : ℝ) + 2)) * ‖b / a‖ := by
  have hroot := zero_stretch_rotation_pow m
  have hconjroot :
      conj (Complex.exp (((2 * Real.pi / ((m : ℝ) + 2) : ℝ) : ℂ) * Complex.I)) ^ (m + 2) = 1 := by
    rw [← map_pow, hroot, map_one]
  exact angular_boundary_map_iff _ (teichStretchZero k m) (eq26_5_injective hk0 hk m)
    (by simp only [teichStretchZero, ↓reduceIte])
    (fun r hr z => teichStretchZero_ofReal_mul hr z)
    (fun z => teichStretchZero_mul_of_pow_eq_one hroot z)
    (fun z => teichStretchZero_mul_of_pow_eq_one hconjroot z) ha hb

/-- A zero stretch preserves whether two rays lie within the strict shortest
sector. This includes sectors that cross the chosen argument branch. -/
theorem teichStretchZero_sector_iff {k : ℝ} (hk0 : 0 ≤ k) (hk : k < 1)
    (m : ℕ) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Real.cos (2 * Real.pi / ((m : ℝ) + 2)) *
        ‖teichStretchZero k m b / teichStretchZero k m a‖ <
          (teichStretchZero k m b / teichStretchZero k m a).re ↔
      Real.cos (2 * Real.pi / ((m : ℝ) + 2)) * ‖b / a‖ < (b / a).re := by
  let F : ℝ → ℝ := fun t => (teichStretchZero t m b / teichStretchZero t m a).re -
    Real.cos (2 * Real.pi / ((m : ℝ) + 2)) *
      ‖teichStretchZero t m b / teichStretchZero t m a‖
  have hratio : ContinuousOn (fun t : ℝ => teichStretchZero t m b / teichStretchZero t m a)
      (Icc 0 k) :=
    (continuousOn_teichStretchZero_parameter hk m hb).div
      (continuousOn_teichStretchZero_parameter hk m ha)
      (fun t ht => teichStretchZero_ne_zero ht.1 (ht.2.trans_lt hk) m ha)
  have hF : ContinuousOn F (Icc 0 k) :=
    (Complex.continuous_re.comp_continuousOn hratio).sub
      (continuousOn_const.mul (continuous_norm.comp_continuousOn hratio))
  have hF0 : F 0 = (b / a).re -
      Real.cos (2 * Real.pi / ((m : ℝ) + 2)) * ‖b / a‖ := by
    simp only [F, teichStretchZero, ha, hb, ↓reduceIte, Complex.ofReal_zero,
      zero_mul, add_zero, Complex.one_cpow, mul_one, sub_zero, div_one]
  have hzero (t : ℝ) (ht : t ∈ Icc 0 k) : F t = 0 ↔ F 0 = 0 := by
    rw [hF0]
    change (_ - _ = 0) ↔ (_ - _ = 0)
    rw [sub_eq_zero, sub_eq_zero]
    exact teichStretchZero_sector_boundary_iff ht.1 (ht.2.trans_lt hk) m ha hb
  have hsign : 0 < F k ↔ 0 < F 0 := by
    constructor
    · intro hpos
      by_contra hnot
      have hle : F 0 ≤ 0 := le_of_not_gt hnot
      obtain ⟨t, ht, hzt⟩ := intermediate_value_Icc hk0 hF ⟨hle, hpos.le⟩
      have hend : F k = 0 := (hzero k ⟨hk0, le_rfl⟩).mpr ((hzero t ht).mp hzt)
      exact hpos.ne' hend
    · intro hpos
      by_contra hnot
      have hle : F k ≤ 0 := le_of_not_gt hnot
      obtain ⟨t, ht, hzt⟩ := intermediate_value_Icc' hk0 hF ⟨hle, hpos.le⟩
      exact hpos.ne' ((hzero t ht).mp hzt)
  rw [hF0] at hsign
  simpa only [F, sub_pos] using hsign

/-- The same invariant sector criterion in the cone exponent used by the
actual quadratic distance formulas. -/
theorem teichStretchZero_cone_sector_iff {k : ℝ} (hk0 : 0 ≤ k) (hk : k < 1)
    (m : ℕ) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Real.cos (Real.pi / (((m : ℝ) + 2) / 2)) *
        ‖teichStretchZero k m b / teichStretchZero k m a‖ <
          (teichStretchZero k m b / teichStretchZero k m a).re ↔
      Real.cos (Real.pi / (((m : ℝ) + 2) / 2)) * ‖b / a‖ < (b / a).re := by
  have hangle : Real.pi / (((m : ℝ) + 2) / 2) = 2 * Real.pi / ((m : ℝ) + 2) := by
    field_simp
  rw [hangle]
  exact teichStretchZero_sector_iff hk0 hk m ha hb

end LowDimensionalTopology.Geometry.Teichmuller
