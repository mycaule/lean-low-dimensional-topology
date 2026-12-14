/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.External.LiZhongQC.Basic

/-! A compact subset of the actual upper half-plane fits in one Euclidean
disc whose closure still lies in that half-plane. Thus finite quadratic
polygons can be normalized in precisely the affine coordinates required
by the original extraction contract. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Complex

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC

/-- One actual Euclidean disc contains the supplied compact trace and
still has its whole closed disc in the original upper half-plane. -/
theorem compact_upperHalf_subset_ball
    {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ upperHalf) :
    ∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ K ⊆ ball c r ∧ closedBall c r ⊆ upperHalf := by
  by_cases hne : K.Nonempty
  · obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_im.continuousOn
    let m : ℝ := z₀.im
    have hm : 0 < m := hKH hz₀
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    have hR0 : 0 ≤ R := (norm_nonneg z₀).trans (hR z₀ hz₀)
    have hmR : m ≤ R := (Complex.im_le_norm z₀).trans (hR z₀ hz₀)
    let T : ℝ := (R ^ 2 + 1) / m
    have hTm : T * m = R ^ 2 + 1 := div_mul_cancel₀ _ hm.ne'
    have hmT : m < T := by nlinarith [sq_nonneg (R - m)]
    have hT : 0 < T := hm.trans hmT
    let c : ℂ := (T : ℂ) * I
    let r : ℝ := T - m / 2
    have hr : 0 < r := by dsimp only [r]; linarith
    have hrT : r < T := by dsimp only [r]; linarith
    refine ⟨c, r, hr, ?_, ?_⟩
    · intro z hz
      have him : m ≤ z.im := hmin hz
      have hznorm : ‖z‖ ≤ R := hR z hz
      have hsq : z.re ^ 2 + z.im ^ 2 ≤ R ^ 2 := by
        have hh := sq_le_sq₀ (norm_nonneg z) hR0 |>.mpr hznorm
        rw [Complex.sq_norm, Complex.normSq_apply] at hh
        simpa only [pow_two] using hh
      have hdist : dist z c ^ 2 = z.re ^ 2 + (z.im - T) ^ 2 := by
        rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
        simp only [c, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
          sub_zero, mul_one, add_zero, pow_two]
      have hstrict : dist z c ^ 2 < r ^ 2 := by
        dsimp only [r]
        nlinarith [mul_nonneg hT.le (sub_nonneg.mpr him)]
      rw [mem_ball]
      nlinarith [dist_nonneg (x := z) (y := c)]
    · intro z hz
      have hd : ‖z - c‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hz
      have him : |z.im - T| ≤ r := by
        have hh := (Complex.abs_im_le_norm (z - c)).trans hd
        simpa only [c, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero] using hh
      change 0 < z.im
      linarith [(abs_le.mp him).1]
  · have hKempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨I, 1 / 2, by norm_num, by rw [hKempty]; exact empty_subset _, ?_⟩
    intro z hz
    have hh : |z.im - 1| ≤ 1 / 2 := by
      have hd : ‖z - I‖ ≤ 1 / 2 := by simpa only [mem_closedBall, dist_eq_norm] using hz
      simpa only [Complex.sub_im, Complex.I_im] using (Complex.abs_im_le_norm (z - I)).trans hd
    change 0 < z.im
    linarith [(abs_le.mp hh).1]

/-- The original affine unit-disc coordinates can be chosen to cover any
supplied compact upper-half-plane trace. -/
theorem compact_upperHalf_affine_disc
    {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ upperHalf) :
    ∃ c : ℂ, ∃ r : ℝ, 0 < r ∧
      MapsTo (fun w : ℂ => c + (r : ℂ) * w) unitDisc upperHalf ∧
      K ⊆ (fun w : ℂ => c + (r : ℂ) * w) '' unitDisc := by
  obtain ⟨c, r, hr, hKball, hball⟩ := compact_upperHalf_subset_ball hK hKH
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  refine ⟨c, r, hr, ?_, ?_⟩
  · intro w hw
    apply hball
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    have hwn : ‖w‖ < 1 := by simpa only [unitDisc, mem_ball, dist_zero_right] using hw
    nlinarith
  · intro z hz
    refine ⟨(z - c) / (r : ℂ), ?_, ?_⟩
    · rw [unitDisc, mem_ball, dist_zero_right, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr, div_lt_one hr]
      simpa only [mem_ball, dist_eq_norm] using hKball hz
    · field_simp [hrne]
      ring

end LowDimensionalTopology.Geometry.Teichmuller
