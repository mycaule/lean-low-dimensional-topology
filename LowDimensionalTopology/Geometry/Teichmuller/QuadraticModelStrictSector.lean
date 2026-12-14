module

public import LowDimensionalTopology.External.LiZhongQC.Ch07.S25_QuadraticDifferentials
public import Mathlib.Analysis.Complex.Arg

/-!
# Strict sector shortcuts for the normalized quadratic differential

The explicit developed segment is shorter than the two radial pieces
whenever its endpoints lie in the strict sector. The flat segment
calculation specializes the construction in the imported LiZhongQC source;
the positive-order case uses its public sector competitor directly.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC

private theorem complex_norm_sub_one_lt_of_slit {z : ℂ}
    (hz : z ∈ Complex.slitPlane) : ‖z - 1‖ < ‖z‖ + 1 := by
  have hzarg := Complex.mem_slitPlane_iff_arg.mp hz
  have hray : ¬ SameRay ℝ z (-1 : ℂ) := by
    intro h
    rcases Complex.sameRay_iff.mp h with hzero | hneg | harg
    · exact hzarg.2 hzero
    · norm_num at hneg
    · exact hzarg.1 (harg.trans Complex.arg_neg_one)
  simpa only [sub_eq_add_neg, norm_neg, norm_one] using
    norm_add_lt_of_not_sameRay hray

private theorem quadraticModel_flat_dist_le (a b : ℂ) :
    metricDist univ (phiDensity (fun w : ℂ =>
      (((0 : ℕ) + 2 : ℂ) / 2) ^ 2 * w ^ 0)) a b ≤ ENNReal.ofReal ‖b - a‖ := by
  let f : ℝ → ℂ := fun t => a + (t : ℂ) * (b - a)
  have hLip : LipschitzWith ‖b - a‖₊ f :=
    LipschitzWith.of_dist_le_mul fun s t => by
      change dist (a + (s : ℂ) * (b - a)) (a + (t : ℂ) * (b - a)) ≤ _
      simp only [dist_eq_norm]
      rw [show a + (s : ℂ) * (b - a) - (a + (t : ℂ) * (b - a)) =
        ((s : ℂ) - t) * (b - a) by ring,
        norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      simp only [coe_nnNorm, mul_comm]
      exact le_rfl
  let γ : LRCurve := ⟨f, hLip.locallyLipschitz.locallyLipschitzOn⟩
  have hpath : IsPathIn univ a b γ :=
    ⟨⟨‖b - a‖₊, hLip.lipschitzOnWith⟩, by simp [γ, f],
      by simp [γ, f], subset_univ _⟩
  have hd (t : ℝ) : HasDerivAt γ.toFun (b - a) t :=
    (hasDerivAt_ofReal_mul (b - a) t).const_add a
  have hlen : phiLength (fun w : ℂ =>
      (((0 : ℕ) + 2 : ℂ) / 2) ^ 2 * w ^ 0) γ = ENNReal.ofReal ‖b - a‖ := by
    unfold phiLength LRCurve.rhoLength phiDensity
    have hpt : ∀ t ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal (Real.sqrt ‖(((0 : ℕ) + 2 : ℂ) / 2) ^ 2 * γ.toFun t ^ 0‖) *
          ‖deriv γ.toFun t‖ₑ = ‖b - a‖ₑ := by
      intro t _
      rw [(hd t).deriv]
      simp
    rw [setLIntegral_congr_fun measurableSet_Ioo hpt, setLIntegral_const, Real.volume_Ioo]
    simp [ofReal_norm]
  exact (iInf₂_le_of_le γ hpath le_rfl).trans_eq hlen

/-- The change in radial coordinate bounds the normalized quadratic
distance from below. -/
theorem quadraticModel_radial_increment_le_dist (m : ℕ) (a b : ℂ) :
    ENNReal.ofReal (|‖b‖ ^ (((m : ℝ) + 2) / 2) - ‖a‖ ^ (((m : ℝ) + 2) / 2)|) ≤
      metricDist univ (phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m)) a b := by
  let G : ℂ → ℝ := fun w =>
    |‖w‖ ^ (((m : ℝ) + 2) / 2) - ‖a‖ ^ (((m : ℝ) + 2) / 2)|
  have hG : ∀ x : ℂ, ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ y : ℂ, ‖y - x‖ < δ →
      |G y - G x| ≤ ((((m : ℝ) + 2) / 2) *
        ‖x‖ ^ ((((m : ℝ) + 2) / 2) - 1) + ε) * ‖y - x‖ := by
    intro x ε hε
    obtain ⟨δ, hδ, hδbound⟩ := s25e_radial_hG m x ε hε
    refine ⟨δ, hδ, fun y hy => ?_⟩
    calc |G y - G x| ≤
          |(‖y‖ ^ (((m : ℝ) + 2) / 2) - ‖a‖ ^ (((m : ℝ) + 2) / 2)) -
            (‖x‖ ^ (((m : ℝ) + 2) / 2) - ‖a‖ ^ (((m : ℝ) + 2) / 2))| :=
          abs_abs_sub_abs_le_abs_sub _ _
      _ = |‖y‖ ^ (((m : ℝ) + 2) / 2) - ‖x‖ ^ (((m : ℝ) + 2) / 2)| := by
          congr 1
          ring
      _ ≤ _ := hδbound y hy
  unfold metricDist
  refine le_iInf₂ fun γ hγ => ?_
  exact s25e_cone_lower m hG (by simp only [G, sub_self, abs_zero]) hγ

/-- In the strict sector, the normalized quadratic distance is strictly
smaller than the sum of the distances along the two radial pieces. -/
theorem quadraticModel_dist_lt_radial_sum (m : ℕ) {a b : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hsector : Real.cos (Real.pi / (((m : ℝ) + 2) / 2)) * ‖b / a‖ < (b / a).re) :
    metricDist univ (phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m)) a b <
      ENNReal.ofReal (‖a‖ ^ (((m : ℝ) + 2) / 2) + ‖b‖ ^ (((m : ℝ) + 2) / 2)) := by
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  by_cases hm : m = 0
  · subst m
    have hs : -‖b / a‖ < (b / a).re := by simpa using hsector
    have hslit : b / a ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      by_cases hre : 0 < (b / a).re
      · exact Or.inl hre
      · right
        intro him
        have he := Complex.abs_re_eq_norm.mpr him
        rw [abs_of_nonpos (le_of_not_gt hre)] at he
        linarith
    have hnorm : ‖b - a‖ < ‖a‖ + ‖b‖ := by
      have he : b - a = a * (b / a - 1) := by
        rw [mul_sub, mul_div_cancel₀ _ ha, mul_one]
      rw [he, norm_mul]
      have hlt := mul_lt_mul_of_pos_left (complex_norm_sub_one_lt_of_slit hslit) hna
      rw [norm_div] at hlt
      simpa only [mul_add, mul_div_cancel₀ _ hna.ne', mul_one, add_comm] using hlt
    have he : (((0 : ℕ) : ℝ) + 2) / 2 = 1 := by norm_num
    rw [he, Real.rpow_one, Real.rpow_one]
    exact (quadraticModel_flat_dist_le a b).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hnorm)
  · let c : ℝ := ((m : ℝ) + 2) / 2
    have hmc : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    have hc : 1 < c := by
      have hmreal : (1 : ℝ) ≤ m := by exact_mod_cast hmc
      dsimp only [c]
      linarith
    have harg := s25e_sector_strict hc (div_ne_zero hb ha) hsector
    have hslit := (s25e_cpow_cpow_inv hc (div_ne_zero hb ha) harg).1
    have hlen : ‖a‖ ^ c * ‖(b / a) ^ (c : ℂ) - 1‖ < ‖a‖ ^ c + ‖b‖ ^ c := by
      have hlt := mul_lt_mul_of_pos_left (complex_norm_sub_one_lt_of_slit hslit)
        (Real.rpow_pos_of_pos hna c)
      rw [Complex.norm_cpow_real, norm_div, Real.div_rpow (norm_nonneg b) hna.le] at hlt
      simpa only [mul_add, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hna c).ne',
        mul_one, add_comm] using hlt
    let r : ℝ := ‖a‖ + ‖b‖ + 1
    have har : a ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff]
      dsimp only [r]
      linarith [norm_nonneg b]
    have hbr : b ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff]
      dsimp only [r]
      linarith [norm_nonneg a]
    obtain ⟨γ, hγ, hγlen⟩ := s25e_sector_curve m hmc har hbr ha hsector
    have hpath : IsPathIn univ a b γ := ⟨hγ.1, hγ.2.1, hγ.2.2.1, subset_univ _⟩
    have hdist : metricDist univ
        (phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m)) a b ≤
        ENNReal.ofReal (‖a‖ ^ c * ‖(b / a) ^ (c : ℂ) - 1‖) :=
      (iInf₂_le_of_le γ hpath le_rfl).trans_eq hγlen
    exact hdist.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlen)

/-- Reversing the ordered endpoints preserves the strict sector test. -/
theorem complex_strict_sector_div_swap {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    {θ : ℝ} (hsector : Real.cos θ * ‖b / a‖ < (b / a).re) :
    Real.cos θ * ‖a / b‖ < (a / b).re := by
  have hn : 0 < ‖b / a‖ := norm_pos_iff.mpr (div_ne_zero hb ha)
  have hlt := div_lt_div_of_pos_right hsector (sq_pos_of_pos hn)
  have he : Real.cos θ * ‖b / a‖ / ‖b / a‖ ^ 2 = Real.cos θ * ‖b / a‖⁻¹ := by
    rw [pow_two, div_mul_eq_div_div, mul_div_cancel_right₀ _ hn.ne', div_eq_mul_inv]
  rw [he] at hlt
  have heq : a / b = (b / a)⁻¹ := (inv_div b a).symm
  rw [heq, norm_inv, Complex.inv_re, Complex.normSq_eq_norm_sq]
  exact hlt

end LowDimensionalTopology.Geometry.Teichmuller
