/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.CoshMeanScaleRigidity

/-! The nondegenerate cosine mean changes sign across its unique positive
scale. These strict signs give stable nearby roots by the intermediate
value theorem and therefore continuous recovery of the absolute scale. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis

/-- The defect in a two-point cosine mean at the given common scale. -/
def coshMeanDifference (a b c d s : ℝ) : ℝ :=
  Real.cosh (s * a) + Real.cosh (s * b) - Real.cosh (s * c) - Real.cosh (s * d)

private theorem map_min_add_map_max (f : ℝ → ℝ) (a b : ℝ) :
    f (min a b) + f (max a b) = f a + f b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, add_comm]

/-- A strict convex function strictly separates equal-sum pairs whose
larger entries are different. -/
theorem strictConvexOn_pair_sum_lt_of_max_lt
    {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Ici 1) f)
    {a b c d : ℝ} (_ha : 1 ≤ a) (_hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hsum : a + b = c + d) (hmax : max a b < max c d) :
    f a + f b < f c + f d := by
  have hsum' : min a b + max a b = min c d + max c d := by
    simpa only [min_add_max] using hsum
  have hmin : min c d < min a b := by linarith
  have h := strictConvexOn_pair_sum_lt hf (le_min hc hd) min_le_max hmin hmax hsum'
  simpa only [map_min_add_map_max] using h

private theorem cosh_mul_arcosh_cosh (s u : ℝ) :
    Real.cosh (s * Real.arcosh (Real.cosh u)) = Real.cosh (s * u) := by
  rw [← Real.cosh_abs u, Real.arcosh_cosh (abs_nonneg u)]
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
  · rw [abs_of_nonpos hu, mul_neg, Real.cosh_neg]

/-- For the smaller-spread pair, a dilation greater than one makes the
cosine mean defect strictly negative. -/
theorem coshMeanDifference_neg_of_one_lt
    (a b c d s : ℝ) (hs : 1 < s)
    (hmean : Real.cosh a + Real.cosh b = Real.cosh c + Real.cosh d)
    (hspread : max |a| |b| < max |c| |d|) : coshMeanDifference a b c d s < 0 := by
  have hmax : max (Real.cosh a) (Real.cosh b) < max (Real.cosh c) (Real.cosh d) := by
    rw [max_cosh_eq_cosh_max_abs, max_cosh_eq_cosh_max_abs]
    exact Real.cosh_strictMonoOn (le_max_of_le_left (abs_nonneg a))
      (le_max_of_le_left (abs_nonneg c)) hspread
  have h := strictConvexOn_pair_sum_lt_of_max_lt (strictConvexOn_cosh_mul_arcosh hs)
    (Real.one_le_cosh a) (Real.one_le_cosh b) (Real.one_le_cosh c) (Real.one_le_cosh d) hmean hmax
  simp only [cosh_mul_arcosh_cosh] at h
  dsimp [coshMeanDifference]
  linarith

/-- For the smaller-spread pair, a genuine positive contraction makes
the cosine mean defect strictly positive. -/
theorem coshMeanDifference_pos_of_lt_one
    (a b c d s : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (hmean : Real.cosh a + Real.cosh b = Real.cosh c + Real.cosh d)
    (hspread : max |a| |b| < max |c| |d|) : 0 < coshMeanDifference a b c d s := by
  have hmax : max (Real.cosh a) (Real.cosh b) < max (Real.cosh c) (Real.cosh d) := by
    rw [max_cosh_eq_cosh_max_abs, max_cosh_eq_cosh_max_abs]
    exact Real.cosh_strictMonoOn (le_max_of_le_left (abs_nonneg a))
      (le_max_of_le_left (abs_nonneg c)) hspread
  have h := strictConvexOn_pair_sum_lt_of_max_lt (strictConcaveOn_cosh_mul_arcosh hs hs1).neg
    (Real.one_le_cosh a) (Real.one_le_cosh b) (Real.one_le_cosh c) (Real.one_le_cosh d) hmean hmax
  simp only [Pi.neg_apply, cosh_mul_arcosh_cosh] at h
  dsimp [coshMeanDifference]
  linarith

/-- At a nondegenerate positive root, any two positive scales on its
opposite sides have strictly opposite defect signs. -/
theorem coshMeanDifference_opposite_signs
    (a b c d s l u : ℝ) (hs : 0 < s) (hl : 0 < l) (hls : l < s) (hsu : s < u)
    (hroot : coshMeanDifference a b c d s = 0)
    (hspread : max |a| |b| ≠ max |c| |d|) :
    (0 < coshMeanDifference a b c d l ∧ coshMeanDifference a b c d u < 0) ∨
      (coshMeanDifference a b c d l < 0 ∧ 0 < coshMeanDifference a b c d u) := by
  have hmean : Real.cosh (s * a) + Real.cosh (s * b) =
      Real.cosh (s * c) + Real.cosh (s * d) := by
    dsimp [coshMeanDifference] at hroot
    linarith
  have hrescale (a b c d v : ℝ) : coshMeanDifference (s * a) (s * b) (s * c) (s * d) (v / s) =
      coshMeanDifference a b c d v := by
    simp only [coshMeanDifference, ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hs)]
  have hmax (a b : ℝ) : max |s * a| |s * b| = s * max |a| |b| := by
    rw [abs_mul, abs_mul, abs_of_pos hs, mul_max_of_nonneg _ _ hs.le]
  have hlow : 0 < l / s := div_pos hl hs
  have hlow1 : l / s < 1 := (div_lt_one hs).mpr hls
  have hupp : 1 < u / s := (one_lt_div hs).mpr hsu
  rcases lt_or_gt_of_ne hspread with hlt | hgt
  · left
    have hspread' : max |s * a| |s * b| < max |s * c| |s * d| := by
      rw [hmax, hmax]
      exact mul_lt_mul_of_pos_left hlt hs
    exact ⟨(hrescale a b c d l) ▸ coshMeanDifference_pos_of_lt_one _ _ _ _ _ hlow hlow1 hmean hspread',
      (hrescale a b c d u) ▸ coshMeanDifference_neg_of_one_lt _ _ _ _ _ hupp hmean hspread'⟩
  · right
    have hspread' : max |s * c| |s * d| < max |s * a| |s * b| := by
      rw [hmax, hmax]
      exact mul_lt_mul_of_pos_left hgt hs
    have hlo := coshMeanDifference_pos_of_lt_one _ _ _ _ _ hlow hlow1 hmean.symm hspread'
    have hup := coshMeanDifference_neg_of_one_lt _ _ _ _ _ hupp hmean.symm hspread'
    rw [hrescale] at hlo hup
    dsimp [coshMeanDifference] at hlo hup ⊢
    exact ⟨by linarith, by linarith⟩

/-- Every nondegenerate cosine mean has at most one positive root. -/
theorem coshMeanDifference_positive_root_unique
    (a b c d s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hspread : max |a| |b| ≠ max |c| |d|)
    (hsroot : coshMeanDifference a b c d s = 0)
    (htroot : coshMeanDifference a b c d t = 0) : s = t := by
  have hmean : Real.cosh (s * a) + Real.cosh (s * b) =
      Real.cosh (s * c) + Real.cosh (s * d) := by
    dsimp [coshMeanDifference] at hsroot
    linarith
  have hspread' : max |s * a| |s * b| ≠ max |s * c| |s * d| := by
    simp only [abs_mul, abs_of_pos hs, ← mul_max_of_nonneg _ _ hs.le]
    exact fun h => hspread (mul_left_cancel₀ (ne_of_gt hs) h)
  have he : t / s = 1 := by
    apply cosh_mean_scale_eq_one (s * a) (s * b) (s * c) (s * d) (t / s)
      (div_pos ht hs) hmean hspread'
    simp only [← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hs)]
    dsimp [coshMeanDifference] at htroot
    linarith
  exact ((div_eq_one_iff_eq (ne_of_gt hs)).mp he).symm

end LowDimensionalTopology.Geometry.Auxiliary.Analysis
