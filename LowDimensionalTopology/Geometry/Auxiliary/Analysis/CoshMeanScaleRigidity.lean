/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.CoshArcoshStrictConvexity

/-! A nondegenerate two-point hyperbolic-cosine mean identity has exactly
one positive common length scale. The proof compares the same two means
under the strictly convex dilation in cosine coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis

/-- Strict convexity distinguishes two nested equal-sum pairs. -/
theorem strictConvexOn_pair_sum_lt
    {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Ici 1) f)
    {a b c d : ℝ} (hc : 1 ≤ c) (hab : a ≤ b) (hca : c < a) (hbd : b < d)
    (hsum : a + b = c + d) : f a + f b < f c + f d := by
  have hcd : c < d := hca.trans_le (hab.trans hbd.le)
  let w₀ := (d - a) / (d - c)
  let w₁ := (a - c) / (d - c)
  have hw₀ : 0 < w₀ := div_pos (sub_pos.mpr (hab.trans_lt hbd)) (sub_pos.mpr hcd)
  have hw₁ : 0 < w₁ := div_pos (sub_pos.mpr hca) (sub_pos.mpr hcd)
  have hw₀w₁ : w₀ + w₁ = 1 := by dsimp [w₀, w₁]; field_simp; ring
  have ha : w₀ * c + w₁ * d = a := by dsimp [w₀, w₁]; field_simp; ring
  have hb : w₁ * c + w₀ * d = b := by
    have he : w₀ * c + w₁ * d + (w₁ * c + w₀ * d) = c + d := by
      calc
        _ = (w₀ + w₁) * (c + d) := by ring
        _ = c + d := by rw [hw₀w₁, one_mul]
    linarith
  have hd : 1 ≤ d := hc.trans hcd.le
  have hA := hf.2 hc hd hcd.ne hw₀ hw₁ hw₀w₁
  have hB := hf.2 hc hd hcd.ne hw₁ hw₀ (by linarith : w₁ + w₀ = 1)
  simp only [smul_eq_mul, ha, hb] at hA hB
  calc
    f a + f b < (w₀ * f c + w₁ * f d) + (w₁ * f c + w₀ * f d) := add_lt_add hA hB
    _ = (w₀ + w₁) * (f c + f d) := by ring
    _ = f c + f d := by rw [hw₀w₁, one_mul]

/-- A strict convex function distinguishes different two-point spreads
when their original sums are equal. -/
theorem strictConvexOn_pair_max_eq_of_sum_eq
    {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Ici 1) f)
    {a b c d : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hsum : a + b = c + d) (hfSum : f a + f b = f c + f d) :
    max a b = max c d := by
  have hmin₁ : 1 ≤ min a b := le_min ha hb
  have hmin₂ : 1 ≤ min c d := le_min hc hd
  have hsum' : min a b + max a b = min c d + max c d := by
    simpa only [min_add_max] using hsum
  have hfs (a b : ℝ) : f (min a b) + f (max a b) = f a + f b := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, add_comm]
  have hfSum' : f (min a b) + f (max a b) = f (min c d) + f (max c d) := by
    rw [hfs, hfs, hfSum]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt' : min c d < min a b := by linarith
    have h := strictConvexOn_pair_sum_lt hf hmin₂ (min_le_max) hlt' hlt hsum'
    linarith
  · have hgt' : min a b < min c d := by linarith
    have h := strictConvexOn_pair_sum_lt hf hmin₁ (min_le_max) hgt' hgt hsum'.symm
    linarith

theorem max_cosh_eq_cosh_max_abs (a b : ℝ) :
    max (Real.cosh a) (Real.cosh b) = Real.cosh (max |a| |b|) := by
  rcases le_total |a| |b| with h | h
  · rw [max_eq_right h, Real.cosh_abs, max_eq_right (Real.cosh_le_cosh.mpr h)]
  · rw [max_eq_left h, Real.cosh_abs, max_eq_left (Real.cosh_le_cosh.mpr h)]

private theorem cosh_mean_scale_gt_one_impossible
    (a b c d s : ℝ) (hs : 1 < s)
    (hmean : Real.cosh a + Real.cosh b = Real.cosh c + Real.cosh d)
    (hspread : max |a| |b| ≠ max |c| |d|)
    (hscaled : Real.cosh (s * a) + Real.cosh (s * b) =
      Real.cosh (s * c) + Real.cosh (s * d)) : False := by
  let f : ℝ → ℝ := fun z => Real.cosh (s * Real.arcosh z)
  have hf : StrictConvexOn ℝ (Ici 1) f := strictConvexOn_cosh_mul_arcosh hs
  have hfc (u : ℝ) : f (Real.cosh u) = Real.cosh (s * u) := by
    change Real.cosh (s * Real.arcosh (Real.cosh u)) = _
    rw [← Real.cosh_abs u, Real.arcosh_cosh (abs_nonneg u)]
    have he : s * |u| = |s * u| := by rw [abs_mul, abs_of_pos (lt_trans zero_lt_one hs)]
    rw [he, Real.cosh_abs]
  have hmax := strictConvexOn_pair_max_eq_of_sum_eq hf
    (Real.one_le_cosh a) (Real.one_le_cosh b) (Real.one_le_cosh c) (Real.one_le_cosh d)
    hmean (by simpa only [hfc] using hscaled)
  rw [max_cosh_eq_cosh_max_abs, max_cosh_eq_cosh_max_abs] at hmax
  exact hspread (Real.cosh_strictMonoOn.injOn (le_max_of_le_left (abs_nonneg a))
    (le_max_of_le_left (abs_nonneg c)) hmax)

/-- A nondegenerate exact cosine mean cannot remain true after a
different common positive length scale. Signs of the four parameters are free. -/
theorem cosh_mean_scale_eq_one
    (a b c d s : ℝ) (hs : 0 < s)
    (hmean : Real.cosh a + Real.cosh b = Real.cosh c + Real.cosh d)
    (hspread : max |a| |b| ≠ max |c| |d|)
    (hscaled : Real.cosh (s * a) + Real.cosh (s * b) =
      Real.cosh (s * c) + Real.cosh (s * d)) : s = 1 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hinv : 1 < s⁻¹ := (one_lt_inv₀ hs).mpr hlt
    have hspread' : max |s * a| |s * b| ≠ max |s * c| |s * d| := by
      simp only [abs_mul, abs_of_pos hs, ← mul_max_of_nonneg _ _ hs.le]
      exact fun h => hspread (mul_left_cancel₀ (ne_of_gt hs) h)
    apply cosh_mean_scale_gt_one_impossible (s * a) (s * b) (s * c) (s * d) s⁻¹ hinv
      hscaled hspread'
    simpa only [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hs), one_mul] using hmean
  · exact cosh_mean_scale_gt_one_impossible a b c d s hgt hmean hspread hscaled

end LowDimensionalTopology.Geometry.Auxiliary.Analysis
