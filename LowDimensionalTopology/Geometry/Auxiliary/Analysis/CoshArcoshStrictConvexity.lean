/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.Convex.Deriv

/-! Strict convexity of the hyperbolic cosine after a genuine common
length dilation, expressed in the original cosine coordinate. This detects
the absolute scale in a nondegenerate two-point cosine mean identity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis

private theorem hasDerivAt_mul_cosh_div_sinh {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u : ℝ => u * Real.cosh u / Real.sinh u)
      ((Real.cosh x * Real.sinh x - x) / Real.sinh x ^ 2) x := by
  have hn : Real.sinh x ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hx)
  have hd := ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).div (Real.hasDerivAt_sinh x) hn
  change HasDerivAt (fun u : ℝ => u * Real.cosh u / Real.sinh u)
    (((1 * Real.cosh x + x * Real.sinh x) * Real.sinh x -
      (x * Real.cosh x) * Real.cosh x) / Real.sinh x ^ 2) x at hd
  have he : ((1 * Real.cosh x + x * Real.sinh x) * Real.sinh x -
      (x * Real.cosh x) * Real.cosh x) = Real.cosh x * Real.sinh x - x := by
    nlinarith [Real.cosh_sq_sub_sinh_sq x]
  simpa only [he] using hd

/-- The elementary function `x coth x` is strictly increasing for positive x. -/
theorem strictMonoOn_mul_cosh_div_sinh :
    StrictMonoOn (fun x : ℝ => x * Real.cosh x / Real.sinh x) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) ?_ ?_
  · intro x hx
    exact (hasDerivAt_mul_cosh_div_sinh hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : 0 < x := interior_subset hx
    rw [(hasDerivAt_mul_cosh_div_sinh hx').deriv]
    have hs : 2 * x < Real.sinh (2 * x) := Real.self_lt_sinh_iff.mpr (by linarith)
    rw [Real.sinh_two_mul] at hs
    exact div_pos (by linarith) (sq_pos_of_pos (Real.sinh_pos_iff.mpr hx'))

private theorem hasDerivAt_sinh_mul_div_sinh (c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u : ℝ => Real.sinh (c * u) / Real.sinh u)
      ((c * Real.cosh (c * x) * Real.sinh x - Real.sinh (c * x) * Real.cosh x) /
        Real.sinh x ^ 2) x := by
  have hn : Real.sinh x ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hx)
  have hd := ((Real.hasDerivAt_sinh (c * x)).comp x ((hasDerivAt_id x).const_mul c)).div
    (Real.hasDerivAt_sinh x) hn
  convert hd using 1
  · rfl
  · simp only [Function.comp_apply, mul_one]
    ring

/-- Dilation by a factor greater than one strictly increases the ratio
of the two positive hyperbolic sines as the original parameter increases. -/
theorem strictMonoOn_sinh_mul_div_sinh {c : ℝ} (hc : 1 < c) :
    StrictMonoOn (fun x : ℝ => Real.sinh (c * x) / Real.sinh x) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) ?_ ?_
  · intro x hx
    exact (hasDerivAt_sinh_mul_div_sinh c hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : 0 < x := interior_subset hx
    have hcx : x < c * x := by nlinarith
    have hcx' : 0 < c * x := hx'.trans hcx
    have hh := strictMonoOn_mul_cosh_div_sinh hx' hcx' hcx
    have hs : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx'
    have hcs : 0 < Real.sinh (c * x) := Real.sinh_pos_iff.mpr hcx'
    have hnum : 0 < c * Real.cosh (c * x) * Real.sinh x -
        Real.sinh (c * x) * Real.cosh x := by
      rw [div_lt_div_iff₀ hs hcs] at hh
      nlinarith
    rw [(hasDerivAt_sinh_mul_div_sinh c hx').deriv]
    exact div_pos hnum (sq_pos_of_pos hs)

/-- The original cosine coordinate turns every dilation greater than
one into a strictly convex function on its full positive-length domain. -/
theorem strictConvexOn_cosh_mul_arcosh {c : ℝ} (hc : 1 < c) :
    StrictConvexOn ℝ (Ici 1) (fun z : ℝ => Real.cosh (c * Real.arcosh z)) := by
  have hd (z : ℝ) (hz : 1 < z) :
      HasDerivAt (fun z : ℝ => Real.cosh (c * Real.arcosh z))
        (c * (Real.sinh (c * Real.arcosh z) / Real.sinh (Real.arcosh z))) z := by
    have h := (Real.hasDerivAt_cosh (c * Real.arcosh z)).comp z
      ((Real.hasDerivAt_arcosh hz).const_mul c)
    rw [← Real.sinh_arcosh hz.le] at h
    convert h using 1
    · rfl
    · ring
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ici _) ?_ ?_
  · exact Real.continuous_cosh.comp_continuousOn
      (continuousOn_const.mul Real.continuousOn_arcosh)
  · intro x hx y hy hxy
    rw [interior_Ici, mem_Ioi] at hx hy
    rw [(hd x hx).deriv, (hd y hy).deriv]
    apply mul_lt_mul_of_pos_left _ (lt_trans zero_lt_one hc)
    apply strictMonoOn_sinh_mul_div_sinh hc (Real.arcosh_pos hx) (Real.arcosh_pos hy)
    exact (Real.arcosh_lt_arcosh (by linarith) (by linarith)).mpr hxy

/-- A genuine contraction strictly decreases the ratio of the two
positive hyperbolic sines as the original parameter increases. -/
theorem strictAntiOn_sinh_mul_div_sinh {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    StrictAntiOn (fun x : ℝ => Real.sinh (c * x) / Real.sinh x) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _) ?_ ?_
  · intro x hx
    exact (hasDerivAt_sinh_mul_div_sinh c hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : 0 < x := interior_subset hx
    have hcx : c * x < x := by nlinarith
    have hcx' : 0 < c * x := mul_pos hc hx'
    have hh := strictMonoOn_mul_cosh_div_sinh hcx' hx' hcx
    have hs : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx'
    have hcs : 0 < Real.sinh (c * x) := Real.sinh_pos_iff.mpr hcx'
    have hnum : c * Real.cosh (c * x) * Real.sinh x -
        Real.sinh (c * x) * Real.cosh x < 0 := by
      rw [div_lt_div_iff₀ hcs hs] at hh
      nlinarith
    rw [(hasDerivAt_sinh_mul_div_sinh c hx').deriv]
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hs)

/-- Every genuine contraction is strictly concave in the original
cosine coordinate, including the zero-length endpoint of that coordinate. -/
theorem strictConcaveOn_cosh_mul_arcosh {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    StrictConcaveOn ℝ (Ici 1) (fun z : ℝ => Real.cosh (c * Real.arcosh z)) := by
  have hd (z : ℝ) (hz : 1 < z) :
      HasDerivAt (fun z : ℝ => Real.cosh (c * Real.arcosh z))
        (c * (Real.sinh (c * Real.arcosh z) / Real.sinh (Real.arcosh z))) z := by
    have h := (Real.hasDerivAt_cosh (c * Real.arcosh z)).comp z
      ((Real.hasDerivAt_arcosh hz).const_mul c)
    rw [← Real.sinh_arcosh hz.le] at h
    convert h using 1
    · rfl
    · ring
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici _) ?_ ?_
  · exact Real.continuous_cosh.comp_continuousOn
      (continuousOn_const.mul Real.continuousOn_arcosh)
  · intro x hx y hy hxy
    rw [interior_Ici, mem_Ioi] at hx hy
    rw [(hd x hx).deriv, (hd y hy).deriv]
    apply mul_lt_mul_of_pos_left _ hc
    apply strictAntiOn_sinh_mul_div_sinh hc hc1 (Real.arcosh_pos hx) (Real.arcosh_pos hy)
    exact (Real.arcosh_lt_arcosh (by linarith) (by linarith)).mpr hxy

end LowDimensionalTopology.Geometry.Auxiliary.Analysis
