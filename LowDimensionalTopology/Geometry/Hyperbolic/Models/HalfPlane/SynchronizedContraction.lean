/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.StraightContraction

/-! A common straight contraction does not increase hyperbolic distances
at equal times. Its discretizations will compare neighbouring orbit points. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Hyperbolic

open scoped UpperHalfPlane unitInterval
open Filter Metric

private theorem contraction_im_bound (o z : ℍ) (t : I) :
    t.val * z.im ≤ (halfPlaneStraightContraction o (t, z)).im := by
  change _ ≤ ((1 - t.val) • (o : ℂ) + t.val • (z : ℂ)).im
  rw [Complex.add_im, Complex.smul_im, Complex.smul_im, smul_eq_mul, smul_eq_mul]
  exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr t.property.2) o.im_pos.le)

/-- Contracting toward a common point by the same Euclidean affine
parameter is nonexpanding for the actual upper half-plane metric. -/
theorem halfPlaneStraightContraction_dist_le (o z w : ℍ) (t : I) :
    dist (halfPlaneStraightContraction o (t, z)) (halfPlaneStraightContraction o (t, w)) ≤
      dist z w := by
  let a := halfPlaneStraightContraction o (t, z)
  let b := halfPlaneStraightContraction o (t, w)
  have he : dist (a : ℂ) b = t.val * dist (z : ℂ) w := by
    change dist ((1 - t.val) • (o : ℂ) + t.val • (z : ℂ))
      ((1 - t.val) • (o : ℂ) + t.val • (w : ℂ)) = _
    rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg t.property.1]
  have hs : t.val * Real.sqrt (z.im * w.im) ≤ Real.sqrt (a.im * b.im) := by
    have hm : t.val ^ 2 * (z.im * w.im) ≤ a.im * b.im := by
      rw [show t.val ^ 2 * (z.im * w.im) = t.val * z.im * (t.val * w.im) by ring]
      exact mul_le_mul (contraction_im_bound o z t) (contraction_im_bound o w t)
        (mul_nonneg t.property.1 w.im_pos.le) a.im_pos.le
    have h := Real.sqrt_le_sqrt hm
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq t.property.1] at h
  change dist a b ≤ _
  rw [UpperHalfPlane.dist_le_iff_le_sinh, UpperHalfPlane.sinh_half_dist, he]
  have h1 : 0 < 2 * Real.sqrt (a.im * b.im) := by positivity
  have h2 : 0 < 2 * Real.sqrt (z.im * w.im) := by positivity
  rw [div_le_div_iff₀ h1 h2]
  calc
    _ = dist (z : ℂ) w * (2 * (t.val * Real.sqrt (z.im * w.im))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by gcongr) dist_nonneg

/-- Synchronized radial subdivisions, held constant after the final node. -/
def radialNode (o z : ℍ) (n i : ℕ) : ℍ :=
  halfPlaneStraightContraction o (projIcc 0 1 zero_le_one (i / ((n : ℝ) + 1)), z)

@[simp] theorem radialNode_start (o z : ℍ) (n : ℕ) : radialNode o z n 0 = o := by
  simp [radialNode, halfPlaneStraightContraction_zero]

@[simp] theorem radialNode_end (o z : ℍ) (n : ℕ) : radialNode o z n (n + 1) = z := by
  simp [radialNode, div_self (by positivity : (n : ℝ) + 1 ≠ 0), halfPlaneStraightContraction_one]

theorem radialNode_dist_le (o z w : ℍ) (n i : ℕ) :
    dist (radialNode o z n i) (radialNode o w n i) ≤ dist z w :=
  halfPlaneStraightContraction_dist_le _ _ _ _

/-- For each endpoint, all steps are small once the mesh is fine. The
index beyond which this holds may depend on the endpoint. -/
theorem eventually_radialNode_step (o z : ℍ) :
    ∀ᶠ n : ℕ in atTop, ∀ i, dist (radialNode o z n i) (radialNode o z n (i + 1)) ≤ 1 := by
  obtain ⟨K, hK⟩ := halfPlaneStraightContraction_lipschitz o z
  have ht : Tendsto (fun n : ℕ => (K : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (K : ℝ)
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn i
  refine (hK.dist_le_mul _ _).trans ((mul_le_mul_of_nonneg_left
    ((LipschitzWith.projIcc (zero_le_one : (0 : ℝ) ≤ 1)).dist_le_mul _ _)
    K.coe_nonneg).trans ?_)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Nat.cast_succ, ← sub_div]
  rw [show (i : ℝ) - (i + 1) = -1 by ring, neg_div, abs_neg, abs_of_nonneg (by positivity)]
  exact hn.le


end LowDimensionalTopology.Geometry.Hyperbolic
