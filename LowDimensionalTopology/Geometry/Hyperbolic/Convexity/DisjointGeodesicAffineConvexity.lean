/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.DisjointGeodesicMidpointConvexity
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.ContinuousMidpointConvexity

/-!
# Affine endpoint motion on disjoint complete geodesics

The actual unit-speed parameters turn affine averages into genuine hyperbolic
midpoints. The geometric equality criterion therefore detects both real
endpoint parameters, including when one endpoint remains fixed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- An arithmetic midpoint in an actual unit-speed geodesic parameter is a
genuine hyperbolic midpoint. -/
theorem IsHGeodesicParam.isHMidpoint {α : ℝ → ℍ} (hα : IsHGeodesicParam α)
    (s t : ℝ) : IsHMidpoint (α s) (α t) (α ((s + t) / 2)) := by
  have he : (s + t) / 2 = midpoint ℝ s t := by
    simp only [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv]
    ring
  rw [he]
  constructor
  · by_cases hst : s = t
    · subst t
      simp only [midpoint_self, closedHSegment_self, mem_singleton_iff]
    · apply mem_closedHSegment_of_dist_triangle_eq (hα.1.injective.ne hst)
      rw [hα.1.dist_eq, hα.1.dist_eq, hα.1.dist_eq,
        dist_left_midpoint, dist_midpoint_right]
      norm_num
      ring
  · rw [hα.1.dist_eq, hα.1.dist_eq, dist_left_midpoint, dist_midpoint_right]

/-- Distance between points on two disjoint genuine complete geodesics is
midpoint convex in both affine endpoint parameters. Equality detects both
parameters separately. -/
theorem disjoint_geodesicParams_midpoint_distance {α β : ℝ → ℍ}
    (hα : IsHGeodesicParam α) (hβ : IsHGeodesicParam β)
    (hdisj : Disjoint (range α) (range β)) (s t u v : ℝ) :
    dist (α ((s + t) / 2)) (β ((u + v) / 2)) ≤
        (dist (α s) (β u) + dist (α t) (β v)) / 2 ∧
      (dist (α ((s + t) / 2)) (β ((u + v) / 2)) =
        (dist (α s) (β u) + dist (α t) (β v)) / 2 ↔ s = t ∧ u = v) := by
  obtain ⟨hle, heq⟩ := disjoint_isHLine_midpoint_distance hα.2 hβ.2 hdisj
    (mem_range_self s) (mem_range_self t) (mem_range_self u) (mem_range_self v)
    (hα.isHMidpoint s t) (hβ.isHMidpoint u v)
  exact ⟨hle, heq.trans (and_congr hα.1.injective.eq_iff hβ.1.injective.eq_iff)⟩

/-- If at least one real endpoint parameter changes, the distance midpoint
inequality between two disjoint genuine geodesics is strict. -/
theorem disjoint_geodesicParams_strict_midpoint_distance {α β : ℝ → ℍ}
    (hα : IsHGeodesicParam α) (hβ : IsHGeodesicParam β)
    (hdisj : Disjoint (range α) (range β)) (s t u v : ℝ)
    (hne : s ≠ t ∨ u ≠ v) :
    dist (α ((s + t) / 2)) (β ((u + v) / 2)) <
      (dist (α s) (β u) + dist (α t) (β v)) / 2 := by
  obtain ⟨hle, heq⟩ := disjoint_geodesicParams_midpoint_distance hα hβ hdisj s t u v
  apply lt_of_le_of_ne hle
  intro he
  obtain ⟨hst, huv⟩ := heq.mp he
  rcases hne with hst' | huv'
  · exact hst' hst
  · exact huv' huv

/-- Any nonconstant pair of affine endpoint motions gives a strictly
midpoint-convex actual geodesic distance. -/
theorem disjoint_geodesicParams_affine_strict_midpoint_distance {α β : ℝ → ℍ}
    (hα : IsHGeodesicParam α) (hβ : IsHGeodesicParam β)
    (hdisj : Disjoint (range α) (range β)) (a b c d : ℝ)
    (hvelocity : a ≠ 0 ∨ c ≠ 0) (s t : ℝ) (hst : s ≠ t) :
    dist (α (a * ((s + t) / 2) + b)) (β (c * ((s + t) / 2) + d)) <
      (dist (α (a * s + b)) (β (c * s + d)) +
        dist (α (a * t + b)) (β (c * t + d))) / 2 := by
  have ha : (a * s + b + (a * t + b)) / 2 = a * ((s + t) / 2) + b := by ring
  have hc : (c * s + d + (c * t + d)) / 2 = c * ((s + t) / 2) + d := by ring
  rw [← ha, ← hc]
  apply disjoint_geodesicParams_strict_midpoint_distance hα hβ hdisj
  rcases hvelocity with ha | hc
  · left
    intro he
    exact hst (mul_left_cancel₀ ha (add_right_cancel he))
  · right
    intro he
    exact hst (mul_left_cancel₀ hc (add_right_cancel he))

/-- Distance between nonconstant affine endpoint motions on two disjoint
genuine complete geodesics is strictly convex on the real line. -/
theorem disjoint_geodesicParams_affine_strictConvexOn {α β : ℝ → ℍ}
    (hα : IsHGeodesicParam α) (hβ : IsHGeodesicParam β)
    (hdisj : Disjoint (range α) (range β)) (a b c d : ℝ)
    (hvelocity : a ≠ 0 ∨ c ≠ 0) :
    StrictConvexOn ℝ univ (fun t : ℝ => dist (α (a * t + b)) (β (c * t + d))) := by
  apply Auxiliary.Analysis.strictConvexOn_univ_of_continuous_strict_midpoint
  · exact (hα.1.continuous.comp
      ((continuous_const.mul continuous_id).add continuous_const)).dist
      (hβ.1.continuous.comp
        ((continuous_const.mul continuous_id).add continuous_const))
  · exact disjoint_geodesicParams_affine_strict_midpoint_distance
      hα hβ hdisj a b c d hvelocity

/-- A finite family of actual disjoint-line segments has a strict summed
midpoint inequality as soon as one endpoint parameter changes. -/
theorem finite_disjoint_geodesicParams_strict_midpoint_distance {n : ℕ}
    (α β : Fin n → ℝ → ℍ)
    (hα : ∀ i, IsHGeodesicParam (α i)) (hβ : ∀ i, IsHGeodesicParam (β i))
    (hdisj : ∀ i, Disjoint (range (α i)) (range (β i)))
    (s t u v : Fin n → ℝ) (hne : ∃ i, s i ≠ t i ∨ u i ≠ v i) :
    (∑ i, dist (α i ((s i + t i) / 2)) (β i ((u i + v i) / 2))) <
      ((∑ i, dist (α i (s i)) (β i (u i))) +
        (∑ i, dist (α i (t i)) (β i (v i)))) / 2 := by
  have hsum :
      (∑ i, dist (α i ((s i + t i) / 2)) (β i ((u i + v i) / 2))) <
        ∑ i, (dist (α i (s i)) (β i (u i)) +
          dist (α i (t i)) (β i (v i))) / 2 := by
    apply Finset.sum_lt_sum
    · intro i _
      exact (disjoint_geodesicParams_midpoint_distance
        (hα i) (hβ i) (hdisj i) (s i) (t i) (u i) (v i)).1
    · obtain ⟨i, hi⟩ := hne
      exact ⟨i, Finset.mem_univ _, disjoint_geodesicParams_strict_midpoint_distance
        (hα i) (hβ i) (hdisj i) (s i) (t i) (u i) (v i) hi⟩
  rw [← Finset.sum_div, Finset.sum_add_distrib] at hsum
  exact hsum

end LowDimensionalTopology.Geometry.Hyperbolic
