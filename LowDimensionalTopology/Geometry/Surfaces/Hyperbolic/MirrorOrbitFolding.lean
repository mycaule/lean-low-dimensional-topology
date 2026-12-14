/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SupportingLineRigidity
public import LowDimensionalTopology.Geometry.Fuchsian.FundamentalDomain.NativeIsometryDiscontinuity

/-! Minimizing in the orbit of a chosen point under reflection symmetries. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian

open scoped Pointwise

private theorem finite_bounded_coset
    (G : Subgroup (ℍ ≃ᵢ ℍ)) [DiscreteTopology G] (s : ℍ ≃ᵢ ℍ) (x y : ℍ) (r : ℝ) :
    {g : ℍ ≃ᵢ ℍ | s * g ∈ G ∧ dist x (g y) ≤ r}.Finite := by
  let _ := nativeIsometrySubgroup_properlyDiscontinuous G
  have hf := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G)
    (isCompact_singleton (x := y)) (isCompact_closedBall (s x) r)
  apply (hf.image (fun g : G => s⁻¹ * g.val)).subset
  intro g hg
  refine ⟨⟨s * g,hg.1⟩,?_,inv_mul_cancel_left _ _⟩
  refine ⟨_,mem_image_of_mem _ (mem_singleton y),?_⟩
  change s (g y) ∈ Metric.closedBall (s x) r
  rw [Metric.mem_closedBall, s.dist_eq,dist_comm]
  exact hg.2

/-- In a discrete group and one of its cosets, one can simultaneously
fold into the half-spaces of all mirrors preserving the allowed set.
The allowed set can for instance impose a constraint on the first line. -/
theorem mirror_orbit_folding (G : Subgroup (ℍ ≃ᵢ ℍ)) [DiscreteTopology G]
    (s : ℍ ≃ᵢ ℍ) (T : Set (ℍ ≃ᵢ ℍ)) (hT : 1 ∈ T)
    (hTG : ∀ g ∈ T, g ∈ G ∨ s * g ∈ G) (x y : ℍ) :
    ∃ g ∈ T, ∀ R : HalfPlaneLine, halfPlaneLineReflectionIsometry R * g ∈ T →
      0 ≤ R.normalTimeAt x * R.normalTimeAt (g y) := by
  classical
  let V := {g ∈ T | dist x (g y) ≤ dist x y}
  have hV : V.Finite := by
    apply ((finite_bounded_coset G 1 x y (dist x y)).union
      (finite_bounded_coset G s x y (dist x y))).subset
    intro g hg
    exact (hTG g hg.1).imp (fun h => ⟨by rw [one_mul]; exact h, hg.2⟩) (fun h => ⟨h,hg.2⟩)
  have ho : (1 : ℍ ≃ᵢ ℍ) ∈ V := ⟨hT,le_rfl⟩
  obtain ⟨g,hg,hmin⟩ := Finset.exists_min_image hV.toFinset (fun g => dist x (g y))
    ⟨1,hV.mem_toFinset.mpr ho⟩
  have hg' := hV.mem_toFinset.mp hg
  refine ⟨g,hg'.1,?_⟩
  intro R hR
  have hle : dist x (g y) ≤ dist x (R.reflection (g y)) := by
    rcases le_total (dist x (R.reflection (g y))) (dist x y) with h | h
    · exact hmin _ (hV.mem_toFinset.mpr ⟨hR,h⟩)
    · exact hg'.2.trans h
  have hcos := Real.cosh_le_cosh.mpr (show |dist x (g y)| ≤ |dist x (R.reflection (g y))| by
    simpa only [abs_of_nonneg dist_nonneg] using hle)
  linarith [triangleArea_reflection_cosh R x (g y)]

end LowDimensionalTopology.Geometry.Hyperbolic
