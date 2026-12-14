/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OrderedMirrorCoordinates

/-! Two full geodesics in the frontier of a connected open region coincide or miss each other. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian

open scoped MatrixGroups

private theorem vertical_crossing_has_opposite_points
    (A : HalfPlaneLine) (h : A ≠ .vertical 0) {p : ℍ} (hp : p ∈ A.carrier) (hp' : p.re = 0) :
    ∃ x y : ℍ, x.re = 0 ∧ y.re = 0 ∧ A.normalTimeAt x * A.normalTimeAt y < 0 := by
  cases A with
  | vertical a =>
    change p.re = a at hp
    exact (h (by rw [← hp, hp'])).elim
  | circle c r hr =>
    let x := metricProbe 0 (p.im / 2) (by positivity)
    let y := metricProbe 0 (2 * p.im) (by positivity)
    have hp₀ := norm_sub_real_sq c p
    change ‖(p : ℂ) - (c : ℂ)‖ = r at hp
    rw [hp, hp'] at hp₀
    refine ⟨x,y,rfl,rfl,mul_neg_of_pos_of_neg ?_ ?_⟩
    · rw [HalfPlaneLine.normalTimeAt_circle]
      apply div_pos _ (by positivity)
      change 0 < -((0 - c) ^ 2 + (p.im / 2) ^ 2 - r ^ 2)
      nlinarith [sq_pos_of_pos p.im_pos]
    · rw [HalfPlaneLine.normalTimeAt_circle]
      apply div_neg_of_neg_of_pos _ (by positivity)
      change -((0 - c) ^ 2 + (2 * p.im) ^ 2 - r ^ 2) < 0
      nlinarith [sq_pos_of_pos p.im_pos]

theorem supporting_lines_disjoint {U : Set ℍ} (hu : IsOpen U) (hc : IsPreconnected U)
    (A B : HalfPlaneLine) (hA : A.carrier ⊆ frontier U) (hB : B.carrier ⊆ frontier U)
    (h : A ≠ B) : Disjoint A.carrier B.carrier := by
  obtain ⟨g,_,hg⟩ := B.exists_mobius_map (.vertical 0)
  have he := HalfPlaneLine.carrier_injective ((B.realGLMap_carrier g).trans hg)
  apply disjoint_left.mpr
  intro p hp hp'
  have hn : A.realGLMap g ≠ .vertical 0 := fun he' =>
    h (HalfPlaneLine.realGLMap_injective g (he'.trans he.symm))
  obtain ⟨x,y,hx,hy,hxy⟩ := vertical_crossing_has_opposite_points _ hn
    ((A.realGLMap_mem_carrier g p).mpr hp)
    (show g • p ∈ (HalfPlaneLine.vertical 0).carrier from hg ▸ mem_image_of_mem _ hp')
  change x ∈ (HalfPlaneLine.vertical 0).carrier at hx
  change y ∈ (HalfPlaneLine.vertical 0).carrier at hy
  rw [← hg] at hx hy
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨w,hw,rfl⟩ := hy
  rw [A.normalTimeAt_mul_realGL] at hxy
  apply hxy.not_ge
  apply le_of_lt (A.normalTimeAt_mul_pos_of_closure hu hc hA
    (frontier_subset_closure (hB hz)) (frontier_subset_closure (hB hw)) _ _)
  · exact fun hz' => left_ne_zero_of_mul hxy.ne ((A.normalTimeAt_eq_zero_iff _).mpr hz')
  · exact fun hw' => right_ne_zero_of_mul hxy.ne ((A.normalTimeAt_eq_zero_iff _).mpr hw')

theorem HalfPlaneLine.reflection_perpendicular_image
    (R A : HalfPlaneLine) {v : ℍ} (hv : R.OrthogonalAt A v) :
    R.reflection '' A.carrier = A.carrier := by
  have he (z : ℍ) : R.reflection z ∈ A.carrier ↔ z ∈ A.carrier := by
    rw [← A.normalTimeAt_eq_zero_iff, ← A.normalTimeAt_eq_zero_iff, A.normalTimeAt_reflection,
      A.normalPairing_comm, R.normalPairing_orthogonal _ _ hv, mul_zero, zero_mul, sub_zero]
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact (he _).mpr hz
  · intro z hz
    exact ⟨_, (he _).mpr hz, R.reflection_involutive _⟩

theorem HalfPlaneLine.reflection_frontier_image (R : HalfPlaneLine)
    {U : Set ℍ} (h : R.reflection '' U = U) :
    R.reflection '' frontier U = frontier U := by
  have h₁ := (halfPlaneLineReflectionIsometry R).toHomeomorph.image_frontier U
  change R.reflection '' frontier U = frontier (R.reflection '' U) at h₁
  rwa [h] at h₁

end LowDimensionalTopology.Geometry.Hyperbolic
