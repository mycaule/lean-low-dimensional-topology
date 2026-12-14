/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalShortestSeamMirrorSides
public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.CommonOrthogonals

/-! Global shortestness among every original rectifiable competitor gives
true native endpoint minimality and actual orthogonality to complete lifted
cuff axes. The input remains the given original curve and continuous lift;
no canonical segment or endpoint-germ certificate is supplied. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- Global minimality among the actual original rectifiable competitors
bounds the native distance of every lift by every legal native chord. -/
theorem shortest_original_seam_native_dist_le
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (C A B : Set X) (S : Set ℍ)
    (hpre : M.halfPlaneCover ⁻¹' closure C = S) (hS : HConvex S)
    (p : RiemannSurfaceRectifiableCurvePiece R)
    (hmin : ∀ q : RiemannSurfaceRectifiableCurvePiece R,
      range q.curve ⊆ closure C → q.curve 0 ∈ A → q.curve 1 ∈ B →
        M.rectifiableCurveLength p ≤ M.rectifiableCurveLength q)
    (f : C(I, ℍ)) (hf : ∀ t : I, M.halfPlaneCover (f t) = p.curve t)
    (u v : ℍ) (hu : u ∈ S) (hv : v ∈ S)
    (huA : M.halfPlaneCover u ∈ A) (hvB : M.halfPlaneCover v ∈ B) :
    dist (f 0) (f 1) ≤ dist u v := by
  obtain ⟨q, hq0, hq1, hqC, hqLen⟩ := M.exists_rectifiable_join_in_convex_lift S hS u v hu hv
  have hqClosed : range q.curve ⊆ closure C := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := hqC hx
    change w ∈ M.halfPlaneCover ⁻¹' closure C
    rw [hpre]
    exact hw
  have hcomp := hmin q hqClosed (hq0.symm ▸ huA) (hq1.symm ▸ hvB)
  rw [hqLen] at hcomp
  have hbound := M.dist_le_rectifiable_length_of_continuous_lift p f hf
  have hreal := ENNReal.toReal_mono (by simp) (hbound.trans hcomp)
  simpa only [ENNReal.toReal_ofReal dist_nonneg] using hreal

/-- The actual endpoints of a globally shortest original seam are the
perpendicular feet on their actual complete lifted cuff axes. The geometric
orthogonality is produced by endpoint variation over all legal original
competitors, without a preferred lifted segment or regular-germ input. -/
theorem shortest_original_seam_lift_common_perpendicular
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (C A B : Set X) (S : Set ℍ)
    (hpre : M.halfPlaneCover ⁻¹' closure C = S) (hS : HConvex S)
    (p : RiemannSurfaceRectifiableCurvePiece R)
    (hmin : ∀ q : RiemannSurfaceRectifiableCurvePiece R,
      range q.curve ⊆ closure C → q.curve 0 ∈ A → q.curve 1 ∈ B →
        M.rectifiableCurveLength p ≤ M.rectifiableCurveLength q)
    (f : C(I, ℍ)) (hf : ∀ t : I, M.halfPlaneCover (f t) = p.curve t)
    (L K : HalfPlaneLine) (hL : L.carrier ⊆ S) (hK : K.carrier ⊆ S)
    (hLA : M.halfPlaneCover '' L.carrier ⊆ A) (hKB : M.halfPlaneCover '' K.carrier ⊆ B)
    (h0 : f 0 ∈ L.carrier) (h1 : f 1 ∈ K.carrier) (hne : f 0 ≠ f 1) :
    ∃ N : HalfPlaneLine, L.OrthogonalAt N (f 0) ∧ K.OrthogonalAt N (f 1) := by
  have hnearL : L.pointDist (f 1) = dist (f 1) (f 0) := by
    apply le_antisymm (Metric.infDist_le_dist_of_mem h0)
    apply (Metric.le_infDist ⟨f 0, h0⟩).mpr
    intro u hu
    have hd := shortest_original_seam_native_dist_le M C A B S hpre hS p hmin f hf
      u (f 1) (hL hu) (hK h1) (hLA (mem_image_of_mem M.halfPlaneCover hu))
      (hKB (mem_image_of_mem M.halfPlaneCover h1))
    simpa only [dist_comm] using hd
  have hnearK : K.pointDist (f 0) = dist (f 0) (f 1) := by
    apply le_antisymm (Metric.infDist_le_dist_of_mem h1)
    apply (Metric.le_infDist ⟨f 1, h1⟩).mpr
    intro v hv
    exact shortest_original_seam_native_dist_le M C A B S hpre hS p hmin f hf
      (f 0) v (hL h0) (hK hv) (hLA (mem_image_of_mem M.halfPlaneCover h0))
      (hKB (mem_image_of_mem M.halfPlaneCover hv))
  obtain ⟨N, h0N, h1N⟩ := exists_halfPlaneLine_through (f 0) (f 1) hne
  exact ⟨N, L.orthogonalAt_of_nearest N h0 h0N h1N hne.symm hnearL,
    K.orthogonalAt_of_nearest N h1 h1N h0N hne hnearK⟩

end LowDimensionalTopology.Geometry.Surfaces
