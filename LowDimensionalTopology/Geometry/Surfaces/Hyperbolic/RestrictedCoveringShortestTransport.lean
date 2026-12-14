/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.RestrictedCoveringIsometryRectifiableTransport

/-! Shortestness against all original rectifiable competitors is transported
through a homeomorphism of the actual subsets and restricted covering
isometry squares in both directions. No ambient surface map is used. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces.HyperbolicSurfaceModel
open Hyperbolic

/-- An actual homeomorphism of subsets, with genuine native covering
isometries over those subsets, retains a shortest curve and its whole BV
length. Every target competitor is pulled back through the actual inverse. -/
theorem exists_shortest_rectifiable_image_of_restricted_covering_isometries
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S)
    {A : Set X} {B : Set Y} (E : A ≃ₜ B)
    (f g : ℍ → ℍ) (hf : Isometry f) (hg : Isometry g)
    (hforward : ∀ u (hu : M.halfPlaneCover u ∈ A),
      N.halfPlaneCover (f u) = (E ⟨M.halfPlaneCover u, hu⟩).val)
    (hback : ∀ v (hv : N.halfPlaneCover v ∈ B),
      M.halfPlaneCover (g v) = (E.symm ⟨N.halfPlaneCover v, hv⟩).val)
    (A₀ A₁ : Set X) (q : RiemannSurfaceRectifiableCurvePiece R) (hqA : range q.curve ⊆ A)
    (hmin : ∀ p : RiemannSurfaceRectifiableCurvePiece R,
      range p.curve ⊆ A → p.curve 0 ∈ A₀ → p.curve 1 ∈ A₁ →
        M.rectifiableCurveLength q ≤ M.rectifiableCurveLength p) :
    ∃ r : RiemannSurfaceRectifiableCurvePiece S,
      (∀ t : I, r.curve t = (E ⟨q.curve t, hqA (mem_range_self t)⟩).val) ∧
      N.rectifiableCurveLength r = M.rectifiableCurveLength q ∧
      ∀ p : RiemannSurfaceRectifiableCurvePiece S,
        range p.curve ⊆ B →
        p.curve 0 ∈ (fun x : A => (E x).val) '' {x : A | x.val ∈ A₀} →
        p.curve 1 ∈ (fun x : A => (E x).val) '' {x : A | x.val ∈ A₁} →
          N.rectifiableCurveLength r ≤ N.rectifiableCurveLength p := by
  let e : C(A, Y) := ⟨fun x => (E x).val, continuous_subtype_val.comp E.continuous⟩
  let ei : C(B, X) := ⟨fun y => (E.symm y).val, continuous_subtype_val.comp E.symm.continuous⟩
  obtain ⟨r, hr, hlen⟩ := M.exists_rectifiable_image_of_restricted_covering_isometry N
    e f hf hforward q hqA
  refine ⟨r, hr, hlen, ?_⟩
  intro p hpB hp₀ hp₁
  obtain ⟨p', hp, hplen⟩ := N.exists_rectifiable_image_of_restricted_covering_isometry M
    ei g hg hback p hpB
  have hpA : range p'.curve ⊆ A := by
    rintro _ ⟨t, rfl⟩
    rw [hp]
    exact (E.symm ⟨p.curve t, hpB (mem_range_self t)⟩).property
  have hp₀A : p'.curve 0 ∈ A₀ := by
    obtain ⟨a, ha, he⟩ := hp₀
    rw [hp]
    have hh : (⟨p.curve 0, hpB (mem_range_self 0)⟩ : B) = E a := Subtype.ext he.symm
    change (E.symm ⟨p.curve 0, hpB (mem_range_self 0)⟩).val ∈ A₀
    rw [hh, E.symm_apply_apply]
    exact ha
  have hp₁A : p'.curve 1 ∈ A₁ := by
    obtain ⟨a, ha, he⟩ := hp₁
    rw [hp]
    have hh : (⟨p.curve 1, hpB (mem_range_self 1)⟩ : B) = E a := Subtype.ext he.symm
    change (E.symm ⟨p.curve 1, hpB (mem_range_self 1)⟩).val ∈ A₁
    rw [hh, E.symm_apply_apply]
    exact ha
  rw [hlen, ← hplen]
  exact hmin p' hpA hp₀A hp₁A

end LowDimensionalTopology.Geometry.Surfaces.HyperbolicSurfaceModel
