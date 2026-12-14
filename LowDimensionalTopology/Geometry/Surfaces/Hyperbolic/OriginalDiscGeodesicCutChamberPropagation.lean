/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutChamberPropagation
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSLCoordinateModel

/-! Agreement on intersecting closed chambers of the unchanged original
whole-disc cut propagates to all of its actual chambers. The genuine Cayley
homeomorphism transports the already proved half-plane geometry. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

private def componentChamberEquiv
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (S : Set A) (T : Set B) (hST : e '' S = T) :
    {C : Set A // ∃ u ∈ S, connectedComponentIn S u = C} ≃
      {D : Set B // ∃ v ∈ T, connectedComponentIn T v = D} := by
  have hTS : e.symm '' T = S := by
    rw [← hST, image_image]
    simpa only [Function.comp_def, e.symm_apply_apply] using image_id' S
  refine
    { toFun := fun C => ⟨e '' C.val, ?_⟩
      invFun := fun D => ⟨e.symm '' D.val, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · obtain ⟨u, hu, hC⟩ := C.property
    refine ⟨e u, hST ▸ mem_image_of_mem e hu, ?_⟩
    rw [← hST]
    exact (e.image_connectedComponentIn hu).symm.trans (congrArg (fun U => e '' U) hC)
  · obtain ⟨v, hv, hD⟩ := D.property
    refine ⟨e.symm v, hTS ▸ mem_image_of_mem e.symm hv, ?_⟩
    rw [← hTS]
    exact (e.symm.image_connectedComponentIn hv).symm.trans
      (congrArg (fun U => e.symm '' U) hD)
  · intro C
    apply Subtype.ext
    change e.symm '' (e '' C.val) = C.val
    rw [image_image]
    simpa only [Function.comp_def, e.symm_apply_apply] using image_id' C.val
  · intro D
    apply Subtype.ext
    change e '' (e.symm '' D.val) = D.val
    rw [image_image]
    simpa only [Function.comp_def, e.apply_symm_apply] using image_id' D.val

/-- ALL connected components of the actual original whole-disc complement. -/
abbrev discGeodesicCutChamber
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (L : Set (Set X)) : Type :=
  {C : Set extendedUnitDisc // ∃ u ∈ (M.discCover ⁻¹' ⋃₀ L)ᶜ,
    connectedComponentIn (M.discCover ⁻¹' ⋃₀ L)ᶜ u = C}

/-- The disc statement retains every actual chamber and the same original
cut. Local finiteness, closed-chamber coverage and connectedness are all
supplied by the existing native half-plane theorem. -/
theorem HyperbolicSurfaceModel.discGeodesicCutChambers_const_of_closure_intersection
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (L : Set (Set X)) (hL : L.Finite)
    (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    {α : Type*} (value : discGeodesicCutChamber M L → α)
    (hadj : ∀ C D : discGeodesicCutChamber M L,
      (closure C.val ∩ closure D.val).Nonempty → value C = value D)
    (C D : discGeodesicCutChamber M L) : value C = value D := by
  let e := originalSLDiscCoordinate
  have hST : e '' (M.halfPlaneCover ⁻¹' ⋃₀ L)ᶜ = (M.discCover ⁻¹' ⋃₀ L)ᶜ := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hu
      refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
      change M.discCover (e (e.symm u)) ∉ ⋃₀ L
      rwa [e.apply_symm_apply]
  let E : nativeGeodesicCutChamber M L ≃ discGeodesicCutChamber M L :=
    componentChamberEquiv e _ _ hST
  have hvalue : value (E (E.symm C)) = value (E (E.symm D)) := by
    apply M.nativeGeodesicCutChambers_const_of_closure_intersection L hL hdis hgeo
      (fun A => value (E A))
    intro A B hAB
    apply hadj
    obtain ⟨u, huA, huB⟩ := hAB
    refine ⟨e u, ?_, ?_⟩
    · change e u ∈ closure (e '' A.val)
      rw [← e.image_closure]
      exact mem_image_of_mem e huA
    · change e u ∈ closure (e '' B.val)
      rw [← e.image_closure]
      exact mem_image_of_mem e huB
  simpa only [E.apply_symm_apply] using hvalue

end LowDimensionalTopology.Geometry.Surfaces
