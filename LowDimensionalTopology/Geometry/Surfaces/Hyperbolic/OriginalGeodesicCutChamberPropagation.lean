/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutChamberCover
public import Mathlib.Topology.Connected.TotallyDisconnected

/-! Agreement on intersecting actual closed lifted chambers propagates
to every chamber of the original whole half-plane cut. No deck orbit,
chosen pants lift, graph-connectivity or local-finiteness certificate is
assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- An arbitrary value assigned to every actual native chamber is the
same on all chambers if it agrees whenever their actual closures meet.
All covering, local finiteness and global connectedness are supplied by
the unchanged original half-plane cut geometry. -/
theorem HyperbolicSurfaceModel.nativeGeodesicCutChambers_const_of_closure_intersection
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (L : Set (Set X)) (hL : L.Finite)
    (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    {α : Type*} (value : nativeGeodesicCutChamber M L → α)
    (hadj : ∀ C D : nativeGeodesicCutChamber M L,
      (closure C.val ∩ closure D.val).Nonempty → value C = value D)
    (C D : nativeGeodesicCutChamber M L) : value C = value D := by
  classical
  let : TopologicalSpace α := ⊥
  let : DiscreteTopology α := ⟨rfl⟩
  have hcover := M.nativeGeodesicCutChamberClosures_cover L hL hdis hgeo
  have hex (u : ℍ) : ∃ A : nativeGeodesicCutChamber M L, u ∈ closure A.val := by
    apply mem_iUnion.mp
    rw [hcover]
    exact mem_univ u
  choose chamber hchamber using hex
  let f : ℍ → α := fun u => value (chamber u)
  have hvalue (A : nativeGeodesicCutChamber M L) (u : ℍ) (hu : u ∈ closure A.val) :
      f u = value A := hadj (chamber u) A ⟨u, hchamber u, hu⟩
  have hcontinuous : Continuous f :=
    (M.nativeGeodesicCutChamberClosures_locallyFinite L hL hdis hgeo).continuous hcover
      (fun _ => isClosed_closure)
      (fun A => continuousOn_const.congr (fun u hu => hvalue A u hu))
  obtain ⟨u, hu, huC⟩ := C.property
  obtain ⟨v, hv, hvD⟩ := D.property
  have hucl : u ∈ closure C.val := subset_closure (huC ▸ mem_connectedComponentIn hu)
  have hvcl : v ∈ closure D.val := subset_closure (hvD ▸ mem_connectedComponentIn hv)
  exact (hvalue C u hucl).symm.trans
    ((hcontinuous.isConst_of_preconnectedSpace u v).trans (hvalue D v hvcl))

end LowDimensionalTopology.Geometry.Surfaces
