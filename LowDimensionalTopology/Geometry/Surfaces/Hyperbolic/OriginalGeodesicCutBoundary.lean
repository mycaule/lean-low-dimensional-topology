/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutProjection

/-! The entire frontier of the original component is the actual projected
chosen-lift frontier. The literal completed cut retains all those boundary
points, including distinct cut sides with the same ambient projection. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius
open LowDimensionalTopology.Geometry.Teichmuller
variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X))

/-- The frontier of the same chosen lift projects onto the entire original
component frontier, including both cut sides when they project to one cuff. -/
theorem HyperbolicSurfaceModel.geodesicComplement_lift_frontier_image
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P) :
    M.discCover '' frontier (connectedComponentIn (M.discCover ⁻¹' P) s.val) = frontier P := by
  let := discRiemannSurface.toRiemannAtlas.locallyPathConnectedSpace
  have hgeo' : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, htrace⟩ := hgeo C hC
    exact ⟨q, htrace⟩
  have hopen := (M.geodesicComplement_open_pathConnected L hL hgeo' P hP).1
  let C := connectedComponentIn (M.discCover ⁻¹' P) s.val
  have hV : IsOpen (M.discCover ⁻¹' P) := hopen.preimage M.discCover_covering.continuous
  have hC : IsOpen C := hV.connectedComponentIn
  have himage : M.discCover '' closure C = closure P :=
    M.geodesicComplement_closedLift_image L hL hdis hgeo P hP s
  rw [show frontier (connectedComponentIn (M.discCover ⁻¹' P) s.val) = closure C \ C from hC.frontier_eq,
    hopen.frontier_eq]
  apply subset_antisymm
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨himage ▸ ⟨u, hu.1, rfl⟩, ?_⟩
    intro hp
    obtain ⟨w, hwu, hwC⟩ := mem_closure_iff.mp hu.1
      (connectedComponentIn (M.discCover ⁻¹' P) u) hV.connectedComponentIn
      (mem_connectedComponentIn hp)
    have hcomp : C = connectedComponentIn (M.discCover ⁻¹' P) u :=
      (connectedComponentIn_eq hwC).trans (connectedComponentIn_eq hwu).symm
    exact hu.2 (hcomp.symm ▸ mem_connectedComponentIn hp)
  · rintro x ⟨hx, hn⟩
    obtain ⟨u, hu, hpx⟩ := himage.symm ▸ hx
    refine ⟨u, ⟨hu, ?_⟩, hpx⟩
    intro huC
    exact hn (hpx ▸ connectedComponentIn_subset (M.discCover ⁻¹' P) s.val huC)

/-- The whole retained boundary of the literal completed cut projects onto
exactly the original component frontier, without projection injectivity. -/
theorem HyperbolicSurfaceModel.geodesicComplementCut_boundary_projection
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)
    (W : HubbardCutCompletion M P s) :
    W.projection '' (range W.inclusion)ᶜ = frontier P := by
  have hgeo' : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, htrace⟩ := hgeo C hC
    exact ⟨q, htrace⟩
  rw [LowDimensionalTopology.Geometry.Surfaces.HubbardCutCompletion.boundary_projection M P s
    (M.geodesicComplement_open_pathConnected L hL hgeo' P hP).1 W]
  exact M.geodesicComplement_lift_frontier_image L hL hdis hgeo P hP s

end LowDimensionalTopology.Geometry.Surfaces
