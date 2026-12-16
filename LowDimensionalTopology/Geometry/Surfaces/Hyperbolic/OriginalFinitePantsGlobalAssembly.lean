/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFinitePantsBoundaryPairing

/-! Assemble the actual completed pieces, both original cut sides and every
retained original boundary into the exact finite completed-pants structure. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
namespace LowDimensionalTopology.Geometry.Surfaces
open LowDimensionalTopology.Geometry.Teichmuller
variable {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
  {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  {G : OriginalCompleteGeodesicBoundaryMetric U A} {C : Set (EssentialSimpleCircle S)}
  {R : RiemannSurface Y} {M : HyperbolicSurfaceModel R} {L : Set (Set Y)} {i : C(S, Y)}
namespace OriginalFiniteCutAmbient
variable (D : OriginalFiniteCutAmbient G C M L i) (hfin : C.Finite)
  (B : ∀ j : HubbardPieceIndex C, OriginalFinitePantsPiece G L i j)

include D hfin in
theorem completed_pieces_projection_cover
    (hcut : ∀ x ∈ hubbardCurveUnion C, Nat.card (originalFinitePantsFiber B x) = 2) :
    (⋃ j : HubbardPieceIndex C, range (B j).piece.project) = univ := by
  ext x
  constructor
  · exact fun _ => mem_univ _
  · intro _
    by_cases hx : x ∈ hubbardCurveUnion C
    · have hne : Nonempty (originalFinitePantsFiber B x) :=
        (Nat.card_ne_zero.mp (show Nat.card (originalFinitePantsFiber B x) ≠ 0 by
          rw [hcut x hx]; decide)).1
      obtain ⟨⟨j, a, ha⟩⟩ := hne
      exact mem_iUnion.mpr ⟨j, a, ha⟩
    · let := R.t2Space
      let := D.embedding.isEmbedding.t2Space
      have hcl : IsClosed (hubbardCurveUnion C) :=
        (hfin.isCompact_biUnion fun c _ => isCompact_range c.val.continuous).isClosed
      let P := connectedComponentIn (hubbardCurveUnion C)ᶜ x
      have hP : P ∈ hubbardPieces C := by
        refine ⟨x, ?_, ?_⟩
        · simpa only [sUnion_singleton, hcl.closure_eq, Set.mem_compl_iff] using hx
        · simp only [sUnion_singleton, hcl.closure_eq]
          rfl
      let j : HubbardPieceIndex C := ⟨P, hP⟩
      have hxj : x ∈ j.val := mem_connectedComponentIn hx
      refine mem_iUnion.mpr ⟨j, (B j).piece.inclusion ⟨x, hxj⟩, ?_⟩
      exact (B j).piece.projection_inclusion ⟨x, hxj⟩

/-- Per-piece metric, model and cuff data, with actual point multiplicities,
produce the complete global structure while retaining the exact original C. -/
theorem exists_completed_of_pieces
    (D : OriginalFiniteCutAmbient G C M L i) (hfin : C.Finite)
    (hc : IsOriginalInteriorGeodesicMulticurve G C)
    (B : ∀ j : HubbardPieceIndex C, OriginalFinitePantsPiece G L i j)
    (hcut : ∀ x ∈ hubbardCurveUnion C, Nat.card (originalFinitePantsFiber B x) = 2)
    (hbd : ∀ x ∈ (U : Set S)ᶜ, Nat.card (originalFinitePantsFiber B x) = 1) :
    ∃ V : OriginalFiniteCompletedPants G, V.curves = C := by
  refine ⟨{
    curves := C
    finite_curves := hfin
    multicurve := hc.1
    curves_interior := hc.2.1
    curves_geodesic := hc.2.2
    finite_pieces := D.finite_pieces hfin
    pieces := fun j => (B j).piece
    models := fun j => (B j).model
    equivalence := fun j => (B j).equivalence
    distance_eq := fun j => (B j).distance_eq
    interior_eq := fun j => (B j).interior_eq
    cuffs := fun j => (B j).cuffs
    cuffs_injective := fun j => (B j).cuffs_injective
    cuffs_disjoint := fun j => (B j).cuffs_disjoint
    cuffs_cover := fun j => (B j).cuffs_cover
    projection_geodesic := fun j => (B j).projection_geodesic
    sides := D.cutSides hfin hc B hcut
    sides_eq := fun c e => D.cutSides_eq hfin hc B hcut c e
    original_boundary_disjoint := D.remaining_cuffs_disjoint hfin hc B hcut hbd
    original_boundary_cover := D.remaining_cuffs_cover hfin hc B hcut hbd
    projection_cover := D.completed_pieces_projection_cover hfin B hcut }, rfl⟩

end OriginalFiniteCutAmbient
end LowDimensionalTopology.Geometry.Surfaces
