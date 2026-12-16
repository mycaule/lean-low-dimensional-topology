/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalInteriorApproach
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteGeodesicComponents

/-! Connected components of an original cut and of its ambient geodesic complement. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

open LowDimensionalTopology.Geometry.Teichmuller

variable {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
  {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  {G : OriginalCompleteGeodesicBoundaryMetric U A} {C : Set (EssentialSimpleCircle S)}
  {R : RiemannSurface Y} {M : HyperbolicSurfaceModel R} {L : Set (Set Y)} {i : C(S, Y)}

namespace OriginalFiniteCutAmbient

variable (D : OriginalFiniteCutAmbient G C M L i) (hfin : C.Finite)

/-- The ambient component belonging to this side of the original surface. -/
def openPiece (_D : OriginalFiniteCutAmbient G C M L i) (j : HubbardPieceIndex C) : Set Y :=
  i '' (j.val ∩ (U : Set S))

include D

theorem dense_interior : Dense (U : Set S) := by
  intro x
  rw [D.embedding.isEmbedding.closure_eq_preimage_closure_image, D.closure_image]
  exact mem_range_self x

omit D in
theorem isOpen_piece (_D : OriginalFiniteCutAmbient G C M L i) (j : HubbardPieceIndex C) : IsOpen j.val := by
  let := G.locallyConnectedSpace
  obtain ⟨x, _, hj⟩ := j.property
  rw [← hj]
  apply IsOpen.connectedComponentIn
  simpa only [sUnion_singleton] using (isClosed_closure (s := hubbardCurveUnion C)).isOpen_compl

theorem openPiece_connected (j : HubbardPieceIndex C) : IsConnected (D.openPiece j) :=
  (G.connected_inter_interior D.dense_interior (D.isOpen_piece j)
    (isConnected_of_mem_geodesicComplementComponents _ j.property)).image i i.continuous.continuousOn

theorem openPiece_open (j : HubbardPieceIndex C) : IsOpen (D.openPiece j) := by
  obtain ⟨V, hV, hpre⟩ := D.embedding.isEmbedding.isInducing.isOpen_iff.mp (D.isOpen_piece j)
  unfold openPiece
  rw [← hpre, inter_comm, image_inter_preimage, D.interior_image]
  exact isOpen_interior.inter hV

theorem openPiece_closure (j : HubbardPieceIndex C) :
    closure (D.openPiece j) = i '' closure j.val := by
  unfold openPiece
  rw [D.embedding.closure_image_eq]
  exact congrArg (Set.image i) (subset_antisymm (closure_mono inter_subset_left)
    (closure_minimal (subset_closure_inter_of_dense_open D.dense_interior (D.isOpen_piece j))
      isClosed_closure))

include hfin

theorem piece_component (j : HubbardPieceIndex C) :
    ∃ x ∈ (hubbardCurveUnion C)ᶜ, connectedComponentIn (hubbardCurveUnion C)ᶜ x = j.val := by
  let := R.t2Space
  let := D.embedding.isEmbedding.t2Space
  have hcl : IsClosed (hubbardCurveUnion C) :=
    (hfin.isCompact_biUnion fun c _ => isCompact_range c.val.continuous).isClosed
  have hj := j.property
  change ∃ x ∈ (⋃₀ ({closure (hubbardCurveUnion C)} : Set (Set S)))ᶜ,
    connectedComponentIn (⋃₀ ({closure (hubbardCurveUnion C)} : Set (Set S)))ᶜ x = j.val at hj
  rwa [sUnion_singleton, hcl.closure_eq] at hj

theorem piece_subset (j : HubbardPieceIndex C) : j.val ⊆ (hubbardCurveUnion C)ᶜ := by
  obtain ⟨x, _, hx⟩ := D.piece_component hfin j
  rw [← hx]
  exact connectedComponentIn_subset _ _

theorem mem_piece_of_closure (j : HubbardPieceIndex C) {x : S}
    (hx : x ∈ closure j.val) (hx' : x ∉ hubbardCurveUnion C) : x ∈ j.val := by
  have hconn : IsPreconnected j.val := (isConnected_of_mem_geodesicComplementComponents _
    j.property).isPreconnected
  have h := hconn.subset_closure (subset_insert x _) (insert_subset hx subset_closure)
  obtain ⟨a, ha, he⟩ := D.piece_component hfin j
  have ha' : a ∈ j.val := he ▸ mem_connectedComponentIn ha
  exact he ▸ h.subset_connectedComponentIn (mem_insert_of_mem x ha')
    (insert_subset hx' (D.piece_subset hfin j)) (mem_insert x _)

theorem openPiece_subset (j : HubbardPieceIndex C) :
    D.openPiece j ⊆ i '' ((U : Set S) \ hubbardCurveUnion C) :=
  image_mono fun _ hx => ⟨hx.2, D.piece_subset hfin j hx.1⟩

theorem openPiece_mem (j : HubbardPieceIndex C) :
    D.openPiece j ∈ geodesicComplementComponents L := by
  have hsub : D.openPiece j ⊆ (⋃₀ L)ᶜ := by
    rintro _ ⟨x, ⟨hx, hu⟩, rfl⟩ hn
    rw [D.cut_union, D.embedding.injective.mem_set_image] at hn
    exact hn.elim (D.piece_subset hfin j hx) (fun h => h hu)
  obtain ⟨y, hy⟩ := (D.openPiece_connected j).nonempty
  refine ⟨y, hsub hy, subset_antisymm ?_
    ((D.openPiece_connected j).isPreconnected.subset_connectedComponentIn hy hsub)⟩
  apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset (D.openPiece_open j)
    ⟨y, mem_connectedComponentIn (hsub hy), hy⟩
  rintro z ⟨hz, hcomp⟩
  rw [D.openPiece_closure] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  have hn : i x ∉ ⋃₀ L := connectedComponentIn_subset _ _ hcomp
  rw [D.cut_union, D.embedding.injective.mem_set_image] at hn
  exact ⟨x, ⟨D.mem_piece_of_closure hfin j hx (fun h => hn (Or.inl h)),
    Classical.byContradiction fun h => hn (Or.inr h)⟩, rfl⟩

theorem openPiece_injective : Function.Injective D.openPiece := by
  intro j k hjk
  obtain ⟨_, ⟨x, ⟨hx, _⟩, rfl⟩, hxk⟩ : (D.openPiece j ∩ D.openPiece k).Nonempty := by
    rw [hjk, inter_self]
    exact (D.openPiece_connected k).nonempty
  obtain ⟨z, ⟨hz, _⟩, hzx⟩ := hxk
  have hx' : x ∈ k.val := D.embedding.injective hzx ▸ hz
  obtain ⟨a, _, ha⟩ := D.piece_component hfin j
  obtain ⟨b, _, hb⟩ := D.piece_component hfin k
  apply Subtype.ext
  rw [← ha, ← hb]
  exact (connectedComponentIn_eq (ha.symm ▸ hx)).trans
    (connectedComponentIn_eq (hb.symm ▸ hx')).symm

theorem finite_pieces : (hubbardPieces C).Finite := by
  have hL := finite_geodesicComplementComponents L D.finite D.disjoint D.geodesic
  let := hL.to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_injective
    (fun j => (⟨D.openPiece j, D.openPiece_mem hfin j⟩ : geodesicComplementComponents L))
    (fun _ _ h => D.openPiece_injective hfin (congrArg Subtype.val h)))

end OriginalFiniteCutAmbient

end LowDimensionalTopology.Geometry.Surfaces
