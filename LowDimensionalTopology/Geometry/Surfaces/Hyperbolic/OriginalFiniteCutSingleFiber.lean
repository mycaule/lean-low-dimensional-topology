/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteCutLift

/-! Points of the original surface away from the cut have a single completed representative. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

open LowDimensionalTopology.Unproved.Teichmuller

variable {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
  {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  {G : OriginalCompleteGeodesicBoundaryMetric U A} {C : Set (EssentialSimpleCircle S)}
  {R : RiemannSurface Y} {M : HyperbolicSurfaceModel R} {L : Set (Set Y)} {i : C(S, Y)}

namespace OriginalFiniteCutAmbient

variable (D : OriginalFiniteCutAmbient G C M L i) (hfin : C.Finite)

/-- An actual completion can only acquire new points over the frontier. -/
theorem inclusion_of_project_mem {P : Set S} (V : OriginalIntrinsicCutCompletion G P)
    (a : V.Completed) (ha : V.project a ∈ P) :
    V.inclusion ⟨V.project a, ha⟩ = a := by
  let := V.metric.replaceTopology V.topology_eq
  let := V.completedMetric
  have hd : DenseRange V.inclusion := UniformSpace.Completion.denseRange_coe
  have hc : Continuous V.inclusion := UniformSpace.Completion.continuous_coe _
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (hd a)
  choose p hp using hu
  have ht : Tendsto p atTop (𝓝 (⟨V.project a, ha⟩ : P)) := by
    rw [tendsto_subtype_rng]
    convert (V.project.continuous.tendsto a).comp hlim using 1
    ext n
    exact (V.projection_inclusion (p n)).symm.trans (congrArg V.project (hp n))
  have he : V.inclusion ∘ p = u := funext hp
  exact tendsto_nhds_unique ((hc.tendsto _).comp ht) (he.symm ▸ hlim)

include D hfin

/-- The unique original cut component through a point away from the cut. -/
theorem exists_unique_piece {x : S} (hx : x ∉ hubbardCurveUnion C) :
    ∃! j : HubbardPieceIndex C, x ∈ j.val := by
  let := R.t2Space
  let := D.embedding.isEmbedding.t2Space
  have hcl : IsClosed (hubbardCurveUnion C) :=
    (hfin.isCompact_biUnion fun c _ => isCompact_range c.val.continuous).isClosed
  let j : HubbardPieceIndex C :=
    ⟨connectedComponentIn (hubbardCurveUnion C)ᶜ x, by
      unfold hubbardPieces geodesicComplementComponents
      rw [sUnion_singleton, hcl.closure_eq]
      exact ⟨x, hx, rfl⟩⟩
  refine ⟨j, mem_connectedComponentIn hx, ?_⟩
  intro k hk
  obtain ⟨y, _, hy⟩ := D.piece_component hfin k
  exact Subtype.ext (hy.symm.trans (connectedComponentIn_eq (hy.symm ▸ hk)))

/-- On any uncut point the preimage has one element, even at the original boundary. -/
theorem fiber_card_one (B : ∀ j : HubbardPieceIndex C, OriginalFinitePantsPiece G L i j)
    {x : S} (hx : x ∉ hubbardCurveUnion C) :
    Nat.card (originalFinitePantsFiber B x) = 1 := by
  obtain ⟨j, hj, hu⟩ := D.exists_unique_piece hfin hx
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨j, (B j).piece.inclusion ⟨x, hj⟩, (B j).piece.projection_inclusion _⟩, ?_⟩
  rintro ⟨k, a, ha⟩
  have hxcl : x ∈ closure k.val := (B k).piece.projection_range ▸ ⟨a, ha⟩
  have he := hu k (D.mem_piece_of_closure hfin k hxcl hx)
  subst k
  exact congrArg (Sigma.mk j) (Subtype.ext ((inclusion_of_project_mem (B j).piece a
    (ha.symm ▸ hj)).symm.trans (congrArg (B j).piece.inclusion (Subtype.ext ha))))

end OriginalFiniteCutAmbient

end LowDimensionalTopology.Geometry.Surfaces
