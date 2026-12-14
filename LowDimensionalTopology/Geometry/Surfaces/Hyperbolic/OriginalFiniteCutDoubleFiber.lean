/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteCutSingleFiber
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsBoundaryIncidence

/-! Each interior cut point retains two representatives, including self-adjacencies. -/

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

/-- Restricting to a subfamily containing every inhabited fibre loses no points. -/
private theorem card_sigma_reindex {J T : Type*} (F : T → Type*) (g : J → T)
    (hi : Function.Injective g) (hs : ∀ t, F t → t ∈ range g) :
    Nat.card (Σ j, F (g j)) = Nat.card (Σ t, F t) := by
  let f : (Σ j, F (g j)) → Σ t, F t := fun a => ⟨g a.1, a.2⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · rintro ⟨j, a⟩ ⟨k, b⟩ h
    have he : j = k := hi (congrArg Sigma.fst h)
    subst k
    exact congrArg (Sigma.mk j) (eq_of_heq (Sigma.mk.inj h).2)
  · rintro ⟨t, a⟩
    obtain ⟨j, rfl⟩ := hs t a
    exact ⟨⟨j, a⟩, rfl⟩

include D hfin

/-- Every ambient side approaching an interior point comes from an original piece. -/
theorem index_of_approach {x : S} (hx : x ∈ U)
    (P : ↥(geodesicComplementComponents L)) (hp : i x ∈ closure P.val) :
    P ∈ range (D.index hfin) := by
  have ho : IsOpen (i '' (U : Set S)) := D.interior_image.symm ▸ isOpen_interior
  obtain ⟨_, ⟨y, hy, rfl⟩, hyp⟩ := mem_closure_iff.mp hp _ ho ⟨x, hx, rfl⟩
  obtain ⟨z, _, hz⟩ := P.property
  have hm : i y ∈ connectedComponentIn (⋃₀ L)ᶜ z := hz.symm ▸ hyp
  have hn : y ∉ hubbardCurveUnion C := by
    intro hc
    apply (connectedComponentIn_subset _ _ hm : i y ∉ ⋃₀ L)
    rw [D.cut_union]
    exact ⟨y, Or.inl hc, rfl⟩
  obtain ⟨j, hj, _⟩ := D.exists_unique_piece hfin hn
  refine ⟨j, Subtype.ext ?_⟩
  obtain ⟨a, _, ha⟩ := D.openPiece_mem hfin j
  have hjm : i y ∈ D.openPiece j := ⟨y, ⟨hj, hy⟩, rfl⟩
  exact ha.symm.trans ((connectedComponentIn_eq (ha.symm ▸ hjm)).trans
    ((connectedComponentIn_eq hm).symm.trans hz))

/-- The entire fibre of an interior point agrees in cardinality with the ambient
fibre. Sides from different pieces and the two sides of one piece are treated alike. -/
theorem fiber_card_two (B : ∀ j : HubbardPieceIndex C, D.IdentifiedPiece hfin j)
    {x : S} (hx : x ∈ U) (hcut : x ∈ hubbardCurveUnion C) :
    Nat.card (originalFinitePantsFiber (fun j => (B j).B) x) = 2 := by
  let F (P : ↥(geodesicComplementComponents L)) :=
    {a : HubbardCut M P.val (D.seed P) // (D.fullCut P).projection a = i x}
  let e (j : HubbardPieceIndex C) :
      {a : (B j).B.piece.Completed // (B j).B.piece.project a = x} ≃ F (D.index hfin j) :=
    Equiv.subtypeEquiv (B j).e.toEquiv (fun a => by
      change (B j).B.piece.project a = x ↔ (D.cut hfin j).projection ((B j).e a) = i x
      rw [← (B j).project, D.embedding.injective.eq_iff])
  have hsi : Function.Injective (D.index hfin) :=
    fun _ _ h => D.openPiece_injective hfin (congrArg Subtype.val h)
  have hsurj (P : ↥(geodesicComplementComponents L)) (a : F P) : P ∈ range (D.index hfin) := by
    apply D.index_of_approach hfin hx
    rw [← M.geodesicComplementCut_projection_range L D.finite D.disjoint D.geodesic P.val
      P.property (D.seed P) (D.fullCut P)]
    exact ⟨a.val, a.property⟩
  refine (Nat.card_congr (Equiv.sigmaCongrRight e)).trans
    ((card_sigma_reindex F _ hsi hsurj).trans ?_)
  apply geodesicCompletedCutFiber_card_eq_two M L D.seed D.fullCut D.finite D.disjoint D.geodesic
  rw [D.cut_union]
  exact ⟨x, Or.inl hcut, rfl⟩

end OriginalFiniteCutAmbient

end LowDimensionalTopology.Geometry.Surfaces
