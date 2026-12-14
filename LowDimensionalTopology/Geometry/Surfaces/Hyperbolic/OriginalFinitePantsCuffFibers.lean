/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFinitePantsPiece

/-! Actual point fibres of the completed pieces are precisely the cuff
labels passing through an original cut or retained boundary point. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
namespace LowDimensionalTopology.Geometry.Surfaces
open LowDimensionalTopology.Unproved.Teichmuller
variable {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
  {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  {G : OriginalCompleteGeodesicBoundaryMetric U A} {C : Set (EssentialSimpleCircle S)}
  {R : RiemannSurface Y} {M : HyperbolicSurfaceModel R} {L : Set (Set Y)} {i : C(S, Y)}

/-- The literal projected circle for one actual completed-piece cuff. -/
def originalFinitePantsCuffCircle
    (B : ∀ j : HubbardPieceIndex C, OriginalFinitePantsPiece G L i j)
    (b : OriginalPantsCuffIndex (fun j => (B j).model)) : C(Circle, S) :=
  (B b.1).piece.project.comp ((B b.1).cuffs b.2)

/-- Cuff labels passing through the specified original point. -/
abbrev originalFinitePantsCuffsAt
    (B : ∀ j : HubbardPieceIndex C, OriginalFinitePantsPiece G L i j) (x : S) :=
  {b : OriginalPantsCuffIndex (fun j => (B j).model) // x ∈ range (originalFinitePantsCuffCircle B b)}

/-- The unique point over x on a specified cuff; uniqueness uses its actual
projected-circle injectivity, with no parametrization changes. -/
def originalFinitePantsCuffPoint
    (B : ∀ j : HubbardPieceIndex C, OriginalFinitePantsPiece G L i j) (x : S)
    (b : originalFinitePantsCuffsAt B x) : originalFinitePantsFiber B x :=
  ⟨b.val.1, ⟨(B b.val.1).cuffs b.val.2 (Classical.choose b.property), Classical.choose_spec b.property⟩⟩

theorem originalFinitePantsCuffPoint_injective
    (B : ∀ j : HubbardPieceIndex C, OriginalFinitePantsPiece G L i j) (x : S) :
    Function.Injective (originalFinitePantsCuffPoint B x) := by
  rintro ⟨⟨j, k⟩, hb⟩ ⟨⟨l, m⟩, hc⟩ he
  have hj : j = l := congrArg Sigma.fst he
  subst l
  have ha : (B j).cuffs k (Classical.choose hb) = (B j).cuffs m (Classical.choose hc) := by
    exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
  have hkm : k = m := by
    by_contra hn
    exact disjoint_left.mp ((B j).cuffs_disjoint hn) (mem_range_self _)
      ⟨_, ha.symm⟩
  subst m
  rfl

namespace OriginalFiniteCutAmbient
variable (D : OriginalFiniteCutAmbient G C M L i) (hfin : C.Finite)
  (B : ∀ j : HubbardPieceIndex C, OriginalFinitePantsPiece G L i j)

include D hfin

theorem originalFinitePantsCuffIndex_finite :
    Finite (OriginalPantsCuffIndex (fun j => (B j).model)) := by
  let : Finite (HubbardPieceIndex C) := (D.finite_pieces hfin).to_subtype
  infer_instance

theorem fiber_point_mem_cuff {x : S}
    (hx : x ∈ hubbardCurveUnion C ∨ x ∈ (U : Set S)ᶜ) (a : originalFinitePantsFiber B x) :
    ∃ k, a.2.val ∈ range ((B a.1).cuffs k) := by
  have hnot : a.2.val ∉ (B a.1).piece.inclusion '' {z : a.1.val | z.val ∈ U} := by
    rintro ⟨z, hzU, hza⟩
    have hp : (B a.1).piece.project ((B a.1).piece.inclusion z) = z.val :=
      (B a.1).piece.projection_inclusion z
    have he : z.val = x := hp.symm.trans ((congrArg (B a.1).piece.project hza).trans a.2.property)
    rcases hx with hx | hx
    · exact D.piece_subset hfin a.1 z.property (he.symm ▸ hx)
    · exact hx (he ▸ hzU)
  have hmem : a.2.val ∈ ⋃ k, range ((B a.1).cuffs k) :=
    (B a.1).cuffs_cover.symm.subset hnot
  exact mem_iUnion.mp hmem

theorem originalFinitePantsCuffPoint_surjective {x : S}
    (hx : x ∈ hubbardCurveUnion C ∨ x ∈ (U : Set S)ᶜ) :
    Function.Surjective (originalFinitePantsCuffPoint B x) := by
  rintro ⟨j, a, ha⟩
  obtain ⟨k, z, hz⟩ := D.fiber_point_mem_cuff hfin B hx ⟨j, a, ha⟩
  let b : originalFinitePantsCuffsAt B x := ⟨⟨j, k⟩, z, (congrArg (B j).piece.project hz).trans ha⟩
  refine ⟨b, ?_⟩
  change (⟨j, ⟨(B j).cuffs k (Classical.choose b.property), _⟩⟩ : originalFinitePantsFiber B x) = ⟨j, ⟨a, ha⟩⟩
  apply congrArg (fun p : {a : (B j).piece.Completed // (B j).piece.project a = x} =>
    (⟨j, p⟩ : originalFinitePantsFiber B x))
  apply Subtype.ext
  have hh : Classical.choose b.property = z :=
    ((B j).projection_geodesic k).1 ((Classical.choose_spec b.property).trans
      ((congrArg (B j).piece.project hz).trans ha).symm)
  change (B j).cuffs k (Classical.choose b.property) = a
  rw [hh]
  exact hz

/-- True point fibres and true cuff labels are in bijection on the cut locus. -/
def cuffFiberEquiv {x : S}
    (hx : x ∈ hubbardCurveUnion C ∨ x ∈ (U : Set S)ᶜ) :
    originalFinitePantsCuffsAt B x ≃ originalFinitePantsFiber B x :=
  Equiv.ofBijective (originalFinitePantsCuffPoint B x)
    ⟨originalFinitePantsCuffPoint_injective B x,
      D.originalFinitePantsCuffPoint_surjective hfin B hx⟩

theorem card_cuffsAt_eq_fiber {x : S}
    (hx : x ∈ hubbardCurveUnion C ∨ x ∈ (U : Set S)ᶜ) :
    Nat.card (originalFinitePantsCuffsAt B x) = Nat.card (originalFinitePantsFiber B x) :=
  Nat.card_congr (D.cuffFiberEquiv hfin B hx)

omit hfin in
/-- On a given cut circle, any cuff meeting a point has that entire same trace. -/
theorem cuff_trace_eq_of_meets_cut
    (c : C) (b : OriginalPantsCuffIndex (fun j => (B j).model)) {x : S}
    (hxc : x ∈ range c.val.val) (hxb : x ∈ range (originalFinitePantsCuffCircle B b)) :
    range (originalFinitePantsCuffCircle B b) = range c.val.val := by
  have hcL := D.cuts c.val c.property
  have hbL := (B b.1).label b.2
  have he : i '' range (originalFinitePantsCuffCircle B b) = i '' range c.val.val := by
    by_contra hn
    exact disjoint_left.mp (D.disjoint hbL hcL hn) (mem_image_of_mem i hxb) (mem_image_of_mem i hxc)
  exact D.embedding.injective.image_injective he

end OriginalFiniteCutAmbient
end LowDimensionalTopology.Geometry.Surfaces
