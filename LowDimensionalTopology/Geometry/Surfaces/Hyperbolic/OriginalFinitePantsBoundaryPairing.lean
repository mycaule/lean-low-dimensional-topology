/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFinitePantsCuffFibers

/-! Point multiplicities give both genuine cut sides and exactly the unpaired
original retained boundary circles. -/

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

/-- All actual cuffs projecting to this entire given original circle. -/
abbrev originalFinitePantsCutCopies
    (B : ∀ j : HubbardPieceIndex C, OriginalFinitePantsPiece G L i j) (c : C) :=
  {b : OriginalPantsCuffIndex (fun j => (B j).model) //
    range (originalFinitePantsCuffCircle B b) = range c.val.val}

namespace OriginalFiniteCutAmbient
variable (D : OriginalFiniteCutAmbient G C M L i) (hfin : C.Finite)
  (hc : IsOriginalInteriorGeodesicMulticurve G C)
  (B : ∀ j : HubbardPieceIndex C, OriginalFinitePantsPiece G L i j)
  (hcut : ∀ x ∈ hubbardCurveUnion C, Nat.card (originalFinitePantsFiber B x) = 2)

/-- One point of a cut circle identifies every full cuff lying over that circle. -/
def cutCopiesAtEquiv (c : C) :
    originalFinitePantsCutCopies B c ≃ originalFinitePantsCuffsAt B (c.val.val 1) where
  toFun b := ⟨b.val, b.property.symm ▸ mem_range_self 1⟩
  invFun b := ⟨b.val, D.cuff_trace_eq_of_meets_cut B c b.val (mem_range_self 1) b.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

include D hfin hcut in
theorem card_cutCopies (c : C) : Nat.card (originalFinitePantsCutCopies B c) = 2 := by
  have hx : c.val.val 1 ∈ hubbardCurveUnion C :=
    mem_iUnion₂.mpr ⟨c.val, c.property, mem_range_self 1⟩
  calc
    Nat.card (originalFinitePantsCutCopies B c) =
        Nat.card (originalFinitePantsCuffsAt B (c.val.val 1)) := Nat.card_congr (D.cutCopiesAtEquiv B c)
    _ = Nat.card (originalFinitePantsFiber B (c.val.val 1)) := D.card_cuffsAt_eq_fiber hfin B (Or.inl hx)
    _ = 2 := hcut _ hx

/-- Choose the two actual cuff labels, retaining their already-given circle maps. -/
def cutCopiesEquiv (c : C) : Fin 2 ≃ originalFinitePantsCutCopies B c := by
  let := D.originalFinitePantsCuffIndex_finite hfin B
  let : Fintype (originalFinitePantsCutCopies B c) := Fintype.ofFinite _
  have hcard : Fintype.card (originalFinitePantsCutCopies B c) = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact D.card_cutCopies hfin B hcut c
  exact (Fintype.equivFinOfCardEq hcard).symm

/-- Different cut circles have different cuff labels; the two copies of each
circle are distinct because the chosen finite equivalence is injective. -/
def cutSides : (C × Fin 2) ↪ OriginalPantsCuffIndex (fun j => (B j).model) where
  toFun p := (D.cutCopiesEquiv hfin B hcut p.1 p.2).val
  inj' := by
    rintro ⟨c, e⟩ ⟨d, f⟩ he
    have ht : range c.val.val = range d.val.val :=
      (D.cutCopiesEquiv hfin B hcut c e).property.symm.trans
        ((congrArg (fun b => range (originalFinitePantsCuffCircle B b)) he).trans
          (D.cutCopiesEquiv hfin B hcut d f).property)
    have hcd : c = d := by
      by_contra hn
      exact disjoint_left.mp (hc.1.1 c.property d.property (fun h => hn (Subtype.ext h)))
        (mem_range_self 1) (ht.subset (mem_range_self 1))
    subst d
    have hef : e = f := (D.cutCopiesEquiv hfin B hcut c).injective (Subtype.ext he)
    subst f
    rfl

theorem cutSides_eq (c : C) (e : Fin 2) :
    range (originalFinitePantsCuffCircle B (D.cutSides hfin hc B hcut (c, e))) = range c.val.val :=
  (D.cutCopiesEquiv hfin B hcut c e).property

theorem mem_cutSides_range_iff (b : OriginalPantsCuffIndex (fun j => (B j).model)) :
    b ∈ range (D.cutSides hfin hc B hcut) ↔
      ∃ c : C, range (originalFinitePantsCuffCircle B b) = range c.val.val := by
  constructor
  · rintro ⟨⟨c, e⟩, rfl⟩
    exact ⟨c, D.cutSides_eq hfin hc B hcut c e⟩
  · rintro ⟨c, hb⟩
    obtain ⟨e, he⟩ := (D.cutCopiesEquiv hfin B hcut c).surjective ⟨b, hb⟩
    exact ⟨(c, e), congrArg Subtype.val he⟩

include D hfin hc hcut in
theorem remaining_cuff_subset_boundary (b : OriginalPantsCuffIndex (fun j => (B j).model))
    (hb : b ∉ range (D.cutSides hfin hc B hcut)) :
    range (originalFinitePantsCuffCircle B b) ⊆ (U : Set S)ᶜ := by
  intro x hx
  have hy : i x ∈ ⋃₀ L := ⟨_, (B b.1).label b.2, mem_image_of_mem i hx⟩
  rw [D.cut_union, D.embedding.injective.mem_set_image] at hy
  rcases hy with hy | hy
  · obtain ⟨c, hcC, hxc⟩ := mem_iUnion₂.mp hy
    have ht := D.cuff_trace_eq_of_meets_cut B ⟨c, hcC⟩ b hxc hx
    exact False.elim (hb ((D.mem_cutSides_range_iff hfin hc B hcut b).mpr ⟨⟨c, hcC⟩, ht⟩))
  · exact hy

include D hfin hc hcut in
theorem remaining_cuffs_disjoint
    (hbd : ∀ x ∈ (U : Set S)ᶜ, Nat.card (originalFinitePantsFiber B x) = 1) :
    (range (D.cutSides hfin hc B hcut))ᶜ |>.PairwiseDisjoint
      (fun b => range (originalFinitePantsCuffCircle B b)) := by
  intro b hb d hd hne
  apply disjoint_left.mpr
  intro x hxb hxd
  have hx := D.remaining_cuff_subset_boundary hfin hc B hcut b hb hxb
  have hcard : Nat.card (originalFinitePantsCuffsAt B x) = 1 :=
    (D.card_cuffsAt_eq_fiber hfin B (Or.inr hx)).trans (hbd x hx)
  let := (Nat.card_eq_one_iff_unique.mp hcard).1
  exact hne (congrArg Subtype.val (Subsingleton.elim
    (⟨b, hxb⟩ : originalFinitePantsCuffsAt B x) ⟨d, hxd⟩))

include D hfin hc hcut in
theorem remaining_cuffs_cover
    (hbd : ∀ x ∈ (U : Set S)ᶜ, Nat.card (originalFinitePantsFiber B x) = 1) :
    (⋃ b : {b : OriginalPantsCuffIndex (fun j => (B j).model) //
      b ∉ range (D.cutSides hfin hc B hcut)}, range (originalFinitePantsCuffCircle B b.val)) = (U : Set S)ᶜ := by
  ext x
  constructor
  · intro hx
    obtain ⟨b, hxb⟩ := mem_iUnion.mp hx
    exact D.remaining_cuff_subset_boundary hfin hc B hcut b.val b.property hxb
  · intro hx
    have hcard : Nat.card (originalFinitePantsCuffsAt B x) = 1 :=
      (D.card_cuffsAt_eq_fiber hfin B (Or.inr hx)).trans (hbd x hx)
    obtain ⟨b⟩ := (Nat.card_eq_one_iff_unique.mp hcard).2
    have hb : b.val ∉ range (D.cutSides hfin hc B hcut) := by
      intro hb
      obtain ⟨c, he⟩ := (D.mem_cutSides_range_iff hfin hc B hcut b.val).mp hb
      exact hx (hc.2.1 c.val c.property (he ▸ b.property))
    exact mem_iUnion.mpr ⟨⟨b.val, hb⟩, b.property⟩

end OriginalFiniteCutAmbient
end LowDimensionalTopology.Geometry.Surfaces
