/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.RoundCoreCollars

/-! The actual double of a compact retained region, with its literal fold retraction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
namespace LowDimensionalTopology.Geometry.Surfaces

namespace RoundCoreCollars
variable {X : Type} [TopologicalSpace X] {K : Set X} (D : RoundCoreCollars K)

/-- Two copies of the retained region, identified at the same boundary points. -/
abbrev Double := ClosedGluing D.seam D.seam

/-- The first retained copy. -/
def positive : K → D.Double := ClosedGluing.inl

/-- The reflected retained copy. -/
def negative : K → D.Double := ClosedGluing.inr

@[simp] theorem positive_seam (a : Fin D.count × Circle) :
    D.positive (D.seam a) = D.negative (D.seam a) :=
  ClosedGluing.inl_apply_eq_inr_apply a

theorem positive_injective : Function.Injective D.positive :=
  ClosedGluing.inl_injective D.seam_injective D.seam_injective

theorem negative_injective : Function.Injective D.negative :=
  ClosedGluing.inr_injective D.seam_injective D.seam_injective

theorem positive_eq_negative_iff (x y : K) :
    D.positive x = D.negative y ↔ ∃ a, D.seam a = x ∧ D.seam a = y :=
  ClosedGluing.inl_eq_inr_iff D.seam_injective D.seam_injective

theorem positive_union_negative : range D.positive ∪ range D.negative = univ :=
  ClosedGluing.range_inl_union_range_inr

/-- Folding the two copies back to the original region retains every point. -/
def fold : D.Double → K :=
  Quotient.lift (Sum.elim id id) (by
    intro a b h
    induction h with
    | rel a b h => obtain ⟨c, rfl, rfl⟩ := h; rfl
    | refl => rfl
    | symm a b h ih => exact ih.symm
    | trans a b c hab hbc ihab ihbc => exact ihab.trans ihbc)

@[simp] theorem fold_positive (x : K) : D.fold (D.positive x) = x := rfl
@[simp] theorem fold_negative (x : K) : D.fold (D.negative x) = x := rfl

theorem continuous_fold : Continuous D.fold := by
  apply ClosedGluing.isQuotientMap_mk.continuous_iff.mpr
  exact continuous_id.sumElim continuous_id

theorem double_compactSpace : CompactSpace D.Double := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp D.compact
  exact ClosedGluing.compact

/-- Nonempty seam gluing joins the two connected retained copies. -/
theorem double_connectedSpace [ConnectedSpace K] (hne : Nonempty (Fin D.count)) :
    ConnectedSpace D.Double := by
  obtain ⟨i⟩ := hne
  have hp : IsConnected (range D.positive) :=
    isConnected_range ClosedGluing.continuous_inl
  have hn : IsConnected (range D.negative) :=
    isConnected_range ClosedGluing.continuous_inr
  have hi : (range D.positive ∩ range D.negative).Nonempty :=
    ⟨D.positive (D.seam (i, 1)), ⟨_, rfl⟩, ⟨_, (D.positive_seam (i, 1)).symm⟩⟩
  apply connectedSpace_iff_univ.mpr
  rw [← D.positive_union_negative]
  exact hp.union hi hn

variable [T2Space X]

theorem double_t2Space : T2Space D.Double :=
  ClosedGluing.hausdorff D.isClosedEmbedding_seam D.isClosedEmbedding_seam

theorem isClosedEmbedding_positive : IsClosedEmbedding D.positive :=
  ClosedGluing.isClosedEmbedding_inl D.isClosedEmbedding_seam D.isClosedEmbedding_seam

theorem isClosedEmbedding_negative : IsClosedEmbedding D.negative :=
  ClosedGluing.isClosedEmbedding_inr D.isClosedEmbedding_seam D.isClosedEmbedding_seam

omit [T2Space X] in
theorem positive_mem_negative_iff (x : K) :
    D.positive x ∈ range D.negative ↔ x.val ∈ frontier K := by
  rw [D.boundary]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨⟨i, z⟩, hx, _⟩ := (D.positive_eq_negative_iff x y).mp hy.symm
    exact mem_iUnion.mpr ⟨i, z, z.property, congrArg Subtype.val hx⟩
  · intro hx
    obtain ⟨i, z, hz, he⟩ := mem_iUnion.mp hx
    let a : Fin D.count × Circle := (i, ⟨z, hz⟩)
    exact ⟨x, ((D.positive_eq_negative_iff x x).mpr
      ⟨a, Subtype.ext he, Subtype.ext he⟩).symm⟩

omit [T2Space X] in
theorem positive_mem_negative_iff_not_interior (x : K) :
    D.positive x ∈ range D.negative ↔ x.val ∉ interior K := by
  rw [D.positive_mem_negative_iff, frontier]
  exact and_iff_right (subset_closure x.property)

omit [T2Space X] in
theorem negative_mem_positive_iff_not_interior (x : K) :
    D.negative x ∈ range D.positive ↔ x.val ∉ interior K := by
  constructor
  · rintro ⟨y, hy⟩
    have hxy := congrArg D.fold hy
    simp only [fold_positive, fold_negative] at hxy
    cases hxy
    exact (D.positive_mem_negative_iff_not_interior x).mp ⟨x, hy.symm⟩
  · intro hx
    obtain ⟨y, hy⟩ := (D.positive_mem_negative_iff_not_interior x).mpr hx
    have hxy := congrArg D.fold hy
    simp only [fold_positive, fold_negative] at hxy
    subst y
    exact ⟨x, hy.symm⟩

theorem exists_positive_chart (hne : (interior K).Nonempty) :
    ∃ a : OpenPartialHomeomorph X D.Double, a.source = interior K ∧
      ∀ x : K, x.val ∈ interior K → a x.val = D.positive x := by
  let e : interior K → K := Set.inclusion interior_subset
  have he : IsEmbedding e := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  have heq : range (D.positive ∘ e) = (range D.negative)ᶜ := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩ hc
      exact (D.positive_mem_negative_iff_not_interior (e x)).mp hc x.property
    · intro h
      have hy : y ∈ range D.positive ∪ range D.negative :=
        D.positive_union_negative.symm ▸ mem_univ _
      obtain ⟨x, rfl⟩ := hy.resolve_right h
      exact ⟨⟨x.val, not_not.mp (mt (D.positive_mem_negative_iff_not_interior x).mpr h)⟩, rfl⟩
  have hi : IsOpenEmbedding (D.positive ∘ e) :=
    ⟨D.isClosedEmbedding_positive.isEmbedding.comp he,
      heq.symm ▸ D.isClosedEmbedding_negative.isClosed_range.isOpen_compl⟩
  obtain ⟨a, ha, h⟩ := exists_open_chart_of_subtype isOpen_interior hne _ hi
  exact ⟨a, ha, fun x hx => h ⟨x.val, hx⟩⟩

theorem exists_negative_chart (hne : (interior K).Nonempty) :
    ∃ a : OpenPartialHomeomorph X D.Double, a.source = interior K ∧
      ∀ x : K, x.val ∈ interior K → a x.val = D.negative x := by
  let e : interior K → K := Set.inclusion interior_subset
  have he : IsEmbedding e := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  have heq : range (D.negative ∘ e) = (range D.positive)ᶜ := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩ hc
      exact (D.negative_mem_positive_iff_not_interior (e x)).mp hc x.property
    · intro h
      have hy : y ∈ range D.positive ∪ range D.negative :=
        D.positive_union_negative.symm ▸ mem_univ _
      obtain ⟨x, rfl⟩ := hy.resolve_left h
      exact ⟨⟨x.val, not_not.mp (mt (D.negative_mem_positive_iff_not_interior x).mpr h)⟩, rfl⟩
  have hi : IsOpenEmbedding (D.negative ∘ e) :=
    ⟨D.isClosedEmbedding_negative.isEmbedding.comp he,
      heq.symm ▸ D.isClosedEmbedding_positive.isClosed_range.isOpen_compl⟩
  obtain ⟨a, ha, h⟩ := exists_open_chart_of_subtype isOpen_interior hne _ hi
  exact ⟨a, ha, fun x hx => h ⟨x.val, hx⟩⟩

end RoundCoreCollars
end LowDimensionalTopology.Geometry.Surfaces
