/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.ClosedAdjunction
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! Compact Hausdorff adjunctions and open charts on their images. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
namespace LowDimensionalTopology.Geometry.Surfaces


namespace ClosedGluing
variable {L X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {a : L → X} {b : L → Y}

/-- Compact adjunctions are compact even before any separation assumptions. -/
theorem compact [CompactSpace X] [CompactSpace Y] : CompactSpace (ClosedGluing a b) :=
  isQuotientMap_mk.surjective.compactSpace continuous_mk

/-- The two closed pieces cover the diagonal by two closed sets. -/
theorem hausdorff [TopologicalSpace L] [T2Space X] [T2Space Y] (ha : IsClosedEmbedding a) (hb : IsClosedEmbedding b) :
    T2Space (ClosedGluing a b) := by
  let f : X → ClosedGluing a b := inl
  let g : Y → ClosedGluing a b := inr
  have hf : IsClosedEmbedding f := isClosedEmbedding_inl ha hb
  have hg : IsClosedEmbedding g := isClosedEmbedding_inr ha hb
  apply t2_iff_isClosed_diagonal.mpr
  have he : diagonal (ClosedGluing a b) = Prod.map f f '' diagonal X ∪
      Prod.map g g '' diagonal Y := by
    apply subset_antisymm
    · rintro ⟨x, y⟩ (h : x = y)
      subst y
      induction x using ind with
      | h₁ p => exact Or.inl ⟨(p, p), rfl, rfl⟩
      | h₂ p => exact Or.inr ⟨(p, p), rfl, rfl⟩
    · rintro _ (⟨⟨u, v⟩, (h : u = v), rfl⟩ | ⟨⟨u, v⟩, (h : u = v), rfl⟩)
      · exact congrArg f h
      · exact congrArg g h
  rw [he]
  exact ((hf.prodMap hf).isClosedMap _ isClosed_diagonal).union
    ((hg.prodMap hg).isClosedMap _ isClosed_diagonal)

/-- Openness can be checked on the two original pieces. -/
theorem isOpen_of_preimages {W : Set (ClosedGluing a b)}
    (hl : IsOpen (inl ⁻¹' W)) (hr : IsOpen (inr ⁻¹' W)) : IsOpen W := by
  rw [isQuotientMap_mk.isOpen_preimage.symm]
  exact isOpen_sum_iff.mpr ⟨hl, hr⟩

end ClosedGluing

/-- An open embedding of an open subspace gives a chart on the ambient carrier. -/
theorem exists_open_chart_of_subtype {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set X} (hU : IsOpen U) (hu : U.Nonempty) (f : U → Y) (hf : IsOpenEmbedding f) :
    ∃ e : OpenPartialHomeomorph X Y, e.source = U ∧ ∀ x : U, e x.val = f x := by
  let : Nonempty U := hu.to_subtype
  let s := hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  let t := hf.toOpenPartialHomeomorph f
  refine ⟨s.symm.trans t, ?_, fun x => congrArg f (s.left_inv (show x ∈ s.source from mem_univ _))⟩
  ext x
  change (x ∈ (Subtype.val : U → X) '' univ ∧ s.symm x ∈ (univ : Set U)) ↔ _
  simp


end LowDimensionalTopology.Geometry.Surfaces
