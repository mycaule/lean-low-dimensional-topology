/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFinitePantsQuotient

/-! The interior of the actual finite boundary quotient embeds openly.
Its image is exactly the complement of the glued cuff traces. Thus original
interior charts descend without any additional quotient-openness premise;
the separate analytic charts across the glued cuffs are still required. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Teichmuller

variable {I B Z : Type*} [TopologicalSpace B] [TopologicalSpace Z]
    (f : I → C(B, Z)) (hf : Function.Injective (fun p : I × B => f p.1 p.2))
    (σ : I → I) (hσ : Function.Involutive σ)

/-- The finite collection of actual compact cuff traces is closed. -/
theorem finiteBoundaryPairing_boundary_isClosed [Finite I] [CompactSpace B] [T2Space Z] :
    IsClosed (range (fun p : I × B => f p.1 p.2)) := by
  have he : range (fun p : I × B => f p.1 p.2) = ⋃ i, range (f i) := by
    ext z
    simp only [mem_range, Prod.exists, mem_iUnion]
  rw [he]
  exact isClosed_iUnion_of_finite fun i => (isCompact_range (f i).continuous).isClosed

/-- An actual open subset disjoint from all cuffs has open image under
the finite gluing quotient. Its saturation adds no points. -/
theorem finiteBoundaryPairing_isOpen_image_of_disjoint
    {U : Set Z} (hU : IsOpen U) (hdis : U ⊆ (range (fun p : I × B => f p.1 p.2))ᶜ) :
    IsOpen (Quotient.mk (finiteBoundaryPairingSetoid f hf σ hσ) '' U) := by
  let q := Quotient.mk (finiteBoundaryPairingSetoid f hf σ hσ)
  have hs : q ⁻¹' (q '' U) = U := by
    ext x
    constructor
    · rintro ⟨y, hy, he⟩
      have hyx : y = x := finiteBoundaryPairing_injective_off_boundary f hf σ hσ (hdis hy) he
      exact hyx ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hq : IsQuotientMap q := isQuotientMap_quot_mk
  apply hq.isOpen_preimage.mp
  rwa [hs]

/-- The complement of all original cuff traces embeds openly in the
actual quotient. Only the given boundary pairing relation is used. -/
theorem finiteBoundaryPairing_interior_isOpenEmbedding
    [Finite I] [CompactSpace B] [T2Space Z] :
    IsOpenEmbedding (fun x : {z : Z // z ∉ range (fun p : I × B => f p.1 p.2)} =>
      Quotient.mk (finiteBoundaryPairingSetoid f hf σ hσ) x.val) := by
  let q := Quotient.mk (finiteBoundaryPairingSetoid f hf σ hσ)
  have hq : Continuous q := continuous_quot_mk
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap (hq.comp continuous_subtype_val)
  · intro x y hxy
    exact Subtype.ext (finiteBoundaryPairing_injective_off_boundary f hf σ hσ x.property hxy)
  · intro U hU
    have hsub := (finiteBoundaryPairing_boundary_isClosed f).isOpen_compl.isOpenEmbedding_subtypeVal
    have hi : IsOpen ((Subtype.val : {z : Z // z ∉ range (fun p : I × B => f p.1 p.2)} → Z) '' U) :=
      hsub.isOpenMap U hU
    have hh : IsOpen (q '' (Subtype.val '' U)) := by
      apply finiteBoundaryPairing_isOpen_image_of_disjoint f hf σ hσ hi
      rintro z ⟨x, _hx, rfl⟩
      exact x.property
    simpa only [Set.image_image, Function.comp_def] using hh

/-- The open interior image is exactly the complement of the glued cuff
image, for the same literal quotient map. -/
theorem finiteBoundaryPairing_interior_range :
    range (fun x : {z : Z // z ∉ range (fun p : I × B => f p.1 p.2)} =>
      Quotient.mk (finiteBoundaryPairingSetoid f hf σ hσ) x.val) =
      (Quotient.mk (finiteBoundaryPairingSetoid f hf σ hσ) ''
        range (fun p : I × B => f p.1 p.2))ᶜ := by
  let q := Quotient.mk (finiteBoundaryPairingSetoid f hf σ hσ)
  ext z
  constructor
  · rintro ⟨x, rfl⟩ ⟨y, hy, he⟩
    have hxy : x.val = y := finiteBoundaryPairing_injective_off_boundary f hf σ hσ x.property he.symm
    exact x.property (hxy.symm ▸ hy)
  · intro hz
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
    have hx : x ∉ range (fun p : I × B => f p.1 p.2) := by
      intro hb
      exact hz ⟨x, hb, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

end LowDimensionalTopology.Geometry.Teichmuller
