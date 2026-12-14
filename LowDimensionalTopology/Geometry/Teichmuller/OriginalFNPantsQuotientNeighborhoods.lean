/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPantsQuotientInterior

/-! Exact saturated neighborhoods of the finite pants boundary quotient.
These criteria support actual cross-seam charts and retain both copies in
self-gluing. They do not assume or claim a surface atlas. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Teichmuller

variable {I B Z : Type*} [TopologicalSpace B] [TopologicalSpace Z]
    (f : I → C(B, Z)) (hf : Function.Injective (fun p : I × B => f p.1 p.2))
    (σ : I → I) (hσ : Function.Involutive σ)


/-- Saturation adds exactly the prescribed partners of cuff points in U;
no longer chain of identifications produces additional points. -/
theorem finiteBoundaryPairing_preimage_image (U : Set Z) :
    let q := Quotient.mk (finiteBoundaryPairingSetoid f hf σ hσ)
    q ⁻¹' (q '' U) = U ∪ ⋃ i, f (σ i) '' ((f i) ⁻¹' U) := by
  dsimp only
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    rcases (finiteBoundaryPairing_quotient_eq_iff f hf σ hσ y x).mp he with h | ⟨i, t, ht, hx⟩
    · exact Or.inl (h ▸ hy)
    · exact Or.inr (mem_iUnion.mpr ⟨i, t, (show f i t ∈ U from ht ▸ hy), hx.symm⟩)
  · rintro (hx | hx)
    · exact ⟨x, hx, rfl⟩
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hx
      exact ⟨f i t, ht, (finiteBoundaryPairing_quotient_eq_iff f hf σ hσ _ _).mpr
        (Or.inr ⟨i, t, rfl, rfl⟩)⟩

/-- A subset is saturated exactly when it contains the partner of every
boundary point it contains. The condition uses the actual pairing maps. -/
theorem finiteBoundaryPairing_saturated_iff (U : Set Z) :
    (Quotient.mk (finiteBoundaryPairingSetoid f hf σ hσ) ⁻¹'
      (Quotient.mk (finiteBoundaryPairingSetoid f hf σ hσ) '' U) = U) ↔
      ∀ i t, f i t ∈ U → f (σ i) t ∈ U := by
  rw [finiteBoundaryPairing_preimage_image]
  constructor
  · intro h i t ht
    exact h ▸ (show f (σ i) t ∈ U ∪ ⋃ j, f (σ j) '' ((f j) ⁻¹' U)
      from Or.inr (mem_iUnion.mpr ⟨i, t, ht, rfl⟩))
  · intro h
    apply union_eq_left.mpr
    rintro x hx
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hx
    exact h i t ht

/-- Paired open collar patches have open image in the literal quotient
as soon as their actual boundary membership agrees. -/
theorem finiteBoundaryPairing_isOpen_image_of_invariant
    {U : Set Z} (hU : IsOpen U)
    (hpair : ∀ i t, f i t ∈ U → f (σ i) t ∈ U) :
    IsOpen (Quotient.mk (finiteBoundaryPairingSetoid f hf σ hσ) '' U) := by
  have hq : IsQuotientMap (Quotient.mk (finiteBoundaryPairingSetoid f hf σ hσ)) :=
    isQuotientMap_quot_mk
  apply hq.isOpen_preimage.mp
  rw [(finiteBoundaryPairing_saturated_iff f hf σ hσ U).mpr hpair]
  exact hU

end LowDimensionalTopology.Geometry.Teichmuller
