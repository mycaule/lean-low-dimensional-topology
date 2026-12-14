/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPositivePairingClocks

/-! Actual labelled whole-core comparisons with equal paired boundary
degrees are corrected into exactly compatible whole-core maps. All circle
corrections and simultaneous collar extensions are constructed internally.
The remaining degree equality is explicit, not asserted as an input-free
marked gluing theorem. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces TauCeti

/-- Correct arbitrary actual labelled whole-core comparisons when the
two actual pairing degrees coincide. The output contains the exact whole
boundary squares and the exact original pairing square, including self-gluing. -/
theorem exists_compatible_closed_pants_comparisons
    {g : ℕ} (inc : OriginalFNCuffIncidence g)
    {Y Z : Fin (2 * g - 2) → Type}
    [∀ a, TopologicalSpace (Y a)] [∀ a, TopologicalSpace (Z a)]
    [∀ a, ChartedSpace (EuclideanHalfSpace 2) (Y a)]
    (C₀ : ∀ a, Y a ≃ₜ pantsClosedPlanarRegion)
    (C₁ : ∀ a, Z a ≃ₜ pantsClosedPlanarRegion)
    {B₀ B₁ : Fin (3 * g - 3) × Fin 2 → Type}
    [∀ s, TopologicalSpace (B₀ s)] [∀ s, TopologicalSpace (B₁ s)]
    (v₀ : ∀ s, B₀ s → Y (inc.copy s).1) (v₁ : ∀ s, B₁ s → Z (inc.copy s).1)
    (κ₀ : ∀ s, Circle ≃ₜ B₀ s) (κ₁ : ∀ s, Circle ≃ₜ B₁ s)
    (hκ₀ : ∀ s v, C₀ (inc.copy s).1 (v₀ s (κ₀ s v)) = pantsBoundaryClock (inc.copy s).2 v)
    (hκ₁ : ∀ s v, C₁ (inc.copy s).1 (v₁ s (κ₁ s v)) = pantsBoundaryClock (inc.copy s).2 v)
    (H₀ : ∀ j, B₀ (j, 0) ≃ₜ B₀ (j, 1))
    (H₁ : ∀ j, B₁ (j, 0) ≃ₜ B₁ (j, 1))
    (hdeg : ∀ j,
      Homeomorph.circleOrientationHom ((κ₀ (j, 0)).trans ((H₀ j).trans (κ₀ (j, 1)).symm)) =
      Homeomorph.circleOrientationHom ((κ₁ (j, 0)).trans ((H₁ j).trans (κ₁ (j, 1)).symm))) :
    ∃ (E : ∀ a, Y a ≃ₜ Z a) (b : ∀ s, B₀ s ≃ₜ B₁ s),
      (∀ s z, E (inc.copy s).1 (v₀ s z) = v₁ s (b s z)) ∧
      (∀ j z, b (j, 1) (H₀ j z) = H₁ j (b (j, 0) z)) := by
  let K₀ j := (κ₀ (j, 0)).trans ((H₀ j).trans (κ₀ (j, 1)).symm)
  let K₁ j := (κ₁ (j, 0)).trans ((H₁ j).trans (κ₁ (j, 1)).symm)
  let h := positivePairingClockChange K₀ K₁
  obtain ⟨Ψ, hΨ, _hfix⟩ := exists_positive_paired_pants_clock_corrections inc C₀ K₀ K₁ hdeg
  let E a := (C₀ a).trans ((Ψ a).finalHomeomorph.trans (C₁ a).symm)
  let b s := (κ₀ s).symm.trans ((h s).trans (κ₁ s))
  refine ⟨E, b, ?_, ?_⟩
  · intro s z
    obtain ⟨v, rfl⟩ := (κ₀ s).surjective z
    apply (C₁ (inc.copy s).1).injective
    change C₁ (inc.copy s).1 ((C₁ (inc.copy s).1).symm
      ((Ψ (inc.copy s).1).finalHomeomorph (C₀ (inc.copy s).1 (v₀ s (κ₀ s v))))) = _
    rw [(C₁ (inc.copy s).1).apply_symm_apply, hκ₀, hΨ]
    change pantsBoundaryClock (inc.copy s).2 (h s v) =
      C₁ (inc.copy s).1 (v₁ s (κ₁ s (h s ((κ₀ s).symm (κ₀ s v)))))
    rw [(κ₀ s).symm_apply_apply, hκ₁]
  · intro j z
    apply (κ₁ (j, 1)).symm.injective
    have hh := positivePairingClockChange_pair K₀ K₁ j ((κ₀ (j, 0)).symm z)
    simpa only [b, Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
      K₀, K₁, Homeomorph.apply_symm_apply] using hh

end LowDimensionalTopology.Geometry.Teichmuller
