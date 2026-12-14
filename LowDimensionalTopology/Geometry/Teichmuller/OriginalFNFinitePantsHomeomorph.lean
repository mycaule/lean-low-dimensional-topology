/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNReferenceFiniteQuotient

/-! Actual maps of the original closed pieces descend to actual finite
pants quotient homeomorphisms when their actual boundary restrictions
commute with the two pairings. The quotient map and its inverse are
constructed, rather than supplied as a marked-target certificate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Teichmuller

section
variable {g : ℕ} (inc : OriginalFNCuffIncidence g)
    {B : Type} [TopologicalSpace B] [CompactSpace B]
    (Core₀ Core₁ : Fin (2 * g - 2) → Type)
    [∀ a, TopologicalSpace (Core₀ a)] [∀ a, T2Space (Core₀ a)]
    [∀ a, TopologicalSpace (Core₁ a)] [∀ a, T2Space (Core₁ a)]
    (β₀ : ∀ a, Fin 3 → C(B, Core₀ a)) (β₁ : ∀ a, Fin 3 → C(B, Core₁ a))
    (hβ₀ : ∀ a i, Function.Injective (β₀ a i))
    (hβ₁ : ∀ a i, Function.Injective (β₁ a i))
    (hd₀ : ∀ a, Pairwise (fun i k : Fin 3 => Disjoint (range (β₀ a i)) (range (β₀ a k))))
    (hd₁ : ∀ a, Pairwise (fun i k : Fin 3 => Disjoint (range (β₁ a i)) (range (β₁ a k))))
    (H₀ : ∀ j : Fin (3 * g - 3),
      range (β₀ (inc.copy (j, 0)).1 (inc.copy (j, 0)).2) ≃ₜ
        range (β₀ (inc.copy (j, 1)).1 (inc.copy (j, 1)).2))
    (H₁ : ∀ j : Fin (3 * g - 3),
      range (β₁ (inc.copy (j, 0)).1 (inc.copy (j, 0)).2) ≃ₜ
        range (β₁ (inc.copy (j, 1)).1 (inc.copy (j, 1)).2))
    (E : ∀ a, Core₀ a ≃ₜ Core₁ a)
    (b : ∀ s : Fin (3 * g - 3) × Fin 2,
      range (β₀ (inc.copy s).1 (inc.copy s).2) ≃ₜ
        range (β₁ (inc.copy s).1 (inc.copy s).2))
    (hEb : ∀ s z, E (inc.copy s).1 z.val = (b s z).val)
    (hpair : ∀ j z, b (j, 1) (H₀ j z) = H₁ j (b (j, 0) z))

/-- The original component homeomorphisms on the actual tagged union. -/
def finitePantsComponentSigmaHomeomorph : (Σ a, Core₀ a) ≃ₜ Σ a, Core₁ a where
  toEquiv := Equiv.sigmaCongrRight (fun a => (E a).toEquiv)
  continuous_toFun := continuous_sigma_iff.mpr (fun a =>
    continuous_sigmaMk.comp (E a).continuous)
  continuous_invFun := continuous_sigma_iff.mpr (fun a =>
    continuous_sigmaMk.comp (E a).symm.continuous)

include hEb hpair in
/-- The actual component maps respect the whole source equivalence
relation, using only their genuine cuff restriction squares. -/
theorem finitePantsGluing_componentHomeomorph_respects :
    ∀ x y, (finitePantsGluingSetoid inc Core₀ β₀ hβ₀ hd₀ H₀).r x y →
      (finitePantsGluingSetoid inc Core₁ β₁ hβ₁ hd₁ H₁).r
        ⟨x.1, E x.1 x.2⟩ ⟨y.1, E y.1 y.2⟩ := by
  let p : (Σ a, Core₀ a) → Quotient (finitePantsGluingSetoid inc Core₁ β₁ hβ₁ hd₁ H₁) :=
    fun x => Quotient.mk _ ⟨x.1, E x.1 x.2⟩
  have hp (j : Fin (3 * g - 3))
      (z : range (β₀ (inc.copy (j, 0)).1 (inc.copy (j, 0)).2)) :
      p ⟨(inc.copy (j, 0)).1, z.val⟩ = p ⟨(inc.copy (j, 1)).1, (H₀ j z).val⟩ := by
    change Quotient.mk (finitePantsGluingSetoid inc Core₁ β₁ hβ₁ hd₁ H₁)
      (⟨(inc.copy (j, 0)).1, E _ z.val⟩ : Σ a, Core₁ a) =
      Quotient.mk (finitePantsGluingSetoid inc Core₁ β₁ hβ₁ hd₁ H₁)
        (⟨(inc.copy (j, 1)).1, E _ (H₀ j z).val⟩ : Σ a, Core₁ a)
    rw [hEb (j, 0) z, hEb (j, 1) (H₀ j z), hpair]
    exact finitePantsGluing_pairs_boundary inc Core₁ β₁ hβ₁ hd₁ H₁ j (b (j, 0) z)
  intro x y hxy
  exact Quotient.exact
    (finitePantsGluing_factors inc Core₀ β₀ hβ₀ hd₀ H₀ p hp x y hxy)

omit [CompactSpace B] [∀ a, T2Space (Core₀ a)] [∀ a, T2Space (Core₁ a)] in
include hEb in
private theorem finitePantsGluing_componentHomeomorph_inverse_boundary :
    ∀ s z, (E (inc.copy s).1).symm z.val = ((b s).symm z).val := by
  intro s z
  apply (E (inc.copy s).1).injective
  rw [(E (inc.copy s).1).apply_symm_apply, hEb, (b s).apply_symm_apply]

omit [CompactSpace B] [∀ a, T2Space (Core₀ a)] [∀ a, T2Space (Core₁ a)] in
include hpair in
private theorem finitePantsGluing_componentHomeomorph_inverse_pair :
    ∀ j z, (b (j, 1)).symm (H₁ j z) = H₀ j ((b (j, 0)).symm z) := by
  intro j z
  apply (b (j, 1)).injective
  rw [(b (j, 1)).apply_symm_apply, hpair, (b (j, 0)).apply_symm_apply]

/-- Actual component homeomorphisms with matching genuine boundary
values produce an actual quotient homeomorphism, including self-gluing. -/
def finitePantsGluing_componentHomeomorph :
    Quotient (finitePantsGluingSetoid inc Core₀ β₀ hβ₀ hd₀ H₀) ≃ₜ
      Quotient (finitePantsGluingSetoid inc Core₁ β₁ hβ₁ hd₁ H₁) :=
  Homeomorph.Quotient.congr (finitePantsComponentSigmaHomeomorph Core₀ Core₁ E) (by
    intro x y
    constructor
    · exact finitePantsGluing_componentHomeomorph_respects
        inc Core₀ Core₁ β₀ β₁ hβ₀ hβ₁ hd₀ hd₁ H₀ H₁ E b hEb hpair x y
    · intro hxy
      have hinv := finitePantsGluing_componentHomeomorph_respects
        inc Core₁ Core₀ β₁ β₀ hβ₁ hβ₀ hd₁ hd₀ H₁ H₀ (fun a => (E a).symm)
        (fun s => (b s).symm)
        (finitePantsGluing_componentHomeomorph_inverse_boundary inc Core₀ Core₁ β₀ β₁ E b hEb)
        (finitePantsGluing_componentHomeomorph_inverse_pair inc Core₀ Core₁ β₀ β₁ H₀ H₁ b hpair)
        ⟨x.1, E x.1 x.2⟩ ⟨y.1, E y.1 y.2⟩ hxy
      simpa only [Homeomorph.symm_apply_apply] using hinv)

@[simp] theorem finitePantsGluing_componentHomeomorph_mk (x : Σ a, Core₀ a) :
    finitePantsGluing_componentHomeomorph inc Core₀ Core₁ β₀ β₁ hβ₀ hβ₁ hd₀ hd₁ H₀ H₁ E b hEb hpair
        (Quotient.mk _ x) = Quotient.mk _ ⟨x.1, E x.1 x.2⟩ := rfl

end
end LowDimensionalTopology.Geometry.Teichmuller
