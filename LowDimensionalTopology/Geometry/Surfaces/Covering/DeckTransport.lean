/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Covering.UniversalDeck

/-! Deck group transport by an actual commutative square of homeomorphisms. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces

/-- Conjugation by the supplied lift, with exact equivariance at every point. -/
theorem exists_deck_transport_of_lift
    {X Y U V : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace U] [TopologicalSpace V]
    (p : U → X) (q : V → Y) (f : X ≃ₜ Y) (L : U ≃ₜ V)
    (hL : ∀ z, q (L z) = f (p z)) :
    ∃ ρ : deck p ≃* deck q, ∀ a z, ρ a • L z = L (a • z) := by
  have hK (z : V) : p (L.symm z) = f.symm (q z) := by
    apply f.injective
    rw [← hL, L.apply_symm_apply, f.apply_symm_apply]
  let A : deck p → deck q := fun a =>
    ⟨(L.symm.trans a.val).trans L, by
      funext z
      change q (L (a • L.symm z)) = _
      rw [hL, deck.proj_smul a, hK, f.apply_symm_apply]⟩
  let C : deck q → deck p := fun a =>
    ⟨(L.trans a.val).trans L.symm, by
      funext z
      change p (L.symm (a • L z)) = _
      rw [hK, deck.proj_smul a, hL, f.symm_apply_apply]⟩
  have hA (a : deck p) (z : V) : A a • z = L (a • L.symm z) := rfl
  have hC (a : deck q) (z : U) : C a • z = L.symm (a • L z) := rfl
  let ρ : deck p ≃* deck q :=
    { toFun := A
      invFun := C
      left_inv := by
        intro a
        apply Subtype.ext
        apply Homeomorph.ext
        intro z
        change C (A a) • z = a • z
        rw [hC, hA, L.symm_apply_apply, L.symm_apply_apply]
      right_inv := by
        intro a
        apply Subtype.ext
        apply Homeomorph.ext
        intro z
        change A (C a) • z = a • z
        rw [hA, hC, L.apply_symm_apply, L.apply_symm_apply]
      map_mul' := by
        intro a b
        apply Subtype.ext
        apply Homeomorph.ext
        intro z
        change A (a * b) • z = (A a * A b) • z
        rw [hA, mul_smul, mul_smul, hA, hA, L.symm_apply_apply] }
  refine ⟨ρ, fun a z => ?_⟩
  change A a • L z = _
  rw [hA, L.symm_apply_apply]


end LowDimensionalTopology.Geometry.Surfaces
