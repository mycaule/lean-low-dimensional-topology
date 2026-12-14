/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FinitePantsAmbientCore

/-! Genuine two-sector neighborhood germs retain their original piece
labels when inserted in the ambient disjoint union. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open OAI.Yamabe.Manifolds

variable {A : Type} {Y : A → Type} [∀ a, TopologicalSpace (Y a)]
    (a b : A) [Nonempty (Y a)] [Nonempty (Y b)]
    (e : OpenPartialHomeomorph (Y a) (Y b)) (K : ∀ a, Set (Y a))

/-- The actual first sector and its paired second sector, with both
piece tags retained, including self-gluing. -/
theorem sigmaAmbientPartialChange_sector_germ (S : Set (Y a)) (x : Y a)
    (htile : ∀ᶠ z in 𝓝 x,
      (z ∈ K a ∨ e z ∈ K b) ∧ (z ∈ K a → e z ∈ K b → z ∈ S)) :
    ∀ᶠ z in 𝓝 (Sigma.mk a x),
      (z ∈ {z : Σ a, Y a | z.2 ∈ K z.1} ∨
        sigmaAmbientPartialChange a b e z ∈ {z : Σ a, Y a | z.2 ∈ K z.1}) ∧
      (z ∈ {z : Σ a, Y a | z.2 ∈ K z.1} →
        sigmaAmbientPartialChange a b e z ∈ {z : Σ a, Y a | z.2 ∈ K z.1} →
          z ∈ Sigma.mk a '' S) := by
  apply (LocalHomeomorphismAt.eventually_iff
    (IsOpenEmbedding.sigmaMk.isLocalHomeomorph x)).mpr
  filter_upwards [htile] with z hz
  rw [sigmaAmbientPartialChange_apply]
  exact ⟨hz.1, fun h₁ h₂ => ⟨z, hz.2 h₁ h₂, rfl⟩⟩

/-- The same ambient partial change uses its actual inverse for the
opposite tagged sector. -/
theorem sigmaAmbientPartialChange_symm_sector_germ (S : Set (Y b)) (x : Y b)
    (htile : ∀ᶠ z in 𝓝 x,
      (z ∈ K b ∨ e.symm z ∈ K a) ∧ (z ∈ K b → e.symm z ∈ K a → z ∈ S)) :
    ∀ᶠ z in 𝓝 (Sigma.mk b x),
      (z ∈ {z : Σ a, Y a | z.2 ∈ K z.1} ∨
        (sigmaAmbientPartialChange a b e).symm z ∈ {z : Σ a, Y a | z.2 ∈ K z.1}) ∧
      (z ∈ {z : Σ a, Y a | z.2 ∈ K z.1} →
        (sigmaAmbientPartialChange a b e).symm z ∈ {z : Σ a, Y a | z.2 ∈ K z.1} →
          z ∈ Sigma.mk b '' S) := by
  apply (LocalHomeomorphismAt.eventually_iff
    (IsOpenEmbedding.sigmaMk.isLocalHomeomorph x)).mpr
  filter_upwards [htile] with z hz
  rw [sigmaAmbientPartialChange_symm_apply]
  exact ⟨hz.1, fun h₁ h₂ => ⟨z, hz.2 h₁ h₂, rfl⟩⟩

end LowDimensionalTopology.Geometry.Teichmuller
