/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.OriginalPositiveDehnTwist

/-! # Retaining a prescribed embedded circle as the literal annulus core -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces

/-- An actual closed annulus with the same core image can be reparametrized
to retain any prescribed embedded circle clock at the same interior height. -/
theorem exists_annulus_with_prescribed_core_clock
    {X : Type} [TopologicalSpace X] [T2Space X]
    (B : Circle × I → X) (hB : Topology.IsClosedEmbedding B)
    (ho : IsOpen (B '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (c : Circle → X) (hc : Topology.IsEmbedding c) (t : I)
    (hrange : range c = range (fun z : Circle => B (z, t))) :
    ∃ e : Circle × I → X, Topology.IsClosedEmbedding e ∧
      IsOpen (e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}) ∧
      ∀ z : Circle, e (z, t) = c z := by
  let b : Circle → X := fun z => B (z, t)
  have hbc : Continuous b := hB.continuous.comp (continuous_id.prodMk continuous_const)
  have hbi : Function.Injective b := by
    intro z w h
    exact congrArg Prod.fst (hB.isEmbedding.injective h)
  let eb : Circle ≃ₜ range b := (hbc.isClosedEmbedding hbi).isEmbedding.toHomeomorph
  let ec : Circle ≃ₜ range c := hc.toHomeomorph
  let k : Circle ≃ₜ Circle := ec.trans ((Homeomorph.setCongr hrange).trans eb.symm)
  let K : Circle × I ≃ₜ Circle × I := k.prodCongr (Homeomorph.refl I)
  let e : Circle × I → X := B ∘ K
  have he : Topology.IsClosedEmbedding e := hB.comp K.isClosedEmbedding
  have hcore (z : Circle) : e (z, t) = c z := by
    change (eb (eb.symm ((Homeomorph.setCongr hrange) (ec z)))).val = c z
    rw [eb.apply_symm_apply]
    rfl
  have himage : e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} =
      B '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} := by
    ext x
    constructor
    · rintro ⟨⟨z, u⟩, hu, rfl⟩
      exact ⟨(k z, u), hu, rfl⟩
    · rintro ⟨⟨z, u⟩, hu, rfl⟩
      refine ⟨(k.symm z, u), hu, ?_⟩
      change B (k (k.symm z), u) = B (z, u)
      rw [k.apply_symm_apply]
  exact ⟨e, he, himage.symm ▸ ho, hcore⟩

end LowDimensionalTopology.Geometry.Surfaces
