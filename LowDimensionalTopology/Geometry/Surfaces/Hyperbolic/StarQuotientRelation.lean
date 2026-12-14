/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.External.OpenAIMath.BlockQuotientTopology

/-! A transitive local transport relation extends to every equal fiber on
an actual covering open neighborhood of a finite star quotient. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace LowDimensionalTopology.Geometry.Surfaces
open OAI.Yamabe.Manifolds OAI.Yamabe.Surgery

/-- Both points in the final open neighborhood may lie outside the
closed core. Their relation is obtained through an actual core representative. -/
theorem exists_star_quotient_relation_neighborhood
    {Z : Type} [TopologicalSpace Z] [T2Space Z]
    (G : StarGlue Z) (p : Z → G.M) (hp : G.QuotientConditions p)
    (P : Z → Z → Prop)
    (htrans : ∀ ⦃x y z⦄, P x y → P y z → P x z)
    (hrefl : ∀ x ∈ G.K, ∀ᶠ z in 𝓝 x, P z z)
    (hedge : ∀ l, ∀ x ∈ G.d l, ∀ᶠ z in 𝓝 x, P z (G.f l z)) :
    ∃ s : Set Z, IsOpen s ∧ G.K ⊆ s ∧ IsLocalHomeomorphOn p s ∧ p '' s = univ ∧
      ∀ x ∈ s, ∀ y ∈ s, p x = p y → P x y := by
  let good : Set Z := {z | LocalHomeomorphismAt p z ∧
    ∀ y ∈ G.K, p z = p y → P z y ∧ P y z}
  have hgood (x : Z) (hx : x ∈ G.K) : good ∈ 𝓝 x :=
    (hp.lh hx).eventually.and (hp.transfer P htrans hrefl hedge hx)
  let s := interior good
  have hKs : G.K ⊆ s := fun x hx => mem_interior_iff_mem_nhds.mpr (hgood x hx)
  refine ⟨s, isOpen_interior, hKs, ?_, ?_, ?_⟩
  · intro x hx
    exact (interior_subset hx).1
  · apply eq_univ_of_forall
    intro y
    obtain ⟨x, hx, hxy⟩ := hp.surjective y
    exact ⟨x, hKs hx, hxy⟩
  · intro x hx y hy hxy
    obtain ⟨k, hk, hkp⟩ := hp.surjective (p x)
    have hxk := (interior_subset hx).2 k hk hkp.symm
    have hyk := (interior_subset hy).2 k hk (hxy.symm.trans hkp.symm)
    exact htrans hxk.1 hyk.2

end LowDimensionalTopology.Geometry.Surfaces
