/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.External.OpenAIMath.BlockQuotientTopology
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticAtlasOpenDescent
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticFiberGerms

/-! Actual analytic face maps give a compatible Riemann atlas on the
literal star quotient. The whole covering open neighborhood and all its
fiber transports are constructed, including fibers away from the core. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace LowDimensionalTopology.Geometry.Surfaces
open OAI.Yamabe.Manifolds OAI.Yamabe.Surgery

variable {Z : Type} [TopologicalSpace Z] [T2Space Z]
    (A : RiemannAtlas Z) (G : StarGlue Z) (p : Z → G.M)
    (hp : G.QuotientConditions p)
    (hface : ∀ l, ∀ x ∈ G.d l, ∃ (s : Set Z) (hs : IsOpen s), x ∈ s ∧
      RiemannAnalyticMap
        (A.liftLocalHomeomorph (Subtype.val : s → Z) hs.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
        A (fun z : s => G.f l z.val))

include hp hface in
/-- Analyticity of the actual face maps produces a covering open
neighborhood with analytic transport between ALL equal fibers. In
particular, both points may lie outside the compact gluing core. -/
theorem exists_analytic_star_quotient_neighborhood :
    ∃ s : Set Z, IsOpen s ∧ G.K ⊆ s ∧ IsLocalHomeomorphOn p s ∧ p '' s = univ ∧
      ∀ x ∈ s, ∀ y ∈ s, p x = p y → A.AnalyticFiberGerm p x y := by
  have hedge (l : G.Label) (x : Z) (hx : x ∈ G.d l) :
      ∀ᶠ z in 𝓝 x, A.AnalyticFiberGerm p z (G.f l z) := by
    obtain ⟨s, hs, hxs, ha⟩ := hface l x hx
    exact analyticFiberGerms_eventually_of_open_analytic A p s hs (G.f l) ha hxs (hp.step hx)
  let good : Set Z := {z | LocalHomeomorphismAt p z ∧
    ∀ y ∈ G.K, p z = p y → A.AnalyticFiberGerm p z y ∧ A.AnalyticFiberGerm p y z}
  have hgood (x : Z) (hx : x ∈ G.K) : good ∈ 𝓝 x := by
    have ht := hp.transfer (A.AnalyticFiberGerm p)
      (fun {_ _ _} h₁ h₂ => h₁.trans h₂)
      (fun _ _ => Eventually.of_forall (fun z => RiemannAtlas.AnalyticFiberGerm.refl A p z)) hedge hx
    exact (hp.lh hx).eventually.and ht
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
    exact hxk.1.trans hyk.2

include hp hface in
/-- The actual star quotient carries a genuine Riemann atlas making
the original ambient projection analytic on a covering open neighborhood
of the whole core. No target atlas or analytic fiber certificate is an input. -/
theorem exists_analytic_star_quotient_atlas :
    ∃ (s : Set Z) (hs : IsOpen s), G.K ⊆ s ∧ p '' s = univ ∧
      ∃ B : RiemannAtlas G.M,
        RiemannAnalyticMap
          (A.liftLocalHomeomorph (Subtype.val : s → Z)
            hs.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
          B (fun z : s => p z.val) := by
  obtain ⟨s, hs, hKs, hlh, hcover, ht⟩ :=
    exists_analytic_star_quotient_neighborhood A G p hp hface
  exact ⟨s, hs, hKs, hcover, A.descendOnOpen p s hs hlh hcover ht,
    A.descendOnOpen_projection_analytic p s hs hlh hcover ht⟩

end LowDimensionalTopology.Geometry.Surfaces
