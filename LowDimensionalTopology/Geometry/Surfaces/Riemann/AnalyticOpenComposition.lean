/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticAtlasDescent

/-! Analytic composition with a map defined analytically only on an
original open neighborhood. No global analytic extension is required. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace LowDimensionalTopology.Geometry.Surfaces
universe u v w

/-- Local composition retains the original source and target charts,
while the middle map is assumed analytic only on its actual open domain. -/
theorem analyticAt_comp_open_restriction
    {W : Type u} {X : Type v} {Y : Type w}
    [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
    (A : RiemannAtlas W) (B : RiemannAtlas X) (C : RiemannAtlas Y)
    (f : W → X) (hf : RiemannAnalyticMap A B f)
    (s : Set X) (hs : IsOpen s) (F : X → Y)
    (hF : RiemannAnalyticMap
      (B.liftLocalHomeomorph (Subtype.val : s → X)
        hs.isOpenEmbedding_subtypeVal.isLocalHomeomorph) C (fun z : s => F z.val))
    (x : W) (hx : f x ∈ s)
    (a : OpenPartialHomeomorph W ℂ) (ha : a ∈ A.charts) (hxa : x ∈ a.source)
    (c : OpenPartialHomeomorph Y ℂ) (hc : c ∈ C.charts) (hyc : F (f x) ∈ c.source) :
    AnalyticAt ℂ (riemannChartMap a (F ∘ f) c) (a x) := by
  obtain ⟨b, hb, hxb⟩ := B.cover (f x)
  have hfa := hf.2 a ha b hb (a x) (riemannChartMapDomain_mem a f b x hxa hxb)
  have hFa := RiemannAnalyticMap.analyticAt_of_open_restriction B C s hs F hF
    (f x) hx b hb hxb c hc hyc
  have hv : riemannChartMap a f b (a x) = b (f x) := by
    simp only [riemannChartMap, Function.comp_apply, a.left_inv hxa]
  have hh : AnalyticAt ℂ (riemannChartMap b F c ∘ riemannChartMap a f b) (a x) :=
    (hv.symm ▸ hFa).comp hfa
  apply hh.congr
  have hnear : ∀ᶠ z in 𝓝 (a x), f (a.symm z) ∈ b.source := by
    have hf' : ContinuousAt f (a.symm (a x)) := hf.continuous.continuousAt
    have hm : f (a.symm (a x)) ∈ b.source := by rwa [a.left_inv hxa]
    exact (hf'.comp (a.continuousAt_symm (a.map_source hxa))).eventually (b.open_source.mem_nhds hm)
  filter_upwards [hnear] with z hz
  change c (F (b.symm (b (f (a.symm z))))) = c (F (f (a.symm z)))
  rw [b.left_inv hz]

end LowDimensionalTopology.Geometry.Surfaces
