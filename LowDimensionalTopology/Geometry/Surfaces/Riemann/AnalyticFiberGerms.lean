/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticAtlasDescent

/-! Composition and neighborhood production of actual analytic fiber
transports, used to descend seam atlases from original ambient models. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace LowDimensionalTopology.Geometry.Surfaces
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X]
    (A : RiemannAtlas X) (p : X → Y)

/-- The original identity supplies a genuine analytic fiber germ. -/
theorem RiemannAtlas.AnalyticFiberGerm.refl (x : X) : A.AnalyticFiberGerm p x x := by
  refine ⟨id, rfl, continuousAt_id, Eventually.of_forall (fun _ => rfl), ?_⟩
  intro b hb hxb c hc hxc
  exact (RiemannAnalyticMap.id A).2 b hb c hc (b x)
    (riemannChartMapDomain_mem b id c x hxb hxc)

variable {A p}
/-- Analytic local fiber transports compose in the same original atlas. -/
theorem RiemannAtlas.AnalyticFiberGerm.trans {x y z : X}
    (hxy : A.AnalyticFiberGerm p x y) (hyz : A.AnalyticFiberGerm p y z) :
    A.AnalyticFiberGerm p x z := by
  obtain ⟨F, hFx, hFc, hFp, hFa⟩ := hxy
  obtain ⟨G, hGy, hGc, hGp, hGa⟩ := hyz
  have hGc' : ContinuousAt G (F x) := hFx.symm ▸ hGc
  refine ⟨G ∘ F, by simp only [Function.comp_apply, hFx, hGy], hGc'.comp hFc, ?_, ?_⟩
  · have hp' : ∀ᶠ w in 𝓝 (F x), p (G w) = p w := hFx.symm ▸ hGp
    filter_upwards [hFp, hFc.eventually hp'] with w hw hgw
    exact hgw.trans hw
  · intro b hb hxb d hd hzd
    obtain ⟨c, hc, hyc⟩ := A.cover y
    have hF := hFa b hb hxb c hc hyc
    have hG := hGa c hc hyc d hd hzd
    have hpoint : riemannChartMap b F c (b x) = c y := by
      simp only [riemannChartMap, Function.comp_apply, b.left_inv hxb, hFx]
    have ha : AnalyticAt ℂ (riemannChartMap c G d ∘ riemannChartMap b F c) (b x) :=
      (hpoint.symm ▸ hG).comp hF
    apply ha.congr
    have hnear : ∀ᶠ w in 𝓝 (b x), F (b.symm w) ∈ c.source := by
      have hFc' : ContinuousAt F (b.symm (b x)) := by
        simpa only [b.left_inv hxb] using hFc
      have hcont : ContinuousAt (F ∘ b.symm) (b x) :=
        hFc'.comp (b.continuousAt_symm (b.map_source hxb))
      have hmem : F (b.symm (b x)) ∈ c.source := by rw [b.left_inv hxb, hFx]; exact hyc
      exact hcont.eventually (c.open_source.mem_nhds hmem)
    filter_upwards [hnear] with w hw
    change d (G (c.symm (c (F (b.symm w))))) = d (G (F (b.symm w)))
    rw [c.left_inv hw]

variable (A p)
/-- An actual analytic map on an open set, preserving the projection
near a point, supplies analytic fiber germs throughout a neighborhood. -/
theorem analyticFiberGerms_eventually_of_open_analytic
    (s : Set X) (hs : IsOpen s) (F : X → X)
    (ha : RiemannAnalyticMap
      (A.liftLocalHomeomorph (Subtype.val : s → X) hs.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      A (fun z : s => F z.val)) {x : X} (hx : x ∈ s)
    (hp : (fun z => p (F z)) =ᶠ[𝓝 x] p) :
    ∀ᶠ z in 𝓝 x, A.AnalyticFiberGerm p z (F z) := by
  have hopen : IsOpen {z : X | (fun w => p (F w)) =ᶠ[𝓝 z] p} :=
    isOpen_setOfPred_eventually_nhds
  filter_upwards [hs.mem_nhds hx, hopen.mem_nhds hp] with z hz hpz
  have hcont : ContinuousAt F z :=
    (continuousOn_iff_continuous_domRestrict.mpr ha.continuous z hz).continuousAt (hs.mem_nhds hz)
  refine ⟨F, rfl, hcont, hpz, ?_⟩
  intro b hb hzb c hc hFc
  exact RiemannAnalyticMap.analyticAt_of_open_restriction A A s hs F ha z hz b hb hzb c hc hFc

end LowDimensionalTopology.Geometry.Surfaces
