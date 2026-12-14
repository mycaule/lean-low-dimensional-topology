/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticIdentity
public import Mathlib.Topology.Compactness.Compact

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace LowDimensionalTopology.Geometry.Surfaces
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {A : RiemannAtlas X} {B : RiemannAtlas Y} {f g : X → Y}

/-- An actual accumulation of equal values determines analytic maps on
an entire connected original surface. -/
theorem RiemannAnalyticMap.eq_of_frequentlyEq [PreconnectedSpace X] [T2Space Y]
    (hf : RiemannAnalyticMap A B f) (hg : RiemannAnalyticMap A B g)
    (x : X) (hfreq : ∃ᶠ y in 𝓝 x, y ≠ x ∧ f y = g y) : f = g := by
  have hfg : f x = g x := by
    have hc : x ∈ closure {y | f y = g y} :=
      mem_closure_iff_frequently.mpr (hfreq.mono fun _ h => h.2)
    rwa [(isClosed_eq hf.continuous hg.continuous).closure_eq] at hc
  obtain ⟨e, he, hx⟩ := A.cover x
  obtain ⟨c, hc, hfx⟩ := B.cover (f x)
  have hgx : g x ∈ c.source := hfg ▸ hfx
  have hfc := hf.2 e he c hc (e x) (riemannChartMapDomain_mem e f c x hx hfx)
  have hgc := hg.2 e he c hc (e x) (riemannChartMapDomain_mem e g c x hx hgx)
  have hevent : ∀ᶠ y in 𝓝 x, y ∈ e.source := e.open_source.mem_nhds hx
  rcases hfc.eventually_eq_or_eventually_ne hgc with heq | hne
  · apply hf.eq_of_eventuallyEq hg
    have hfe : ∀ᶠ y in 𝓝 x, f y ∈ c.source :=
      hf.continuous.continuousAt.eventually (c.open_source.mem_nhds hfx)
    have hge : ∀ᶠ y in 𝓝 x, g y ∈ c.source :=
      hg.continuous.continuousAt.eventually (c.open_source.mem_nhds hgx)
    filter_upwards [hevent, hfe, hge, (e.continuousAt hx).eventually heq] with y hy hfy hgy hyc
    apply c.injOn hfy hgy
    simpa only [riemannChartMap, Function.comp_apply, e.left_inv hy] using hyc
  · have hne' : ∀ᶠ z in 𝓝 (e x), z ≠ e x →
        riemannChartMap e f c z ≠ riemannChartMap e g c z := by
      simpa only [eventually_nhdsWithin_iff, mem_compl_iff, mem_singleton_iff] using hne
    obtain ⟨y, ⟨hyx, hye⟩, hy, hyne⟩ :=
      (hfreq.and_eventually (hevent.and ((e.continuousAt hx).eventually hne'))).exists
    have hey : e y ≠ e x := fun h => hyx (e.injOn hy hx h)
    apply False.elim (hyne hey ?_)
    simp only [riemannChartMap, Function.comp_apply, e.left_inv hy, hye]

/-- Equality on an infinite subset of a compact set determines the
entire analytic map, retaining the source and target atlases. -/
theorem RiemannAnalyticMap.eq_of_eqOn_infinite_compact [PreconnectedSpace X] [T2Space Y]
    (hf : RiemannAnalyticMap A B f) (hg : RiemannAnalyticMap A B g)
    {K : Set X} (hK : IsCompact K) (hinf : K.Infinite) (heq : EqOn f g K) : f = g := by
  obtain ⟨x, _hx, ha⟩ := hinf.exists_accPt_of_subset_isCompact hK (Subset.rfl)
  exact hf.eq_of_frequentlyEq hg x ((accPt_iff_frequently.mp ha).mono
    fun y h => ⟨h.1, heq h.2⟩)

end LowDimensionalTopology.Geometry.Surfaces
