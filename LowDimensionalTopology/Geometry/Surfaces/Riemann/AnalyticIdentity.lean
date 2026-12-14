module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.Atlas

/-!
# Identity of analytic maps on a connected Riemann surface

Analytic continuation in the original complex charts makes the set of points
with equal map germs both open and closed. A nonempty open set therefore
determines an analytic map on the whole connected source.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Surfaces

open Set Filter
open scoped Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {A : RiemannAtlas X} {B : RiemannAtlas Y} {f g : X → Y}

/-- Equal germs of two analytic maps form a closed set when the target is Hausdorff. -/
theorem RiemannAnalyticMap.isClosed_setOf_eventuallyEq [T2Space Y]
    (hf : RiemannAnalyticMap A B f) (hg : RiemannAnalyticMap A B g) :
    IsClosed {x : X | f =ᶠ[𝓝 x] g} := by
  let S : Set X := {x | f =ᶠ[𝓝 x] g}
  apply isClosed_of_closure_subset
  intro x hx
  have hS : S ⊆ {x | f x = g x} := fun _ h => h.eq_of_nhds
  have hfg : f x = g x :=
    closure_minimal hS (isClosed_eq hf.continuous hg.continuous) hx
  obtain ⟨e, he, hxₑ⟩ := A.cover x
  obtain ⟨c, hc, hfx⟩ := B.cover (f x)
  have hgx : g x ∈ c.source := hfg ▸ hfx
  have hfdom : e x ∈ riemannChartMapDomain e f c := by
    exact ⟨e.map_source hxₑ, by simpa only [mem_preimage, e.left_inv hxₑ] using hfx⟩
  have hgdom : e x ∈ riemannChartMapDomain e g c := by
    exact ⟨e.map_source hxₑ, by simpa only [mem_preimage, e.left_inv hxₑ] using hgx⟩
  have hfcoord := hf.2 e he c hc (e x) hfdom
  have hgcoord := hg.2 e he c hc (e x) hgdom
  have hevent : ∀ᶠ y in 𝓝 x, y ∈ e.source := e.open_source.mem_nhds hxₑ
  rcases hfcoord.eventually_eq_or_eventually_ne hgcoord with heq | hne
  · have hfevent : ∀ᶠ y in 𝓝 x, f y ∈ c.source :=
      hf.continuous.continuousAt.eventually (c.open_source.mem_nhds hfx)
    have hgevent : ∀ᶠ y in 𝓝 x, g y ∈ c.source :=
      hg.continuous.continuousAt.eventually (c.open_source.mem_nhds hgx)
    filter_upwards [hevent, hfevent, hgevent, (e.continuousAt hxₑ).eventually heq]
      with y hy hfy hgy hcoord
    apply c.injOn hfy hgy
    simpa only [riemannChartMap, Function.comp_apply, e.left_inv hy] using hcoord
  · by_cases hxS : x ∈ S
    · exact hxS
    · have hne' : ∀ᶠ z in 𝓝 (e x), z ≠ e x →
          riemannChartMap e f c z ≠ riemannChartMap e g c z := by
        simpa only [eventually_nhdsWithin_iff, mem_compl_iff, mem_singleton_iff] using hne
      have hneq : ∀ᶠ y in 𝓝 x, y ∈ S → f y ≠ g y := by
        filter_upwards [hevent, (e.continuousAt hxₑ).eventually hne'] with y hy hcoord hyS
        have hyx : y ≠ x := fun hyx => hxS (hyx ▸ hyS)
        have heyx : e y ≠ e x := fun heyx => hyx (e.injOn hy hxₑ heyx)
        intro hyfg
        apply hcoord heyx
        simp only [riemannChartMap, Function.comp_apply, e.left_inv hy, hyfg]
      have hfreq : ∃ᶠ y in 𝓝 x, y ∈ S := mem_closure_iff_frequently.mp hx
      obtain ⟨y, hy, hyne⟩ := (hfreq.and_eventually hneq).exists
      exact (hyne hy hy.eq_of_nhds).elim

/-- On a connected source, equality in one actual neighbourhood determines an analytic map. -/
theorem RiemannAnalyticMap.eq_of_eventuallyEq [PreconnectedSpace X] [T2Space Y]
    (hf : RiemannAnalyticMap A B f) (hg : RiemannAnalyticMap A B g)
    {x : X} (hfg : f =ᶠ[𝓝 x] g) : f = g := by
  have hclopen : IsClopen {x : X | f =ᶠ[𝓝 x] g} :=
    ⟨hf.isClosed_setOf_eventuallyEq hg, isOpen_setOfPred_eventually_nhds⟩
  have hall := hclopen.eq_univ ⟨x, hfg⟩
  funext y
  have hy : y ∈ {x : X | f =ᶠ[𝓝 x] g} := hall ▸ mem_univ y
  exact hy.eq_of_nhds

/-- Two analytic maps agreeing on a nonempty open subset agree on the entire connected source. -/
theorem RiemannAnalyticMap.eq_of_eqOn_open [PreconnectedSpace X] [T2Space Y]
    (hf : RiemannAnalyticMap A B f) (hg : RiemannAnalyticMap A B g)
    {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) (hfg : EqOn f g U) : f = g := by
  obtain ⟨x, hx⟩ := hne
  exact hf.eq_of_eventuallyEq hg (hfg.eventuallyEq_of_mem (hU.mem_nhds hx))

end LowDimensionalTopology.Geometry.Surfaces
