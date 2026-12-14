/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Covering.DiscUniversalDeck
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.RiemannManifoldEquivalences

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Manifold ContDiff Topology
namespace LowDimensionalTopology.Geometry.Surfaces

/-- Pointwise source descent through a genuine analytic local homeomorphism.
The covering map need not be globally surjective. -/
theorem RiemannAnalyticMap.mdifferentiableAt_of_comp_localHomeomorph
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : RiemannAtlas X} {B : RiemannAtlas Y} {C : RiemannAtlas Z}
    {p : X → Y} {f : Y → Z} (hp : RiemannAnalyticMap A B p)
    (hpl : IsLocalHomeomorph p) (hf : Continuous f)
    (ha : RiemannAnalyticMap A C (f ∘ p)) (x : X) :
    let := B.toChartedSpace
    let := C.toChartedSpace
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (p x) := by
  let := B.toChartedSpace
  let := C.toChartedSpace
  obtain ⟨e, he, hx⟩ := A.cover x
  let g := chartAt ℂ (p x)
  have hg : g ∈ B.charts := chart_mem_atlas ℂ (p x)
  have hy : p x ∈ g.source := mem_chart_source ℂ (p x)
  let b := chartAt ℂ (f (p x))
  have hb : b ∈ C.charts := chart_mem_atlas ℂ (f (p x))
  have hz : f (p x) ∈ b.source := mem_chart_source ℂ (f (p x))
  obtain ⟨l, hlx, hl⟩ := hpl x
  let P := e.symm.trans (l.trans g)
  have hsub : P.source ⊆ riemannChartMapDomain e p g := by
    intro w hw
    change w ∈ e.target ∧ e.symm w ∈ l.source ∧ l (e.symm w) ∈ g.source at hw
    refine ⟨hw.1, ?_⟩
    change p (e.symm w) ∈ g.source
    rw [hl]
    exact hw.2.2
  have hP : AnalyticOnNhd ℂ P P.source := by
    apply AnalyticOnNhd.congr P.open_source ((hp.2 e he g hg).mono hsub)
    intro w _hw
    change g (p (e.symm w)) = g (l (e.symm w))
    rw [hl]
  have hPs : e x ∈ P.source := by
    change e x ∈ e.target ∧ e.symm (e x) ∈ l.source ∧ l (e.symm (e x)) ∈ g.source
    rw [e.left_inv hx, ← hl]
    exact ⟨e.map_source hx, hlx, hy⟩
  have hPv : P (e x) = g (p x) := by
    change g (l (e.symm (e x))) = g (p x)
    rw [e.left_inv hx, ← hl]
  have hPt : g (p x) ∈ P.target := hPv ▸ P.map_source hPs
  have hPi : P.symm (g (p x)) = e x := by rw [← hPv, P.left_inv hPs]
  have hi : AnalyticAt ℂ P.symm (g (p x)) := openPartialHomeomorph_analytic_inverse P hP _ hPt
  have hforward : AnalyticAt ℂ (riemannChartMap e (f ∘ p) b) (e x) :=
    ha.2 e he b hb (e x) (riemannChartMapDomain_mem e (f ∘ p) b x hx hz)
  have hcompose : AnalyticAt ℂ (riemannChartMap e (f ∘ p) b ∘ P.symm) (g (p x)) := by
    apply AnalyticAt.comp (f := P.symm) (x := g (p x)) ?_ hi
    rwa [hPi]
  have hresult : AnalyticAt ℂ (riemannChartMap g f b) (g (p x)) := by
    apply hcompose.congr
    filter_upwards [P.open_target.mem_nhds hPt] with w hw
    have hsource := P.map_target hw
    change P.symm w ∈ e.target ∧ e.symm (P.symm w) ∈ l.source ∧
      l (e.symm (P.symm w)) ∈ g.source at hsource
    have hEq := congrArg g.symm (P.right_inv hw)
    change g.symm (g (l (e.symm (P.symm w)))) = g.symm w at hEq
    rw [← hl] at hEq
    rw [g.left_inv (by rw [hl]; exact hsource.2.2)] at hEq
    change b (f (p (e.symm (P.symm w)))) = b (f (g.symm w))
    rw [hEq]
  rw [mdifferentiableAt_iff]
  refine ⟨hf.continuousAt, ?_⟩
  simpa [writtenInExtChartAt, extChartAt, riemannChartMap, g, b] using
    hresult.differentiableAt.differentiableWithinAt

end LowDimensionalTopology.Geometry.Surfaces
