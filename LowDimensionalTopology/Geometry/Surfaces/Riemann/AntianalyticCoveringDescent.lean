module
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AntianalyticMapTransport

/-! Antiholomorphicity descends through actual analytic local covering
charts in the specified atlases. No derivative or local inverse certificate
is assumed: the genuine chart homeomorphism supplies its analytic inverse. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ComplexConjugate
namespace LowDimensionalTopology.Geometry.Surfaces

/-- Antiholomorphicity of the actual composite descends through a
surjective analytic local homeomorphism in the unchanged original atlases. -/
theorem RiemannAntianalyticMap.of_comp_surjective_localHomeomorph
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : RiemannAtlas X} {B : RiemannAtlas Y} {C : RiemannAtlas Z}
    {p : X → Y} {f : Y → Z} (hp : RiemannAnalyticMap A B p)
    (hpl : IsLocalHomeomorph p) (hps : Function.Surjective p) (hf : Continuous f)
    (ha : RiemannAntianalyticMap A C (f ∘ p)) : RiemannAntianalyticMap B C f := by
  refine ⟨hf, ?_⟩
  intro g hg b hb z hz
  obtain ⟨x, hpx⟩ := hps (g.symm z)
  obtain ⟨e, he, hx⟩ := A.cover x
  have hy : p x ∈ g.source := by rw [hpx]; exact g.map_target hz.1
  have hz' : f (p x) ∈ b.source := by rw [hpx]; exact hz.2
  have hgz : g (p x) = z := by rw [hpx, g.right_inv hz.1]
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
  have hforward : DifferentiableAt ℂ (fun w => conj (riemannChartMap e (f ∘ p) b w)) (e x) :=
    (ha.2 e he b hb).differentiableAt
      ((riemannChartMapDomain_isOpen e (f ∘ p) b ha.1).mem_nhds
        (riemannChartMapDomain_mem e (f ∘ p) b x hx hz'))
  have hcompose : DifferentiableAt ℂ
      ((fun w => conj (riemannChartMap e (f ∘ p) b w)) ∘ P.symm) (g (p x)) := by
    apply DifferentiableAt.comp (x := g (p x)) ?_ hi.differentiableAt
    rwa [hPi]
  rw [← hgz]
  apply DifferentiableAt.differentiableWithinAt
  apply hcompose.congr_of_eventuallyEq
  filter_upwards [P.open_target.mem_nhds hPt] with w hw
  have hsource := P.map_target hw
  change P.symm w ∈ e.target ∧ e.symm (P.symm w) ∈ l.source ∧
    l (e.symm (P.symm w)) ∈ g.source at hsource
  have hEq := congrArg g.symm (P.right_inv hw)
  change g.symm (g (l (e.symm (P.symm w)))) = g.symm w at hEq
  rw [← hl] at hEq
  rw [g.left_inv (by rw [hl]; exact hsource.2.2)] at hEq
  change conj (b (f (g.symm w))) = conj (b (f (p (e.symm (P.symm w)))))
  rw [hEq]

/-- An actual commuting analytic covering square transports a genuine
antiholomorphic map upstairs to the original map downstairs. -/
theorem RiemannAntianalyticMap.descend_cover_square
    {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y']
    {A : RiemannAtlas X} {B : RiemannAtlas Y}
    {A' : RiemannAtlas X'} {B' : RiemannAtlas Y'}
    (p : X' → X) (q : Y' → Y)
    (hp : RiemannAnalyticMap A' A p) (hpl : IsLocalHomeomorph p) (hps : Function.Surjective p)
    (hq : RiemannAnalyticMap B' B q) (F : X' → Y') (f : X → Y)
    (hF : RiemannAntianalyticMap A' B' F) (hf : Continuous f)
    (hcomm : ∀ x, q (F x) = f (p x)) : RiemannAntianalyticMap A B f := by
  apply RiemannAntianalyticMap.of_comp_surjective_localHomeomorph hp hpl hps hf
  have h := hq.comp_antianalytic hF
  have he : q ∘ F = f ∘ p := funext hcomm
  rwa [he] at h

end LowDimensionalTopology.Geometry.Surfaces
