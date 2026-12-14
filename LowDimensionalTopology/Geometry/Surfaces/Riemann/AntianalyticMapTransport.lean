module
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.Covering
public import LowDimensionalTopology.External.LiZhongQC.Ch09.S31_FiniteType

/-! Antiholomorphic coordinate expressions in the specified original atlases
are preserved by analytic changes of surface and by restriction to open sets. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Complex
open scoped ComplexConjugate
namespace LowDimensionalTopology.Geometry.Surfaces

/-- Antiholomorphicity is checked in every actual pair of original charts. -/
def RiemannAntianalyticMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (A : RiemannAtlas X) (B : RiemannAtlas Y) (f : X → Y) : Prop :=
  Continuous f ∧ ∀ e ∈ A.charts, ∀ g ∈ B.charts,
    DifferentiableOn ℂ (fun z => conj (riemannChartMap e f g z)) (riemannChartMapDomain e f g)

/-- A genuine analytic map may be composed before an antiholomorphic map. -/
theorem RiemannAntianalyticMap.comp_analytic
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : RiemannAtlas X} {B : RiemannAtlas Y} {C : RiemannAtlas Z}
    {f : X → Y} {g : Y → Z} (hg : RiemannAntianalyticMap B C g)
    (hf : RiemannAnalyticMap A B f) : RiemannAntianalyticMap A C (g ∘ f) := by
  refine ⟨hg.1.comp hf.1, ?_⟩
  intro e he h hh z hz
  let x := e.symm z
  obtain ⟨k, hk, hy⟩ := B.cover (f x)
  have hfc : DifferentiableAt ℂ (riemannChartMap e f k) z :=
    (hf.2 e he k hk z ⟨hz.1, hy⟩).differentiableAt
  have hdom : k (f x) ∈ riemannChartMapDomain k g h :=
    riemannChartMapDomain_mem k g h (f x) hy hz.2
  have hgc : DifferentiableAt ℂ (fun t => conj (riemannChartMap k g h t)) (k (f x)) :=
    (hg.2 k hk h hh).differentiableAt ((riemannChartMapDomain_isOpen k g h hg.1).mem_nhds hdom)
  have hc := hgc.comp z hfc
  have hev : ∀ᶠ t in 𝓝 z, f (e.symm t) ∈ k.source := by
    have ht : Tendsto (f ∘ e.symm) (𝓝 z) (𝓝 (f x)) :=
      hf.1.continuousAt.comp (e.continuousAt_symm hz.1)
    exact ht.eventually (k.open_source.mem_nhds hy)
  apply (hc.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hev] with t ht
  change conj (h (g (f (e.symm t)))) = conj (h (g (k.symm (k (f (e.symm t))))))
  rw [k.left_inv ht]

/-- A genuine analytic map may be composed after an antiholomorphic map. -/
theorem RiemannAnalyticMap.comp_antianalytic
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : RiemannAtlas X} {B : RiemannAtlas Y} {C : RiemannAtlas Z}
    {f : X → Y} {g : Y → Z} (hg : RiemannAnalyticMap B C g)
    (hf : RiemannAntianalyticMap A B f) : RiemannAntianalyticMap A C (g ∘ f) := by
  refine ⟨hg.1.comp hf.1, ?_⟩
  intro e he h hh z hz
  let x := e.symm z
  obtain ⟨k, hk, hy⟩ := B.cover (f x)
  have hdom : z ∈ riemannChartMapDomain e f k := ⟨hz.1, hy⟩
  have hfc : DifferentiableAt ℂ (fun t => conj (riemannChartMap e f k t)) z :=
    (hf.2 e he k hk).differentiableAt ((riemannChartMapDomain_isOpen e f k hf.1).mem_nhds hdom)
  have hgc : DifferentiableAt ℂ (riemannChartMap k g h) (k (f x)) :=
    (hg.2 k hk h hh (k (f x)) (riemannChartMapDomain_mem k g h (f x) hy hz.2)).differentiableAt
  have hconj : DifferentiableAt ℂ (fun t => conj (riemannChartMap k g h (conj t)))
      (conj (k (f x))) := by
    simpa only [Function.comp_def] using hgc.conj_conj
  have hc := hconj.comp z hfc
  have hev : ∀ᶠ t in 𝓝 z, f (e.symm t) ∈ k.source := by
    have ht : Tendsto (f ∘ e.symm) (𝓝 z) (𝓝 (f x)) :=
      hf.1.continuousAt.comp (e.continuousAt_symm hz.1)
    exact ht.eventually (k.open_source.mem_nhds hy)
  apply (hc.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hev] with t ht
  simp only [Function.comp_apply, starRingEnd_self_apply]
  change conj (h (g (f (e.symm t)))) = conj (h (g (k.symm (k (f (e.symm t))))))
  rw [k.left_inv ht]

/-- Conjugation transports an actual antiholomorphic whole-surface map
through an analytic homeomorphism in the target's prescribed atlas. -/
theorem RiemannAntianalyticMap.conjugate
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : RiemannAtlas X} {B : RiemannAtlas Y}
    (e : X ≃ₜ Y) (he : RiemannAnalyticMap A B e)
    {J : X → X} (hJ : RiemannAntianalyticMap A A J) :
    RiemannAntianalyticMap B B (e ∘ J ∘ e.symm) :=
  he.comp_antianalytic (hJ.comp_analytic (riemannAnalyticMap_homeomorph_symm e he))

/-- All-chart antiholomorphicity specializes to the existing external
anticonformal-involution predicate, without replacing its chosen charts. -/
theorem RiemannAntianalyticMap.isAnticonformalInvolution
    {X : Type*} [TopologicalSpace X] {A : RiemannAtlas X}
    (J : X ≃ₜ X) (hJ : RiemannAntianalyticMap A A J)
    (hinv : ∀ x, J (J x) = x) :
    @LiZhongQC.IsAnticonformalInvolution X inferInstance A.toChartedSpace J := by
  let := A.toChartedSpace
  refine ⟨hinv, ?_⟩
  intro x
  exact hJ.2 (chartAt ℂ x) (chart_mem_atlas ℂ x)
    (chartAt ℂ (J x)) (chart_mem_atlas ℂ (J x))

/-- Actual commuting local-homeomorphic projections retain antiholomorphicity
in their literal lifted atlases, including the original open-subset atlases. -/
theorem RiemannAntianalyticMap.liftLocalHomeomorph
    {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y']
    {A : RiemannAtlas X} {B : RiemannAtlas Y}
    (p : X' → X) (q : Y' → Y) (hp : IsLocalHomeomorph p) (hq : IsLocalHomeomorph q)
    (F : X → Y) (f : X' → Y') (hF : RiemannAntianalyticMap A B F)
    (hf : Continuous f) (hcomm : ∀ x, q (f x) = F (p x)) :
    RiemannAntianalyticMap (A.liftLocalHomeomorph p hp) (B.liftLocalHomeomorph q hq) f := by
  refine ⟨hf, ?_⟩
  intro e he g hg
  obtain ⟨l₁, hl₁, b₁, hb₁, rfl⟩ := he
  obtain ⟨l₂, hl₂, b₂, hb₂, rfl⟩ := hg
  have hsub : riemannChartMapDomain (l₁.trans b₁) f (l₂.trans b₂) ⊆
      riemannChartMapDomain b₁ F b₂ := by
    intro z hz
    refine ⟨hz.1.1, ?_⟩
    change F (b₁.symm z) ∈ b₂.source
    rw [← coveringLiftedChart_project_symm p l₁ hl₁ b₁ z hz.1, ← hcomm, hl₂]
    exact hz.2.2
  apply DifferentiableOn.congr ((hF.2 b₁ hb₁ b₂ hb₂).mono hsub)
  intro z hz
  change conj (b₂ (l₂ (f ((l₁.trans b₁).symm z)))) = conj (b₂ (F (b₁.symm z)))
  rw [← hl₂, hcomm, coveringLiftedChart_project_symm p l₁ hl₁ b₁ z hz.1]

end LowDimensionalTopology.Geometry.Surfaces
