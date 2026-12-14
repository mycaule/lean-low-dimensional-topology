/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.HolomorphicCovering
public import LowDimensionalTopology.Geometry.Surfaces.Covering.DiscUniversalDeck

/-! Constructing the actual target atlas from a surjective local
homeomorphism and genuine analytic changes between its fibers. Only
local germs are required; no group action or existing target atlas is
assumed. This is applicable to a disjoint family of actual quotient
patches, once their geometric overlap changes have been proved. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace LowDimensionalTopology.Geometry.Surfaces

universe u v w
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Actual local analytic transports between points of the same fiber.
The map need only be defined analytically near the specified source point;
its equality over the base is also a genuine neighborhood equality. -/
def RiemannAtlas.AnalyticFiberGerm (A : RiemannAtlas X) (p : X → Y) (x y : X) : Prop :=
  ∃ F : X → X, F x = y ∧ ContinuousAt F x ∧
    (∀ᶠ z in 𝓝 x, p (F z) = p z) ∧
    ∀ b ∈ A.charts, x ∈ b.source → ∀ c ∈ A.charts, y ∈ c.source →
      AnalyticAt ℂ (riemannChartMap b F c) (b x)

/-- Every actual fiber admits analytic transport germs in the source atlas. -/
def RiemannAtlas.HasAnalyticFiberGerms (A : RiemannAtlas X) (p : X → Y) : Prop :=
  ∀ x y, p x = p y → A.AnalyticFiberGerm p x y

/-- Original source coordinates following actual inverse sheets. -/
def analyticDescentCharts (A : RiemannAtlas X) (p : X → Y) :
    Set (OpenPartialHomeomorph Y ℂ) :=
  {e | ∃ l : OpenPartialHomeomorph X Y, p = l ∧
    ∃ b ∈ A.charts, e = l.symm.trans b}

theorem analyticDescentCharts_cover (A : RiemannAtlas X) (p : X → Y)
    (hp : IsLocalHomeomorph p) (hs : Function.Surjective p) (y : Y) :
    ∃ e ∈ analyticDescentCharts A p, y ∈ e.source := by
  obtain ⟨x, rfl⟩ := hs y
  obtain ⟨l, hxl, hl⟩ := hp x
  obtain ⟨b, hb, hxb⟩ := A.cover x
  refine ⟨l.symm.trans b, ⟨l, hl, b, hb, rfl⟩, ?_, ?_⟩
  · rw [hl]
    exact l.map_source hxl
  · change l.symm (p x) ∈ b.source
    rw [hl, l.left_inv hxl]
    exact hxb

/-- Actual fiber changes identify the two inverse sheets near their
overlap point, so the resulting coordinate transition is analytic. -/
theorem analyticInverseSheets_compatible (A : RiemannAtlas X) (p : X → Y)
    (l₁ l₂ : OpenPartialHomeomorph X Y) (hl₁ : p = l₁) (hl₂ : p = l₂)
    (b₁ : OpenPartialHomeomorph X ℂ) (hb₁ : b₁ ∈ A.charts)
    (b₂ : OpenPartialHomeomorph X ℂ) (hb₂ : b₂ ∈ A.charts)
    (ht : ∀ x ∈ l₁.source, ∀ y ∈ l₂.source, p x = p y → A.AnalyticFiberGerm p x y) :
    AnalyticOnNhd ℂ ((l₁.symm.trans b₁).symm.trans (l₂.symm.trans b₂))
      ((l₁.symm.trans b₁).symm.trans (l₂.symm.trans b₂)).source := by
  intro z hz
  let x := b₁.symm z
  let y := l₂.symm (l₁ x)
  have hpy : p y = p x := by
    calc
      p y = l₂ y := congrFun hl₂ y
      _ = l₁ x := l₂.right_inv hz.2.1
      _ = p x := (congrFun hl₁ x).symm
  obtain ⟨F, hFx, hFc, hFp, hFa⟩ := ht x hz.1.2 y (l₂.map_target hz.2.1) hpy.symm
  have hx : x ∈ b₁.source := b₁.map_target hz.1.1
  have hy : y ∈ b₂.source := hz.2.2
  have han : AnalyticAt ℂ (riemannChartMap b₁ F b₂) z := by
    have hh := hFa b₁ hb₁ hx b₂ hb₂ hy
    simpa only [x, b₁.right_inv hz.1.1] using hh
  have hnear : ∀ᶠ w in 𝓝 z, F (b₁.symm w) ∈ l₂.source := by
    have hy' : F (b₁.symm z) ∈ l₂.source := by
      change F x ∈ l₂.source
      rw [hFx]
      exact l₂.map_target hz.2.1
    exact (hFc.comp (b₁.continuousAt_symm hz.1.1)).eventually
      (l₂.open_source.mem_nhds hy')
  have hpeq : ∀ᶠ w in 𝓝 z, p (F (b₁.symm w)) = p (b₁.symm w) :=
    (b₁.continuousAt_symm hz.1.1).tendsto.eventually hFp
  apply han.congr
  filter_upwards [hnear, hpeq] with w hw hwp
  have hsheet : l₂ (F (b₁.symm w)) = l₁ (b₁.symm w) :=
    (congrFun hl₂ _).symm.trans (hwp.trans (congrFun hl₁ _))
  change b₂ (F (b₁.symm w)) = b₂ (l₂.symm (l₁ (b₁.symm w)))
  rw [← hsheet, l₂.left_inv hw]

/-- Compatibility of all genuine inverse-sheet charts. -/
theorem analyticDescentCharts_compatible (A : RiemannAtlas X) (p : X → Y)
    (ht : A.HasAnalyticFiberGerms p)
    (e : OpenPartialHomeomorph Y ℂ) (he : e ∈ analyticDescentCharts A p)
    (f : OpenPartialHomeomorph Y ℂ) (hf : f ∈ analyticDescentCharts A p) :
    AnalyticOnNhd ℂ (e.symm.trans f) (e.symm.trans f).source := by
  obtain ⟨l₁, hl₁, b₁, hb₁, rfl⟩ := he
  obtain ⟨l₂, hl₂, b₂, hb₂, rfl⟩ := hf
  exact analyticInverseSheets_compatible A p l₁ l₂ hl₁ hl₂ b₁ hb₁ b₂ hb₂
    (fun x _hx y _hy hxy => ht x y hxy)

/-- The target complex atlas is constructed on its original topology,
using genuine local sheets and actual analytic fiber changes. -/
def RiemannAtlas.descendLocalHomeomorph (A : RiemannAtlas X) (p : X → Y)
    (hp : IsLocalHomeomorph p) (hs : Function.Surjective p)
    (ht : A.HasAnalyticFiberGerms p) : RiemannAtlas Y where
  charts := analyticDescentCharts A p
  cover := analyticDescentCharts_cover A p hp hs
  compatible := analyticDescentCharts_compatible A p ht

/-- The original projection is analytic in the atlas just constructed;
the source atlas has not been replaced by a pullback atlas. -/
theorem RiemannAtlas.descendLocalHomeomorph_projection_analytic
    (A : RiemannAtlas X) (p : X → Y)
    (hp : IsLocalHomeomorph p) (hs : Function.Surjective p)
    (ht : A.HasAnalyticFiberGerms p) :
    RiemannAnalyticMap A (A.descendLocalHomeomorph p hp hs ht) p := by
  apply (riemannAnalyticMap_iff_locally A (A.descendLocalHomeomorph p hp hs ht) p).mpr
  refine ⟨hp.continuous, ?_⟩
  intro x
  obtain ⟨l, hxl, hl⟩ := hp x
  obtain ⟨b, hb, hxb⟩ := A.cover x
  have hxq : p x ∈ (l.symm.trans b).source := by
    refine ⟨?_, ?_⟩
    · rw [hl]
      exact l.map_source hxl
    · change l.symm (p x) ∈ b.source
      rw [hl, l.left_inv hxl]
      exact hxb
  refine ⟨b, hb, hxb, l.symm.trans b, ⟨l, hl, b, hb, rfl⟩, hxq, ?_⟩
  have hls : l.source ∈ 𝓝 (b.symm (b x)) := by
    rw [b.left_inv hxb]
    exact l.open_source.mem_nhds hxl
  have hsource : {w : ℂ | b.symm w ∈ l.source} ∈ 𝓝 (b x) :=
    (b.continuousAt_symm (b.map_source hxb)).eventually hls
  have hnear : ∀ᶠ w in 𝓝 (b x), w ∈ b.target ∧ b.symm w ∈ l.source :=
    inter_mem (b.open_target.mem_nhds (b.map_source hxb)) hsource
  apply analyticAt_id.congr
  filter_upwards [hnear] with w hw
  change w = b (l.symm (p (b.symm w)))
  rw [hl, l.left_inv hw.2, b.right_inv hw.1]

/-- Analyticity of maps out of the constructed target can be checked on
the original actual cover. Even target continuity follows from descent. -/
theorem RiemannAtlas.descendLocalHomeomorph_analytic_iff
    (A : RiemannAtlas X) (p : X → Y)
    (hp : IsLocalHomeomorph p) (hs : Function.Surjective p)
    (ht : A.HasAnalyticFiberGerms p)
    {Z : Type w} [TopologicalSpace Z] (B : RiemannAtlas Z) (f : Y → Z) :
    RiemannAnalyticMap (A.descendLocalHomeomorph p hp hs ht) B f ↔
      RiemannAnalyticMap A B (f ∘ p) := by
  have ha := A.descendLocalHomeomorph_projection_analytic p hp hs ht
  refine ⟨fun hf => hf.comp ha, fun hf => ?_⟩
  have hq : IsQuotientMap p := hp.isOpenMap.isQuotientMap hp.continuous hs
  have hc : Continuous f := hq.continuous_iff.mpr hf.continuous
  exact RiemannAnalyticMap.of_comp_surjective_localHomeomorph ha hp hs hc hf

/-- Analyticity on an actual open source subset gives the original
all-chart analytic germ, without changing the source coordinates. -/
theorem RiemannAnalyticMap.analyticAt_of_open_restriction
    (A : RiemannAtlas X) (B : RiemannAtlas Y) (s : Set X) (hs : IsOpen s)
    (F : X → Y)
    (hF : RiemannAnalyticMap
      (A.liftLocalHomeomorph (Subtype.val : s → X)
        hs.isOpenEmbedding_subtypeVal.isLocalHomeomorph) B (fun z : s => F z.val))
    (x : X) (hxs : x ∈ s)
    (b : OpenPartialHomeomorph X ℂ) (hb : b ∈ A.charts) (hxb : x ∈ b.source)
    (c : OpenPartialHomeomorph Y ℂ) (hc : c ∈ B.charts) (hyc : F x ∈ c.source) :
    AnalyticAt ℂ (riemannChartMap b F c) (b x) := by
  let xs : s := ⟨x, hxs⟩
  obtain ⟨l, hxl, hl⟩ := hs.isOpenEmbedding_subtypeVal.isLocalHomeomorph xs
  let e := l.trans b
  have hlt : x ∈ l.target := by
    have hh := l.map_source hxl
    rwa [← hl] at hh
  have ht : b x ∈ e.target := by
    refine ⟨b.map_source hxb, ?_⟩
    change b.symm (b x) ∈ l.target
    rwa [b.left_inv hxb]
  have hproj : ((l.trans b).symm (b x)).val = x := by
    have hh := coveringLiftedChart_project_symm (Subtype.val : s → X) l hl b (b x) ht
    rwa [b.left_inv hxb] at hh
  have hdom : b x ∈ riemannChartMapDomain e (fun z : s => F z.val) c := by
    refine ⟨ht, ?_⟩
    change F ((l.trans b).symm (b x)).val ∈ c.source
    rwa [hproj]
  have ha := hF.2 e ⟨l, hl, b, hb, rfl⟩ c hc (b x) hdom
  apply ha.congr
  filter_upwards [e.open_target.mem_nhds ht] with z hz
  change c (F ((l.trans b).symm z).val) = c (F (b.symm z))
  rw [coveringLiftedChart_project_symm (Subtype.val : s → X) l hl b z hz]

omit [TopologicalSpace Y] in
/-- Genuine analytic partial homeomorphisms over the same base supply
all fiber-germ inputs of the atlas construction. Their source domains
and compatibility over the base remain explicit. -/
theorem RiemannAtlas.hasAnalyticFiberGerms_of_partial_changes
    (A : RiemannAtlas X) (p : X → Y)
    (h : ∀ x y, p x = p y → ∃ E : OpenPartialHomeomorph X X,
      x ∈ E.source ∧ E x = y ∧ (∀ z ∈ E.source, p (E z) = p z) ∧
      RiemannAnalyticMap
        (A.liftLocalHomeomorph (Subtype.val : E.source → X)
          E.open_source.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
        A (fun z : E.source => E z.val)) : A.HasAnalyticFiberGerms p := by
  intro x y hxy
  obtain ⟨E, hx, he, hp, ha⟩ := h x y hxy
  refine ⟨E, he, E.continuousAt hx, ?_, ?_⟩
  · filter_upwards [E.open_source.mem_nhds hx] with z hz
    exact hp z hz
  · intro b hb hxb c hc hyc
    have hy : E x ∈ c.source := he.symm ▸ hyc
    exact RiemannAnalyticMap.analyticAt_of_open_restriction A A E.source E.open_source E
      ha x hx b hb hxb c hc hy

end LowDimensionalTopology.Geometry.Surfaces
