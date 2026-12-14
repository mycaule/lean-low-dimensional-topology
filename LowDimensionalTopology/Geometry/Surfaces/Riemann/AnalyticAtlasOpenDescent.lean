/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticAtlasDescent

/-! Analytic descent from an actual open neighborhood of the compact
gluing core. Fiber transports live in the unchanged ambient atlas, so no
artificial global extension of a germ to the restricted source is needed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace LowDimensionalTopology.Geometry.Surfaces

universe u v w
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

def analyticOpenDescentCharts (A : RiemannAtlas X) (p : X → Y) (s : Set X) :
    Set (OpenPartialHomeomorph Y ℂ) :=
  {e | ∃ l : OpenPartialHomeomorph X Y, p = l ∧ l.source ⊆ s ∧
    ∃ b ∈ A.charts, e = l.symm.trans b}

theorem analyticOpenDescentCharts_cover (A : RiemannAtlas X) (p : X → Y)
    (s : Set X) (hs : IsOpen s) (hp : IsLocalHomeomorphOn p s)
    (hcover : p '' s = univ) (y : Y) :
    ∃ e ∈ analyticOpenDescentCharts A p s, y ∈ e.source := by
  obtain ⟨x, hx, rfl⟩ : y ∈ p '' s := hcover.symm ▸ mem_univ y
  obtain ⟨l, hxl, hl⟩ := hp x hx
  let k := l.restrOpen s hs
  have hk : p = k := hl
  have hks : k.source ⊆ s := inter_subset_right
  have hxk : x ∈ k.source := ⟨hxl, hx⟩
  obtain ⟨b, hb, hxb⟩ := A.cover x
  refine ⟨k.symm.trans b, ⟨k, hk, hks, b, hb, rfl⟩, ?_, ?_⟩
  · rw [hk]
    exact k.map_source hxk
  · change k.symm (p x) ∈ b.source
    rw [hk, k.left_inv hxk]
    exact hxb

theorem analyticOpenDescentCharts_compatible (A : RiemannAtlas X) (p : X → Y)
    (s : Set X)
    (ht : ∀ x ∈ s, ∀ y ∈ s, p x = p y → A.AnalyticFiberGerm p x y)
    (e : OpenPartialHomeomorph Y ℂ) (he : e ∈ analyticOpenDescentCharts A p s)
    (f : OpenPartialHomeomorph Y ℂ) (hf : f ∈ analyticOpenDescentCharts A p s) :
    AnalyticOnNhd ℂ (e.symm.trans f) (e.symm.trans f).source := by
  obtain ⟨l₁, hl₁, hs₁, b₁, hb₁, rfl⟩ := he
  obtain ⟨l₂, hl₂, hs₂, b₂, hb₂, rfl⟩ := hf
  exact analyticInverseSheets_compatible A p l₁ l₂ hl₁ hl₂ b₁ hb₁ b₂ hb₂
    (fun x hx y hy hxy => ht x (hs₁ hx) y (hs₂ hy) hxy)

/-- The actual target atlas constructed from a covering open neighborhood
in the original ambient analytic source. -/
def RiemannAtlas.descendOnOpen (A : RiemannAtlas X) (p : X → Y)
    (s : Set X) (hs : IsOpen s) (hp : IsLocalHomeomorphOn p s)
    (hcover : p '' s = univ)
    (ht : ∀ x ∈ s, ∀ y ∈ s, p x = p y → A.AnalyticFiberGerm p x y) : RiemannAtlas Y where
  charts := analyticOpenDescentCharts A p s
  cover := analyticOpenDescentCharts_cover A p s hs hp hcover
  compatible := analyticOpenDescentCharts_compatible A p s ht

/-- The actual map restricted to the open neighborhood is a local
homeomorphism; this uses the original topology on both source and target. -/
theorem localHomeomorphOn_open_restriction (p : X → Y) (s : Set X)
    (hs : IsOpen s) (hp : IsLocalHomeomorphOn p s) :
    IsLocalHomeomorph (fun x : s => p x.val) := by
  intro x
  obtain ⟨l, hxl, hl⟩ := hp x.val x.property
  obtain ⟨k, hxk, hk⟩ := hs.isOpenEmbedding_subtypeVal.isLocalHomeomorph x
  refine ⟨k.trans l, ⟨hxk, ?_⟩, ?_⟩
  · change k x ∈ l.source
    rwa [← hk]
  · funext z
    change p z.val = l (k z)
    rw [← hl, ← hk]

/-- The original source projection is analytic on the covering open set
in its original restricted atlas and the atlas just constructed. -/
theorem RiemannAtlas.descendOnOpen_projection_analytic
    (A : RiemannAtlas X) (p : X → Y)
    (s : Set X) (hs : IsOpen s) (hp : IsLocalHomeomorphOn p s)
    (hcover : p '' s = univ)
    (ht : ∀ x ∈ s, ∀ y ∈ s, p x = p y → A.AnalyticFiberGerm p x y) :
    RiemannAnalyticMap
      (A.liftLocalHomeomorph (Subtype.val : s → X) hs.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      (A.descendOnOpen p s hs hp hcover ht) (fun x : s => p x.val) := by
  apply (riemannAnalyticMap_iff_locally _ _ _).mpr
  refine ⟨(localHomeomorphOn_open_restriction p s hs hp).continuous, ?_⟩
  intro x
  obtain ⟨l₀, hxl₀, hl₀⟩ := hp x.val x.property
  let l := l₀.restrOpen s hs
  have hl : p = l := hl₀
  have hls : l.source ⊆ s := inter_subset_right
  have hxl : x.val ∈ l.source := ⟨hxl₀, x.property⟩
  obtain ⟨k, hxk, hk⟩ := hs.isOpenEmbedding_subtypeVal.isLocalHomeomorph x
  obtain ⟨b, hb, hxb⟩ := A.cover x.val
  let e := k.trans b
  let f := l.symm.trans b
  have hxe : x ∈ e.source := by
    refine ⟨hxk, ?_⟩
    change k x ∈ b.source
    rwa [← hk]
  have hpf : p x.val ∈ f.source := by
    refine ⟨?_, ?_⟩
    · rw [hl]
      exact l.map_source hxl
    · change l.symm (p x.val) ∈ b.source
      rw [hl, l.left_inv hxl]
      exact hxb
  refine ⟨e, ⟨k, hk, b, hb, rfl⟩, hxe,
    f, ⟨l, hl, hls, b, hb, rfl⟩, hpf, ?_⟩
  have hpoint : e x = b x.val := by
    change b (k x) = b x.val
    rw [← hk]
  rw [hpoint]
  have het : b x.val ∈ e.target := hpoint ▸ e.map_source hxe
  have hnear : ∀ᶠ z in 𝓝 (b x.val), b.symm z ∈ l.source := by
    have hh : l.source ∈ 𝓝 (b.symm (b x.val)) := by
      rw [b.left_inv hxb]
      exact l.open_source.mem_nhds hxl
    exact (b.continuousAt_symm (b.map_source hxb)).eventually hh
  apply analyticAt_id.congr
  filter_upwards [e.open_target.mem_nhds het, hnear] with z hz hzl
  have hproj := coveringLiftedChart_project_symm (Subtype.val : s → X) k hk b z hz
  change z = b (l.symm (p ((k.trans b).symm z).val))
  rw [hproj, hl, l.left_inv hzl, b.right_inv hz.1]

/-- The constructed open-neighborhood descent has the exact analytic
universal property on the original restricted source. -/
theorem RiemannAtlas.descendOnOpen_analytic_iff
    (A : RiemannAtlas X) (p : X → Y)
    (s : Set X) (hs : IsOpen s) (hp : IsLocalHomeomorphOn p s)
    (hcover : p '' s = univ)
    (ht : ∀ x ∈ s, ∀ y ∈ s, p x = p y → A.AnalyticFiberGerm p x y)
    {Z : Type w} [TopologicalSpace Z] (B : RiemannAtlas Z) (F : Y → Z) :
    RiemannAnalyticMap (A.descendOnOpen p s hs hp hcover ht) B F ↔
      RiemannAnalyticMap
        (A.liftLocalHomeomorph (Subtype.val : s → X) hs.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
        B (fun x : s => F (p x.val)) := by
  have ha := A.descendOnOpen_projection_analytic p s hs hp hcover ht
  refine ⟨fun hF => hF.comp ha, fun hF => ?_⟩
  have hp' := localHomeomorphOn_open_restriction p s hs hp
  have hsurj : Function.Surjective (fun x : s => p x.val) := by
    intro y
    obtain ⟨x, hx, he⟩ : y ∈ p '' s := hcover.symm ▸ mem_univ y
    exact ⟨⟨x, hx⟩, he⟩
  have hq : IsQuotientMap (fun x : s => p x.val) :=
    hp'.isOpenMap.isQuotientMap hp'.continuous hsurj
  have hc : Continuous F := hq.continuous_iff.mpr hF.continuous
  exact RiemannAnalyticMap.of_comp_surjective_localHomeomorph ha hp' hsurj hc hF

end LowDimensionalTopology.Geometry.Surfaces
