/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen

The chart argument is adapted from ReasLib's CompactRiemannSurface.lean,
optpku/stacks, commit e2299cf97f975b08e7b5b59202ed00adc80ff6b7.
This version uses the original Riemann atlases and their identity theorem;
compactness is required only for the surjectivity conclusion.
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticIdentity

/-!
# Nonconstant analytic maps between the original surfaces are open

The local complex open-mapping dichotomy cannot take its constant branch:
the original surface identity theorem would then make the whole map constant.
No local injectivity or nonvanishing derivative is assumed, so branch points
are included. With compact source and connected target, the open image is
also closed and hence is the entire target.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Surfaces

open Set Filter
open scoped Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {A : RiemannAtlas X} {B : RiemannAtlas Y} {f : X → Y}

/-- Constant maps are analytic in every original source and target chart. -/
theorem RiemannAnalyticMap.const (A : RiemannAtlas X) (B : RiemannAtlas Y) (c : Y) :
    RiemannAnalyticMap A B (fun _ : X => c) := by
  refine ⟨continuous_const, ?_⟩
  intro e _ g _ z _
  change AnalyticAt ℂ (fun _ : ℂ => g c) z
  exact analyticAt_const

/-- A nonconstant analytic map on a connected original complex atlas is open,
including at branch points. -/
theorem RiemannAnalyticMap.isOpenMap_of_nonconstant [PreconnectedSpace X] [T2Space Y]
    (hf : RiemannAnalyticMap A B f) (hnonconstant : ∃ a b : X, f a ≠ f b) :
    IsOpenMap f := by
  rw [isOpenMap_iff_nhds_le]
  intro x
  obtain ⟨e, he, hx⟩ := A.cover x
  obtain ⟨g, hg, hy⟩ := B.cover (f x)
  let p := riemannChartMap e f g
  have hex : e x ∈ riemannChartMapDomain e f g := ⟨e.map_source hx, by
    change f (e.symm (e x)) ∈ g.source
    rwa [e.left_inv hx]⟩
  have hp : AnalyticAt ℂ p (e x) := hf.2 e he g hg (e x) hex
  have hpex : p (e x) = g (f x) := by
    change g (f (e.symm (e x))) = g (f x)
    rw [e.left_inv hx]
  rcases hp.eventually_constant_or_nhds_le_map_nhds with hconst | hopen
  · have hconst' : ∀ᶠ z in 𝓝 (e x), p z = g (f x) := by
      simpa only [hpex] using hconst
    have hlocal : f =ᶠ[𝓝 x] (fun _ => f x) := by
      filter_upwards [e.open_source.mem_nhds hx,
        hf.continuous.continuousAt.eventually (g.open_source.mem_nhds hy),
        (e.continuousAt hx).eventually hconst'] with y hey hfy hcoord
      apply g.injOn hfy hy
      simpa only [p, riemannChartMap, Function.comp_apply, e.left_inv hey] using hcoord
    have hglobal := hf.eq_of_eventuallyEq (RiemannAnalyticMap.const A B (f x)) hlocal
    obtain ⟨a, b, hab⟩ := hnonconstant
    exact (hab ((congrFun hglobal a).trans (congrFun hglobal b).symm)).elim
  · rw [hpex] at hopen
    have hmap : Filter.map g.symm (𝓝 (g (f x))) ≤
        Filter.map g.symm (Filter.map p (𝓝 (e x))) := Filter.map_mono hopen
    rw [g.symm_map_nhds_eq hy, Filter.map_map] at hmap
    have hev : (g.symm ∘ p) =ᶠ[𝓝 (e x)] (f ∘ e.symm) := by
      have ht : Tendsto (f ∘ e.symm) (𝓝 (e x)) (𝓝 (f x)) :=
        (show Tendsto f (𝓝 x) (𝓝 (f x)) from hf.continuous.continuousAt).comp
          (e.tendsto_symm hx)
      filter_upwards [ht.eventually (g.open_source.mem_nhds hy)] with z hz
      exact g.left_inv hz
    rw [Filter.map_congr hev, ← Filter.map_map, e.symm_map_nhds_eq hx] at hmap
    exact hmap

/-- A nonconstant analytic map from a compact connected source to a connected
Hausdorff target is surjective. Compactness of the target is not assumed. -/
theorem RiemannAnalyticMap.surjective_of_nonconstant [PreconnectedSpace X] [CompactSpace X]
    [PreconnectedSpace Y] [T2Space Y]
    (hf : RiemannAnalyticMap A B f) (hnonconstant : ∃ a b : X, f a ≠ f b) :
    Function.Surjective f := by
  have hopen := hf.isOpenMap_of_nonconstant hnonconstant
  have hclopen : IsClopen (Set.range f) :=
    ⟨(isCompact_range hf.continuous).isClosed, hopen.isOpen_range⟩
  obtain ⟨a, _b, _hab⟩ := hnonconstant
  exact Set.range_eq_univ.mp (hclopen.eq_univ ⟨f a, a, rfl⟩)

end LowDimensionalTopology.Geometry.Surfaces
