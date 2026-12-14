/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.HolomorphicQuadraticDifferential

/-! Gluing a compatible analytic coefficient system on the chosen atlas. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.Measured
open Surfaces Filter
open scoped ENNReal NNReal

open Metric


open LiZhongQC

theorem exists_atlas_differential {X : Type} [TopologicalSpace X]
    (S : ClosedRiemannSurface X) (c : OpenPartialHomeomorph X ℂ → ℂ → ℂ)
    (hc : ∀ e ∈ S.toRiemannAtlas.charts, AnalyticOnNhd ℂ (c e) e.target)
    (hlaw : ∀ e ∈ S.toRiemannAtlas.charts, ∀ d ∈ S.toRiemannAtlas.charts,
      ∀ z ∈ (e.symm.trans d).source,
        c e z = c d ((e.symm.trans d) z) * deriv (e.symm.trans d : ℂ → ℂ) z ^ 2) :
    let := S.toRiemannAtlas.toChartedSpace
    ∃ Q : HolomorphicQuadraticDifferential S.toRiemannAtlas,
      ∀ p : X, ∀ z ∈ (chartAt ℂ p).target, (Q : X → ℂ → ℂ) p z = c (chartAt ℂ p) z := by
  let := S.toRiemannAtlas.toChartedSpace
  let q := fun p : X => (chartAt ℂ p).target.indicator (c (chartAt ℂ p))
  have hm (p : X) (z) (hz : z ∈ (chartAt ℂ p).target) : q p z = c (chartAt ℂ p) z :=
    Set.indicator_of_mem hz _
  refine ⟨⟨q, ⟨⟨fun _ _ hz => Set.indicator_of_notMem hz _, ?_⟩, ?_⟩⟩, hm⟩
  · intro x y z hz hs
    have he := hlaw _ (chart_mem_atlas ℂ y) _ (chart_mem_atlas ℂ x) z ⟨hz, hs⟩
    rw [hm y z hz, hm x (chartTransition x y z) ((chartAt ℂ x).map_source hs),
      zpow_zero, mul_one, zpow_ofNat]
    exact he
  · intro p
    exact (hc _ (chart_mem_atlas ℂ p)).differentiableOn.congr (hm p)


end LowDimensionalTopology.Geometry.Teichmuller.Measured
