/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.GammaHolomorphicDiskPairEstimate
public import LowDimensionalTopology.Geometry.Teichmuller.GammaQCProperMetric

/-! The literal Kobayashi distance on the compact-surface Gamma model is proper and complete. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces LiZhongQC Filter Metric GammaMeasurableBeltrami KobayashiCore Hyperbolic
open scoped ENNReal NNReal


variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    {Γ : Subgroup Deck} (hΓ : IsFuchsian Γ) {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)

local notation "hfree" => s27g_actsFreely hp
local notation "hP" => canonicalHandleGroupPresentation g
local notation "E" => gammaEquiv R hg hR hP hΓ hfree hp


theorem gamma_kobayashi_three_comparison :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    let := R.t2Space
    let := R.connectedSpace
    let := R.compactSpace
    let := gammaQCMetricSpace R hg hR hΓ hfree hp
    let := gammaBersChartedSpace R hg hR hΓ hfree hp
    let := gammaBers_isManifold R hg hR hΓ hfree hp
    ∀ a b : TeichGamma Γ, dist a b ≤ 3 * (kobayashiEDist (d := 3*g-3) a b).toReal ∧
      (kobayashiEDist (d := 3*g-3) a b).toReal ≤ dist a b := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  let := gammaQCMetricSpace R hg hR hΓ hfree hp
  let := gammaBersChartedSpace R hg hR hΓ hfree hp
  let := gammaBers_isManifold R hg hR hΓ hfree hp
  dsimp only
  intro a b
  have hu := gamma_kobayashiEDist_le_teichDistance R hg hR hΓ hp a b
  rw [← gammaQCMetricSpace_dist R hg hR hΓ hfree hp] at hu
  have hfin : kobayashiEDist (d := 3*g-3) a b ≠ ⊤ := (hu.trans_lt ENNReal.ofReal_lt_top).ne
  have hh : edist a b ≤ 3 * kobayashiEDist (d := 3*g-3) a b := by
    refine edist_le_three_mul_kobayashi ?_ a b
    let := discRiemannSurface.toRiemannAtlas.toChartedSpace
    dsimp only
    intro f hf u v h
    rw [gammaQCMetricSpace_dist R hg hR hΓ hfree hp]
    exact gamma_holomorphicDisk_pair_local_three_bound R hg hR hΓ hp f hf u v h
  constructor
  · have hd := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hfin) hh
    simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_mul,
      ENNReal.toReal_ofNat] using hd
  · simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hu

theorem gamma_isKobayashiComplete :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    let := R.t2Space
    let := R.connectedSpace
    let := R.compactSpace
    let := gammaQCMetricSpace R hg hR hΓ hfree hp
    let := gammaBersChartedSpace R hg hR hΓ hfree hp
    let := gammaBers_isManifold R hg hR hΓ hfree hp
    let := gammaQCMetricSpace_connected R hg hR hΓ hp
    IsKobayashiComplete (d := 3*g-3) (M := TeichGamma Γ) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  let := gammaQCMetricSpace R hg hR hΓ hfree hp
  let := gammaBersChartedSpace R hg hR hΓ hfree hp
  let := gammaBers_isManifold R hg hR hΓ hfree hp
  let := gammaQCMetricSpace_connected R hg hR hΓ hp
  let := gammaQCMetricSpace_proper R hg hR hΓ hp
  have h := gamma_kobayashi_three_comparison R hg hR hΓ hp
  exact complete_of_comparison (fun x y => (h x y).1) (fun x y => (h x y).2)

theorem gamma_isCompact_kobayashiClosedBall :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    let := R.t2Space
    let := R.connectedSpace
    let := R.compactSpace
    let := gammaQCMetricSpace R hg hR hΓ hfree hp
    let := gammaBersChartedSpace R hg hR hΓ hfree hp
    let := gammaBers_isManifold R hg hR hΓ hfree hp
    ∀ a : TeichGamma Γ, ∀ r : ℝ, IsCompact {y | (kobayashiEDist (d := 3*g-3) a y).toReal ≤ r} := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  let := gammaQCMetricSpace R hg hR hΓ hfree hp
  let := gammaBersChartedSpace R hg hR hΓ hfree hp
  let := gammaBers_isManifold R hg hR hΓ hfree hp
  let := gammaQCMetricSpace_connected R hg hR hΓ hp
  let := gammaQCMetricSpace_proper R hg hR hΓ hp
  have h := gamma_kobayashi_three_comparison R hg hR hΓ hp
  exact compact_ball_of_comparison (fun x y => (h x y).1)

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
