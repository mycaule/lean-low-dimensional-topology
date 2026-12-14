/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.KobayashiProperFromComparison
public import LowDimensionalTopology.Geometry.Teichmuller.TeichmullerQCProper
public import LowDimensionalTopology.Geometry.Teichmuller.RoydenKobayashiUpperBound
public import LowDimensionalTopology.Geometry.Teichmuller.NativeGammaKobayashiSeparation

/-! Properness of the actual Gamma QC metric and a connected model for chain distances. -/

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


theorem gammaQCMetricSpace_proper :
    let := R.toRiemannAtlas.toChartedSpace
    let := gammaQCMetricSpace R hg hR hΓ hfree hp
    ProperSpace (TeichGamma Γ) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := gammaQCMetricSpace R hg hR hΓ hfree hp
  let mt := qcMetricSpace R hg hR
  let : TopologicalSpace (TeichmullerSpace.{0,0} R) :=
    mt.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : MetricSpace (TeichmullerSpace.{0,0} R) := mt
  let : ProperSpace (TeichmullerSpace.{0,0} R) := qcMetricSpace_proper R hg hR
  let e : TeichGamma Γ ≃ᵢ TeichmullerSpace.{0,0} R :=
    { (E).symm with isometry_toFun := Isometry.of_dist_eq fun _ _ => rfl }
  constructor
  intro x r
  rw [e.isometry.isEmbedding.isCompact_iff]
  have he : e '' closedBall x r = closedBall (e x) r := by
    ext y
    obtain ⟨z, rfl⟩ := e.surjective y
    simp only [e.injective.mem_set_image, mem_closedBall, e.dist_eq]
  rw [he]
  exact isCompact_closedBall _ _

theorem gammaQCMetricSpace_connected :
    let := R.toRiemannAtlas.toChartedSpace
    let := gammaQCMetricSpace R hg hR hΓ hfree hp
    ConnectedSpace (TeichGamma Γ) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := gammaQCMetricSpace R hg hR hΓ hfree hp
  let : ConnectedSpace (Set.range (bersCoordinates R hg hR hP hΓ hfree hp)) :=
    isConnected_iff_connectedSpace.mp (isConnected_range_bersCoordinates R hg hR hP hΓ hfree hp)
  exact (gammaQCBersHomeomorph R hg hR hΓ hfree hp).connectedSpace_iff.mpr inferInstance

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
