/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AbsolutelyExtremalSquare
public import LowDimensionalTopology.Geometry.Teichmuller.HyperbolicInvariantStraightLine
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalTeichmullerStraightLineGeometryProof

/-! Minimizing points, invariant lines and absolute extremality on the
actual full-log Teichmüller space. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ENNReal Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.NativeMinimizers

open Set Surfaces LiZhongQC
open LowDimensionalTopology.Unproved.Teichmuller

universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)

local notation "QCPointR" => @TeichSpace X _ R.toRiemannAtlas.toChartedSpace
local notation "ModularR" =>
  @SourceQCModular.ModularGroup X _ R.toRiemannAtlas.toChartedSpace R.toRiemannAtlas.isManifold

/-- For an infinite order class, minimizing points are precisely points on invariant lines. -/
theorem isMinimizingPoint_iff_exists_invariantLine_proved
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (γ : ModularR) (hγ : ¬ IsOfFinOrder γ) (p : QCPointR) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    letI := R.t2Space
    letI := R.connectedSpace
    letI := R.compactSpace
    letI := QCBookMetric.metricSpace hg (R.hasSourceGenus hgenus)
    IsMinimizingPoint R γ p ↔
      ∃ ℓ : ℝ → QCPointR, Isometry ℓ ∧ p ∈ range ℓ ∧
        (fun q : QCPointR => γ • q) '' range ℓ = range ℓ :=
  isMinimizingPoint_iff_exists_invariantLine_of_straightLineGeometry R hg hgenus
    (originalTeichmullerStraightLineGeometry_proved R hg hgenus) γ hγ p

/-- An infinite order class is hyperbolic exactly when it preserves a line. -/
theorem isHyperbolic_iff_exists_invariantLine_proved
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (γ : ModularR) (hγ : ¬ IsOfFinOrder γ) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    letI := R.t2Space
    letI := R.connectedSpace
    letI := R.compactSpace
    letI := QCBookMetric.metricSpace hg (R.hasSourceGenus hgenus)
    IsHyperbolic R γ ↔
      ∃ ℓ : ℝ → QCPointR, Isometry ℓ ∧
        (fun q : QCPointR => γ • q) '' range ℓ = range ℓ :=
  isHyperbolic_iff_exists_invariantLine_of_straightLineGeometry R hg hgenus
    (originalTeichmullerStraightLineGeometry_proved R hg hgenus) γ hγ

/-- Absolute extremality is characterized by conformality or the sharp square criterion. -/
theorem absolutelyExtremal_iff_conformal_or_teichmuller_square_proved
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (f : X ≃ₜ X)
    (hf : letI := R.toRiemannAtlas.toChartedSpace
      letI := R.toRiemannAtlas.isManifold
      IsOrientationPreservingRS f) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    IsAbsolutelyExtremal R f (PositiveComplexStructure.refl R) f ↔
      RiemannAnalyticMap R.toRiemannAtlas R.toRiemannAtlas f ∨
        (IsBookTeichmullerMap R R f ∧
          IsBookTeichmullerMap R R (f.trans f) ∧
          maxDilatationRS (f.trans f) = maxDilatationRS f ^ 2) :=
  absolutelyExtremal_iff_conformal_or_teichmuller_square R hg hgenus
    (originalTeichmullerStraightLineGeometry_proved R hg hgenus) f hf

end LowDimensionalTopology.Geometry.Teichmuller.NativeMinimizers
