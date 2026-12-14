/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredChartOrientation
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHomologicalPositiveRepresentative

/-! A positive smoothing of the identity marking of the measured complex atlas. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.Measured
open Surfaces Filter
open scoped ENNReal NNReal

open Metric


theorem exists_positive_smooth_identity_of_positive_charts
    {X : Type} [TopologicalSpace X] (R S : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    (hpos : ∀ e ∈ S.toRiemannAtlas.charts, PositiveChart R e) :
    ∃ m : SmoothSurfaceEquiv R.toRiemannSurface S.toRiemannSurface,
      PreservesComplexOrientation R.toRiemannAtlas S.toRiemannAtlas m.toHomeomorph ∧
      ContinuousMap.Homotopic (ContinuousMap.ofClass (Homeomorph.refl X))
        (ContinuousMap.ofClass m.toHomeomorph) := by
  let := R.t2Space
  let := R.connectedSpace
  let := S.toRiemannAtlas.toChartedSpace
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  apply exists_positive_smooth_in_homotopy_class_of_one_localOrientation
    R S hg hR (Homeomorph.refl X) x
  have he := hpos (chartAt ℂ x) (chart_mem_atlas ℂ x) x (mem_chart_source ℂ x)
  change IsOpenEmbedding.id.localOrientationEquiv x 2
    (R.toRiemannSurface.complexHomologicalOrientation x) =
      S.toRiemannSurface.complexHomologicalOrientation x
  rw [IsOpenEmbedding.localOrientationEquiv_id,
    S.toRiemannSurface.complexHomologicalOrientation_apply x]
  exact he.symm

end LowDimensionalTopology.Geometry.Teichmuller.Measured
