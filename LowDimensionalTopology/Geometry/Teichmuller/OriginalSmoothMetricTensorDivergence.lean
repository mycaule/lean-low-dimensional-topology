module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricDivergenceGluing

/-! # The positive tensor divergence on the original smooth metric surface -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Bundle
open scoped Manifold ContDiff

universe u

/-- The same arbitrary original metric and symmetric tensor have the unique
native smooth covector with the complete prescribed divergence formula. -/
theorem originalSmoothMetricTensorDivergence :
    ∀ (X : Type u) [TopologicalSpace X] (R : ClosedRiemannSurface X)
        (g : SmoothSurfaceMetric R.toRiemannSurface) (h : SmoothSymmetricTwoTensor R),
      letI := R.toRiemannAtlas.toChartedSpace
      letI := R.toRiemannAtlas.isRealManifold
      ∃! delta : ContMDiffSection 𝓘(ℝ, ℂ) (ℂ →L[ℝ] ℝ) ∞
          (fun x : X => TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℝ),
        HasMetricTensorDivergenceCoordinates R g h delta := by
  intro X _ R g h
  exact existsUnique_original_metricTensorDivergence R g h

end LowDimensionalTopology.Geometry.Teichmuller
