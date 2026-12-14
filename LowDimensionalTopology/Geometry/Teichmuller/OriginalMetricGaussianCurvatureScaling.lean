module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGaussianCurvatureExistence
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGaussianCurvatureCovariance
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGaussianCurvatureScaleTwo

/-!
# Doubling the same original metric halves its Gaussian curvature

The regularity, Gaussian existence, and realization covariance inputs are
supplied by their proofs. The existing argument reads the actual doubled
metric in the same isothermal realization and differentiates its log density.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces
universe u

/-- The actual original Gaussian scalar scales by one half when the whole
original metric is doubled. -/
theorem originalMetricGaussianCurvature_scaleTwo
    {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (g : SmoothSurfaceMetric R.toRiemannSurface) (x : X) :
    originalMetricGaussianCurvature R (scaleTwoOriginalMetric R g) x =
      (1 / 2 : ℝ) * originalMetricGaussianCurvature R g x :=
  metricGaussianCurvature_scaleTwo R Quasiconformal.smoothCompactBeltramiRegularity
    originalSmoothMetricGaussianCurvature originalMetricGaussianCurvatureCovariance g x

end LowDimensionalTopology.Geometry.Teichmuller
