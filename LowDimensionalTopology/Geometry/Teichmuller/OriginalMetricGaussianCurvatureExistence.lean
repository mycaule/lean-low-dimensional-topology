module

public import LowDimensionalTopology.Geometry.Quasiconformal.SmoothCompactBeltramiRegularity
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalSmoothMetricGaussianCurvature
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGaussianCurvature

/-!
# The original metric Gaussian scalar without analytic input premises

The proved regularity and curvature producers supply the inputs to the
existing native Gaussian curvature function. Its smoothness, exact original
coordinate law, and uniqueness concern that same function and metric.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces
universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)

/-- The Gaussian curvature of an arbitrary original metric, with both
analytic inputs supplied by their proofs. -/
def originalMetricGaussianCurvature (g : SmoothSurfaceMetric R.toRiemannSurface) : X → ℝ :=
  metricGaussianCurvature R Quasiconformal.smoothCompactBeltramiRegularity
    originalSmoothMetricGaussianCurvature g

/-- The actual scalar is infinitely smooth and satisfies the exact
log-density law in every chart of the same original metric's realization. -/
theorem originalMetricGaussianCurvature_spec (g : SmoothSurfaceMetric R.toRiemannSurface) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isRealManifold
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (originalMetricGaussianCurvature R g) ∧
      HasMetricGaussianCurvatureCoordinates R Quasiconformal.smoothCompactBeltramiRegularity
        g (originalMetricGaussianCurvature R g) :=
  metricGaussianCurvature_spec R Quasiconformal.smoothCompactBeltramiRegularity
    originalSmoothMetricGaussianCurvature g

/-- Every scalar satisfying the same original metric's coordinate formula
equals its actual Gaussian curvature, without a separate smoothness premise. -/
theorem originalMetricGaussianCurvature_unique (g : SmoothSurfaceMetric R.toRiemannSurface)
    (K : X → ℝ)
    (hK : HasMetricGaussianCurvatureCoordinates R Quasiconformal.smoothCompactBeltramiRegularity
      g K) : K = originalMetricGaussianCurvature R g :=
  metricGaussianCurvature_unique R Quasiconformal.smoothCompactBeltramiRegularity
    originalSmoothMetricGaussianCurvature g K hK

end LowDimensionalTopology.Geometry.Teichmuller
