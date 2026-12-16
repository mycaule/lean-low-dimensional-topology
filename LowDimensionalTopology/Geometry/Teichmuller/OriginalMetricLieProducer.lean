module

public import LowDimensionalTopology.Geometry.Teichmuller.MetricLieVariation
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalClosedVectorFieldLocalVariation
public import LowDimensionalTopology.Geometry.Teichmuller.MappingClassGroup
public import LowDimensionalTopology.Geometry.Teichmuller.RiemannianConformality
public import LowDimensionalTopology.Geometry.Teichmuller.SmoothFormInterior
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import LowDimensionalTopology.Geometry.Teichmuller.SmoothMetricLieUniqueness
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHorizontalTensorOrthogonality

/-!
# The native metric Lie tensor and actual diffeomorphism directions

A concrete classical local-variation input supplies actual families in the
existing homotopy-identity group. The native tensor is constructed from their
literal pullbacks, and the full coordinate law proves family independence.
The same tensor image is exactly the set of actual local family directions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Bundle Set
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces
universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)

/-- The actual all-field Lie directions are orthogonal exactly when the whole
native divergence covector vanishes, under the concrete Green input. -/
theorem nativeMetricLie_orthogonality_iff_divergence_zero
    (g : SmoothSurfaceMetric R.toRiemannSurface) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ h : SmoothSymmetricTwoTensor R,
      (∀ V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X),
        metricTensorL2Pairing R g h (SmoothSurfaceMetric.nativeMetricLie R g V) = 0) ↔
      ∀ x : X, (metricTensorDivergence R g h).toFun x = 0 := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  exact metricTensorL2Pairing_lie_eq_zero_iff_divergence_zero R g
    (SmoothSurfaceMetric.nativeMetricLie R g)
    (SmoothSurfaceMetric.nativeMetricLie_hasOriginalCoordinates R g)

/-- Both actual vertical families have exactly the original holomorphic
quadratic image as their orthogonal complement. -/
theorem original_horizontal_orthogonality_of_localVariation
    (G : AtlasInducedMetric R.toRiemannSurface) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ h : SmoothSymmetricTwoTensor R,
      ((∀ psi : C^∞⟮𝓘(ℝ, ℂ), X; ℝ⟯,
          metricTensorL2Pairing R G.metric h
            (conformalScaleLinear (R := R) G.metric psi) = 0) ∧
        (∀ V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X),
          metricTensorL2Pairing R G.metric h
            (SmoothSurfaceMetric.nativeMetricLie R G.metric V) = 0)) ↔
      h ∈ horizontalQuadraticTensors R := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  exact original_horizontal_orthogonality_iff R G
    (SmoothSurfaceMetric.nativeMetricLie R G.metric)
    (SmoothSurfaceMetric.nativeMetricLie_hasOriginalCoordinates R G.metric)

end LowDimensionalTopology.Geometry.Teichmuller
