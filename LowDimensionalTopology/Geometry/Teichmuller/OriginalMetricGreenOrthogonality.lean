module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalClosedMetricTensorGreen
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricAreaAndL2Existence
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHorizontalTensorOrthogonality

/-!
# Original tensor Green and horizontal consumers with proved area and Green

The original positive-divergence premise and the actual all-field Lie
coordinate certificate remain explicit. The area and closed-surface Green
inputs are supplied by their proved producers on the same original surface.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces
universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)

/-- The actual prescribed tensor integral satisfies Green under the independent
divergence premise and the given full original Lie coordinate law. -/
theorem originalMetricTensorL2Pairing_lie (g : SmoothSurfaceMetric R.toRiemannSurface)
    (hdiv : Unproved.Teichmuller.OriginalSmoothMetricTensorDivergence.{u}) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    letI : MeasurableSpace X := borel X
    ∀ (V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X))
      (L h : SmoothSymmetricTwoTensor R), HasOriginalMetricLieCoordinates R g V L →
      originalMetricTensorL2Pairing R g h L =
        -2 * ∫ x, (metricTensorDivergence R g hdiv h).toFun x (V.toFun x)
          ∂originalMetricAreaMeasure R g :=
  originalClosedMetricTensorGreen X R g (originalSmoothMetricAreaMeasure R g) hdiv

/-- For a given actual Lie producer, its orthogonal complement is exactly the
kernel of the whole native divergence, with area and Green already supplied. -/
theorem originalMetricTensorL2Pairing_lie_orthogonality
    (g : SmoothSurfaceMetric R.toRiemannSurface)
    (hdiv : Unproved.Teichmuller.OriginalSmoothMetricTensorDivergence.{u}) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ (ℒ : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X) → SmoothSymmetricTwoTensor R),
      (∀ V, HasOriginalMetricLieCoordinates R g V (ℒ V)) →
      ∀ h : SmoothSymmetricTwoTensor R,
        (∀ V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X),
          originalMetricTensorL2Pairing R g h (ℒ V) = 0) ↔
        ∀ x : X, (metricTensorDivergence R g hdiv h).toFun x = 0 :=
  metricTensorL2Pairing_lie_eq_zero_iff_divergence_zero R g
    (originalSmoothMetricAreaMeasure R g) hdiv originalClosedMetricTensorGreen

/-- Both original vertical orthogonalities give the book's horizontal quadratic
image, retaining precisely the independent divergence and Lie certificates. -/
theorem original_horizontal_orthogonality_of_divergence
    (G : AtlasInducedMetric R.toRiemannSurface)
    (hdiv : Unproved.Teichmuller.OriginalSmoothMetricTensorDivergence.{u}) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ (ℒ : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X) → SmoothSymmetricTwoTensor R),
      (∀ V, HasOriginalMetricLieCoordinates R G.metric V (ℒ V)) →
      ∀ h : SmoothSymmetricTwoTensor R,
        ((∀ ψ : C^∞⟮𝓘(ℝ, ℂ), X; ℝ⟯,
            originalMetricTensorL2Pairing R G.metric h
              (conformalScaleLinear (R := R) G.metric ψ) = 0) ∧
          (∀ V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X),
            originalMetricTensorL2Pairing R G.metric h (ℒ V) = 0)) ↔
          h ∈ horizontalQuadraticTensors R :=
  original_horizontal_orthogonality_iff R G
    (originalSmoothMetricAreaMeasure R G.metric) hdiv originalClosedMetricTensorGreen

end LowDimensionalTopology.Geometry.Teichmuller
