module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalSmoothMetricAreaMeasure
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricScaleTwoL2

/-!
# Unconditional original metric area and tensor integral

The proved area construction supplies the existing original tensor integrals
and their positive bilinear form. The concrete doubling identities use the
same original metric, measure, and tensor sections.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped Manifold ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces
universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)

/-- The unique finite Borel area of this actual original smooth metric. -/
def originalMetricAreaMeasure (g : SmoothSurfaceMetric R.toRiemannSurface) :
    letI : MeasurableSpace X := borel X
    Measure X :=
  (originalSmoothMetricAreaMeasure R g).exists.choose

theorem originalMetricAreaMeasure_finite (g : SmoothSurfaceMetric R.toRiemannSurface) :
    letI : MeasurableSpace X := borel X
    IsFiniteMeasure (originalMetricAreaMeasure R g) :=
  (originalSmoothMetricAreaMeasure R g).exists.choose_spec.1

theorem originalMetricAreaMeasure_isOpenPosMeasure (g : SmoothSurfaceMetric R.toRiemannSurface) :
    letI : MeasurableSpace X := borel X
    Measure.IsOpenPosMeasure (originalMetricAreaMeasure R g) :=
  originalMetricArea_isOpenPosMeasure R g (originalSmoothMetricAreaMeasure R g)

/-- Doubling the same original metric doubles its actual original area. -/
theorem originalMetricAreaMeasure_scaleTwo (g : SmoothSurfaceMetric R.toRiemannSurface) :
    letI : MeasurableSpace X := borel X
    originalMetricAreaMeasure R (scaleTwoOriginalMetric R g) =
      (2 : ℝ≥0∞) • originalMetricAreaMeasure R g :=
  originalMetricArea_scaleTwo R g (originalSmoothMetricAreaMeasure R g)
    (originalSmoothMetricAreaMeasure R (scaleTwoOriginalMetric R g))

/-- The original tensor contraction integrated against its proved metric area. -/
def originalMetricTensorL2Pairing (g : SmoothSurfaceMetric R.toRiemannSurface)
    (h k : SmoothSymmetricTwoTensor R) : ℝ :=
  metricTensorL2Pairing R g (originalSmoothMetricAreaMeasure R g) h k

/-- The native tensor integral is a positive symmetric bilinear form with
whole-section nondegeneracy, without an area existence premise. -/
theorem exists_originalMetricTensorL2BilinForm (g : SmoothSurfaceMetric R.toRiemannSurface) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isRealManifold
    ∃ B : LinearMap.BilinForm ℝ (SmoothSymmetricTwoTensor R),
      (∀ h k : SmoothSymmetricTwoTensor R, B h k = originalMetricTensorL2Pairing R g h k) ∧
      (∀ h k : SmoothSymmetricTwoTensor R, B h k = B k h) ∧
      (∀ h : SmoothSymmetricTwoTensor R, 0 ≤ B h h) ∧
      (∀ h : SmoothSymmetricTwoTensor R, B h h = 0 ↔ h = 0) :=
  exists_metricTensorL2BilinForm R g (originalSmoothMetricAreaMeasure R g)

/-- Fixed original tensors have half their old integral under metric doubling. -/
theorem originalMetricTensorL2Pairing_scaleTwo (g : SmoothSurfaceMetric R.toRiemannSurface)
    (h k : SmoothSymmetricTwoTensor R) :
    originalMetricTensorL2Pairing R (scaleTwoOriginalMetric R g) h k =
      (1 / 2 : ℝ) * originalMetricTensorL2Pairing R g h k :=
  metricTensorL2Pairing_scaleTwo R g (originalSmoothMetricAreaMeasure R g)
    (originalSmoothMetricAreaMeasure R (scaleTwoOriginalMetric R g)) h k

/-- The native scalar action of the original symmetric-tensor submodule. -/
local instance originalAreaL2TensorSMul : SMul ℝ (SmoothSymmetricTwoTensor R) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  exact Submodule.smul (symmetricTwoTensorSubmodule R)

/-- Doubling the original sections as well gives the concrete factor two. -/
theorem originalMetricTensorL2Pairing_scaleTwo_pullback (g : SmoothSurfaceMetric R.toRiemannSurface)
    (h k : SmoothSymmetricTwoTensor R) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isRealManifold
    originalMetricTensorL2Pairing R (scaleTwoOriginalMetric R g)
        ((2 : ℝ) • h : SmoothSymmetricTwoTensor R) ((2 : ℝ) • k : SmoothSymmetricTwoTensor R) =
      2 * originalMetricTensorL2Pairing R g h k :=
  metricTensorL2Pairing_scaleTwo_pullback R g (originalSmoothMetricAreaMeasure R g)
    (originalSmoothMetricAreaMeasure R (scaleTwoOriginalMetric R g)) h k

end LowDimensionalTopology.Geometry.Teichmuller
