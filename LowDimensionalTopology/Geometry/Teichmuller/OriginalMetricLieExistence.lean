module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeMetricLie
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalClosedVectorFieldLocalVariation
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricLieProducer

/-!
# Original metric Lie consumers with actual local variations

The proved original vector-field variation supplies the existing native
metric Lie construction. Its actual family, full coordinate law, and
vertical-range interpretation are retained. The independent area,
divergence, and Green premises of the orthogonality consumers stay explicit.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces
universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)

/-- All actual original diffeomorphism directions are the native Lie image. -/
theorem diffeomorphismVerticalTensors_eq_range_originalNativeMetricLie
    (g : SmoothSurfaceMetric R.toRiemannSurface) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    diffeomorphismVerticalTensors R g = Set.range (SmoothSurfaceMetric.originalNativeMetricLie R g) :=
  diffeomorphismVerticalTensors_eq_range_nativeMetricLie R
    g

/-- Lie orthogonality is exactly zero native divergence under the unchanged
area, positive-divergence, and Green inputs. -/
theorem originalNativeMetricLie_orthogonality_iff_divergence_zero
    (g : SmoothSurfaceMetric R.toRiemannSurface) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ h : SmoothSymmetricTwoTensor R,
      (∀ V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X),
        metricTensorL2Pairing R g h (SmoothSurfaceMetric.originalNativeMetricLie R g V) = 0) ↔
      ∀ x, (metricTensorDivergence R g h).toFun x = 0 :=
  nativeMetricLie_orthogonality_iff_divergence_zero R
    g

/-- The original horizontal characterization retains the independent metric,
area, divergence, and Green inputs while supplying actual local variations. -/
theorem original_horizontal_orthogonality_of_proved_localVariation
    (G : AtlasInducedMetric R.toRiemannSurface) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ h : SmoothSymmetricTwoTensor R,
      ((∀ ψ : C^∞⟮𝓘(ℝ, ℂ), X; ℝ⟯,
          metricTensorL2Pairing R G.metric h
            (conformalScaleLinear (R := R) G.metric ψ) = 0) ∧
        (∀ V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X),
          metricTensorL2Pairing R G.metric h
            (SmoothSurfaceMetric.originalNativeMetricLie R G.metric V) = 0)) ↔
      h ∈ horizontalQuadraticTensors R :=
  original_horizontal_orthogonality_of_localVariation R
    G

end LowDimensionalTopology.Geometry.Teichmuller
