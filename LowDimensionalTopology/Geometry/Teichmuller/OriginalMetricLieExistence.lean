module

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

namespace SmoothSurfaceMetric

/-- The existing native Lie tensor with its original variation input supplied. -/
abbrev originalNativeMetricLie (g : SmoothSurfaceMetric R.toRiemannSurface) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X) → SmoothSymmetricTwoTensor R :=
  nativeMetricLie R (originalClosedVectorFieldLocalVariation R) g

/-- Supplying the proved variation input preserves the existing selected tensor. -/
theorem originalNativeMetricLie_eq
    (hvar : Unproved.Teichmuller.OriginalClosedVectorFieldLocalVariation R)
    (g : SmoothSurfaceMetric R.toRiemannSurface) :
    originalNativeMetricLie R g = nativeMetricLie R hvar g := rfl

/-- The same native tensor has the full formula in every original chart. -/
theorem originalNativeMetricLie_hasOriginalCoordinates
    (g : SmoothSurfaceMetric R.toRiemannSurface) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X),
      HasOriginalMetricLieCoordinates R g V (originalNativeMetricLie R g V) :=
  nativeMetricLie_hasOriginalCoordinates R (originalClosedVectorFieldLocalVariation R) g

/-- The chosen tensor comes from an actual family with the same native
velocity and the literal pullback derivative on all original tangent pairs. -/
theorem originalNativeMetricLie_localVariation (g : SmoothSurfaceMetric R.toRiemannSurface) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X),
      ∃ ε : ℝ, 0 < ε ∧
        ∃ Phi : ℝ → ↥(OrientedSurfaceAut.homotopyIdentitySubgroup R),
          (∀ x, (Phi 0).val.smooth.toHomeomorph x = x) ∧
          ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
            (fun p : ℝ × X => (Phi p.1).val.smooth.toHomeomorph p.2)
            (Ioo (-ε) ε ×ˢ univ) ∧
          (∀ (e : OriginalComplexChart R.toRiemannSurface) (x : X)
              (hx : x ∈ e.val.source),
            HasDerivAt (fun t : ℝ => e.val ((Phi t).val.smooth.toHomeomorph x))
              (SmoothSurfaceEquiv.originalChartDifferentialEquiv e x hx (V x)) 0) ∧
          ∀ (x : X) (a b : RealSurfaceTangent R.toRiemannSurface x),
            HasDerivAt (fun t : ℝ => (pullback (Phi t).val.smooth g).inner x a b)
              ((originalNativeMetricLie R g V).val x a b) 0 :=
  nativeMetricLie_localVariation R (originalClosedVectorFieldLocalVariation R) g

/-- Every smooth family with the same initial native velocity gives this
same literal pullback derivative on the original tangent spaces. -/
theorem originalNativeMetricLie_hasDerivAt_of_sameVelocity
    (g : SmoothSurfaceMetric R.toRiemannSurface)
    (Phi : ℝ → SmoothSurfaceEquiv R.toRiemannSurface R.toRiemannSurface)
    (hzero : ∀ x : X, (Phi 0).toHomeomorph x = x) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    (∀ x : X, ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × X => (Phi p.1).toHomeomorph p.2) (0, x)) →
    ∀ V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X),
      (∀ (e : OriginalComplexChart R.toRiemannSurface)
          (x : X) (hx : x ∈ e.val.source),
        HasDerivAt (fun t : ℝ => e.val ((Phi t).toHomeomorph x))
          (SmoothSurfaceEquiv.originalChartDifferentialEquiv e x hx (V x)) 0) →
      ∀ (x : X) (a b : RealSurfaceTangent R.toRiemannSurface x),
        HasDerivAt (fun t : ℝ => (pullback (Phi t) g).inner x a b)
          ((originalNativeMetricLie R g V).val x a b) 0 :=
  nativeMetricLie_hasDerivAt_of_sameVelocity R
    (originalClosedVectorFieldLocalVariation R) g Phi hzero

end SmoothSurfaceMetric

/-- All actual original diffeomorphism directions are the native Lie image. -/
theorem diffeomorphismVerticalTensors_eq_range_originalNativeMetricLie
    (g : SmoothSurfaceMetric R.toRiemannSurface) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    diffeomorphismVerticalTensors R g = Set.range (SmoothSurfaceMetric.originalNativeMetricLie R g) :=
  diffeomorphismVerticalTensors_eq_range_nativeMetricLie R
    (originalClosedVectorFieldLocalVariation R) g

/-- Lie orthogonality is exactly zero native divergence under the unchanged
area, positive-divergence, and Green inputs. -/
theorem originalNativeMetricLie_orthogonality_iff_divergence_zero
    (g : SmoothSurfaceMetric R.toRiemannSurface)
    (harea : Unproved.Teichmuller.OriginalSmoothMetricAreaMeasure R g)
    (hdiv : Unproved.Teichmuller.OriginalSmoothMetricTensorDivergence.{u})
    (hgreen : Unproved.Teichmuller.OriginalClosedMetricTensorGreen.{u}) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ h : SmoothSymmetricTwoTensor R,
      (∀ V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X),
        metricTensorL2Pairing R g harea h (SmoothSurfaceMetric.originalNativeMetricLie R g V) = 0) ↔
      ∀ x, (metricTensorDivergence R g hdiv h).toFun x = 0 :=
  nativeMetricLie_orthogonality_iff_divergence_zero R
    (originalClosedVectorFieldLocalVariation R) g harea hdiv hgreen

/-- The original horizontal characterization retains the independent metric,
area, divergence, and Green inputs while supplying actual local variations. -/
theorem original_horizontal_orthogonality_of_proved_localVariation
    (G : AtlasInducedMetric R.toRiemannSurface)
    (harea : Unproved.Teichmuller.OriginalSmoothMetricAreaMeasure R G.metric)
    (hdiv : Unproved.Teichmuller.OriginalSmoothMetricTensorDivergence.{u})
    (hgreen : Unproved.Teichmuller.OriginalClosedMetricTensorGreen.{u}) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ h : SmoothSymmetricTwoTensor R,
      ((∀ ψ : C^∞⟮𝓘(ℝ, ℂ), X; ℝ⟯,
          metricTensorL2Pairing R G.metric harea h
            (conformalScaleLinear (R := R) G.metric ψ) = 0) ∧
        (∀ V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X),
          metricTensorL2Pairing R G.metric harea h
            (SmoothSurfaceMetric.originalNativeMetricLie R G.metric V) = 0)) ↔
      h ∈ horizontalQuadraticTensors R :=
  original_horizontal_orthogonality_of_localVariation R
    (originalClosedVectorFieldLocalVariation R) G harea hdiv hgreen

end LowDimensionalTopology.Geometry.Teichmuller
