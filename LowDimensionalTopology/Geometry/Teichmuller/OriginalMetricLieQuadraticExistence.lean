module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricLieExistence
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricLieQuadraticRepresentative

/-!
# Original metric Lie quadratic parts from proved local variations

The existing native Lie tensor and its trace correction use the proved
variation input. Their original quadratic coefficients, conformal difference,
and equality of generated vertical spans are unchanged.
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

attribute [local instance] nativeMetricLieTensorAddCommGroup nativeMetricLieTensorSub

/-- The same half-trace scalar with the original variation input supplied. -/
abbrev originalNativeMetricLieConformalScalar (g : SmoothSurfaceMetric R.toRiemannSurface) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X) → C^∞⟮𝓘(ℝ, ℂ), X; ℝ⟯ :=
  nativeMetricLieConformalScalar R (originalClosedVectorFieldLocalVariation R) g

/-- The existing native quadratic part with the variation input supplied. -/
abbrev originalNativeMetricLieQuadraticPart (g : SmoothSurfaceMetric R.toRiemannSurface) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X) → SmoothSymmetricTwoTensor R :=
  nativeMetricLieQuadraticPart R (originalClosedVectorFieldLocalVariation R) g

/-- Proof irrelevance preserves the original selected conformal scalar. -/
theorem originalNativeMetricLieConformalScalar_eq
    (hvar : Unproved.Teichmuller.OriginalClosedVectorFieldLocalVariation R)
    (g : SmoothSurfaceMetric R.toRiemannSurface) :
    originalNativeMetricLieConformalScalar R g = nativeMetricLieConformalScalar R hvar g := rfl

/-- Proof irrelevance preserves the original selected quadratic part. -/
theorem originalNativeMetricLieQuadraticPart_eq
    (hvar : Unproved.Teichmuller.OriginalClosedVectorFieldLocalVariation R)
    (g : SmoothSurfaceMetric R.toRiemannSurface) :
    originalNativeMetricLieQuadraticPart R g = nativeMetricLieQuadraticPart R hvar g := rfl

/-- The full tensor differs from this quadratic part by a conformal direction
for the same original metric. -/
theorem originalNativeMetricLie_sub_quadraticPart_mem_conformal
    (g : SmoothSurfaceMetric R.toRiemannSurface) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X),
      originalNativeMetricLie R g V - originalNativeMetricLieQuadraticPart R g V ∈
        conformalVerticalTensors (R := R) g :=
  nativeMetricLie_sub_quadraticPart_mem_conformal R
    (originalClosedVectorFieldLocalVariation R) g

/-- The same quadratic representative has zero full native trace. -/
theorem originalNativeMetricLieQuadraticPart_trace_zero
    (G : AtlasInducedMetric R.toRiemannSurface) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ (V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X)) (x : X),
      metricTensorTrace R G.metric (originalNativeMetricLieQuadraticPart R G.metric V) x = 0 :=
  nativeMetricLieQuadraticPart_trace_zero R (originalClosedVectorFieldLocalVariation R) G

open scoped Classical in
/-- The unchanged quadratic coefficient in every original conformal chart,
with the factor two relating it to the native real tensor. -/
theorem originalNativeMetricLieQuadraticPart_inOriginalChart
    (G : AtlasInducedMetric R.toRiemannSurface) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ (V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X))
        (e : OriginalComplexChart R.toRiemannSurface) (z : ℂ) (hz : z ∈ e.val.target),
      let x := e.val.symm z
      let D := SmoothSurfaceEquiv.originalChartDifferentialEquiv e x (e.val.map_target hz)
      let C : ℂ → Fin 2 → ℝ := fun w k =>
        if hw : w ∈ e.val.target then
          Complex.basisOneI.repr
            (SmoothSurfaceEquiv.originalChartDifferentialEquiv e (e.val.symm w)
              (e.val.map_target hw) (V (e.val.symm w))) k
        else 0
      let B : ℂ := (G.density e x : ℂ) / 2 *
        (((fderiv ℝ (fun w => C w 0) z 1 -
            fderiv ℝ (fun w => C w 1) z Complex.I : ℝ) : ℂ) -
          Complex.I * ((fderiv ℝ (fun w => C w 1) z 1 +
            fderiv ℝ (fun w => C w 0) z Complex.I : ℝ) : ℂ))
      ∀ v w : ℂ,
        (originalNativeMetricLieQuadraticPart R G.metric V).val x (D.symm v) (D.symm w) =
          2 * (B * v * w).re :=
  nativeMetricLieQuadraticPart_inOriginalChart R (originalClosedVectorFieldLocalVariation R) G

/-- The existing conformal-plus-Lie span equals the span formed with the
same native quadratic representatives. -/
theorem conformal_sup_span_originalNativeMetricLie_eq_quadraticPart
    (g : SmoothSurfaceMetric R.toRiemannSurface) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    conformalVerticalTensors (R := R) g ⊔
        Submodule.span ℝ (Set.range (originalNativeMetricLie R g)) =
      conformalVerticalTensors (R := R) g ⊔
        Submodule.span ℝ (Set.range (originalNativeMetricLieQuadraticPart R g)) :=
  conformal_sup_span_nativeMetricLie_eq_quadraticPart R
    (originalClosedVectorFieldLocalVariation R) g

end SmoothSurfaceMetric

end LowDimensionalTopology.Geometry.Teichmuller
