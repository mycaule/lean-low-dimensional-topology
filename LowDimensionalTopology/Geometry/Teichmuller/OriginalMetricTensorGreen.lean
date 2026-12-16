module

public import LowDimensionalTopology.Geometry.Teichmuller.MetricDualSmoothVectorField
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalClosedMetricTensorGreen
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalSmoothMetricAreaMeasure
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalSmoothMetricTensorDivergence
public import LowDimensionalTopology.Geometry.Teichmuller.MetricLieCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricAreaFullSupport
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Original metric duals and the precise tensor Green consumer

The dual vector field remains in the original tangent bundle. Smoothness is
read in one fixed bundle chart using the inverse of its actual metric form
on the standard complex model. The scalar evaluation uses the existing Hom
bundle operation. The orthogonality result retains an actual Lie producer
and its full coordinate certificate explicitly.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Bundle Filter Set Topology MeasureTheory
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces
universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)

/-- For an actual native Lie producer with the full original coordinate
certificate, its orthogonal tensors are exactly those of zero whole divergence. -/
theorem metricTensorL2Pairing_lie_eq_zero_iff_divergence_zero
    (g : SmoothSurfaceMetric R.toRiemannSurface) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ (ℒ : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X) →
        SmoothSymmetricTwoTensor R),
      (∀ V, HasOriginalMetricLieCoordinates R g V (ℒ V)) →
      ∀ h : SmoothSymmetricTwoTensor R,
        (∀ V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X),
          metricTensorL2Pairing R g h (ℒ V) = 0) ↔
        ∀ x : X, (metricTensorDivergence R g h).toFun x = 0 := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let μ : Measure X := (originalSmoothMetricAreaMeasure R g).exists.choose
  let : CompactSpace X := R.compactSpace
  let : IsFiniteMeasure μ := (originalSmoothMetricAreaMeasure R g).exists.choose_spec.1
  let : Measure.IsOpenPosMeasure μ := originalMetricArea_isOpenPosMeasure R g
  dsimp only
  intro ℒ hℒ h
  constructor
  · intro horth
    let δ := metricTensorDivergence R g h
    obtain ⟨V, hV⟩ := exists_original_metric_dual_smoothVectorField R g δ
    have hg := originalClosedMetricTensorGreen X R g
      V (ℒ V) h (hℒ V)
    rw [horth V] at hg
    have hzI : (∫ x, δ.toFun x (V.toFun x) ∂μ) = 0 := by
      change 0 = -2 * (∫ x, δ.toFun x (V.toFun x) ∂μ) at hg
      linarith
    have hn (x : X) : 0 ≤ δ.toFun x (V.toFun x) := by
      rw [← hV x (V.toFun x)]
      by_cases hz : V.toFun x = 0
      · simp [hz]
      · exact (g.pos x (V.toFun x) hz).le
    have hc : Continuous (fun x => δ.toFun x (V.toFun x)) :=
      (contMDiff_original_covector_vectorField_apply R δ V).continuous
    have hi : Integrable (fun x => δ.toFun x (V.toFun x)) μ := by
      have hu : IntegrableOn (fun x => δ.toFun x (V.toFun x)) Set.univ μ :=
        ContinuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ hc.continuousOn
      simpa only [IntegrableOn, Measure.restrict_univ] using hu
    have hae : (fun x => δ.toFun x (V.toFun x)) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg hn hi).mp hzI
    have hp : (fun x => δ.toFun x (V.toFun x)) = 0 :=
      (hc.ae_eq_iff_eq μ continuous_zero).mp hae
    intro x
    have hz : δ.toFun x (V.toFun x) = 0 := congrFun hp x
    have hVz : V.toFun x = 0 := by
      by_contra hne
      have hpos := g.pos x (V.toFun x) hne
      rw [hV x (V.toFun x)] at hpos
      exact (ne_of_gt hpos) hz
    ext w
    change δ.toFun x w = 0
    rw [← hV x w, hVz, map_zero, zero_apply]
  · intro hzero V
    rw [originalClosedMetricTensorGreen X R g V (ℒ V) h (hℒ V)]
    have hf : (fun x => (metricTensorDivergence R g h).toFun x (V.toFun x)) = 0 := by
      funext x
      exact congrArg (fun α : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℝ => α (V.toFun x)) (hzero x)
    rw [hf, integral_zero' X ℝ, mul_zero]

end LowDimensionalTopology.Geometry.Teichmuller
