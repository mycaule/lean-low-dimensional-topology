module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalSmoothMetricAreaMeasure
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreenLocalization
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalTensorL2Pairing
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Scalar integration with the original Gram area measure

The existing preferred-chart map law transports any continuous scalar
function. This is the scalar form of the original tensor coordinate integral.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped Manifold ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreen

open Surfaces
universe u

/-- Continuous scalar integration in a preferred original chart uses exactly
the same prescribed metric-area measure and its actual Gram density. -/
theorem scalar_integral_preferred_chart
    {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (g : SmoothSurfaceMetric R.toRiemannSurface)
    (F : X → ℝ) (hF : Continuous F) (p : X) :
    let := R.toRiemannAtlas.toChartedSpace
    letI : MeasurableSpace X := borel X
    let μ : Measure X := (originalSmoothMetricAreaMeasure R g).exists.choose
    let e : OriginalComplexChart R.toRiemannSurface :=
      ⟨chartAt ℂ p, chart_mem_atlas ℂ p⟩
    (∫ x in e.val.source, F x ∂μ) =
      ∫ z in e.val.target, F (e.val.symm z) * metricAreaDensity g e z := by
  let := R.toRiemannAtlas.toChartedSpace
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let μ : Measure X := (originalSmoothMetricAreaMeasure R g).exists.choose
  let e : OriginalComplexChart R.toRiemannSurface :=
    ⟨chartAt ℂ p, chart_mem_atlas ℂ p⟩
  let f : ℂ → ℝ := fun z => F (e.val.symm z)
  let ρ : ℂ → ℝ := metricAreaDensity g e
  let ν : Measure ℂ := volume.withDensity (fun z => ENNReal.ofReal (ρ z))
  have hmap : Measure.map (e.val : X → ℂ) (μ.restrict e.val.source) =
      ν.restrict e.val.target := (originalSmoothMetricAreaMeasure R g).exists.choose_spec.2 p
  have he : AEMeasurable (e.val : X → ℂ) (μ.restrict e.val.source) :=
    e.val.continuousOn.aemeasurable e.val.open_source.measurableSet
  have hf : ContinuousOn f e.val.target :=
    hF.comp_continuousOn' e.val.symm.continuousOn
  have hfmeas : AEStronglyMeasurable f
      (Measure.map (e.val : X → ℂ) (μ.restrict e.val.source)) := by
    rw [hmap]
    exact hf.aestronglyMeasurable e.val.open_target.measurableSet
  have hmeasρ : AEMeasurable (fun z => ENNReal.ofReal (ρ z))
      (volume.restrict e.val.target) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((metricAreaDensity_continuousOn g e).aemeasurable e.val.open_target.measurableSet)
  have hfinite : ∀ᵐ z ∂volume.restrict e.val.target, ENNReal.ofReal (ρ z) < ∞ :=
    Filter.Eventually.of_forall (fun z => by simp)
  have hweight : (∫ z in e.val.target, f z ∂ν) =
      ∫ z in e.val.target, f z * ρ z := by
    change (∫ z, f z ∂(volume.withDensity
      (fun z => ENNReal.ofReal (ρ z))).restrict e.val.target) = _
    rw [restrict_withDensity e.val.open_target.measurableSet,
      integral_withDensity_eq_integral_toReal_smul₀ hmeasρ hfinite]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun z => by
      change (ENNReal.ofReal (ρ z)).toReal • f z = f z * ρ z
      rw [ENNReal.toReal_ofReal (metricAreaDensity_nonneg g e z)]
      exact mul_comm _ _)
  change (∫ x in e.val.source, F x ∂μ) =
    ∫ z in e.val.target, f z * ρ z
  calc
    (∫ x in e.val.source, F x ∂μ) = ∫ x in e.val.source, f (e.val x) ∂μ := by
      apply setIntegral_congr_fun e.val.open_source.measurableSet
      intro x hx
      change F x = F (e.val.symm (e.val x))
      rw [e.val.left_inv hx]
    _ = ∫ z, f z ∂Measure.map (e.val : X → ℂ) (μ.restrict e.val.source) :=
      (integral_map he hfmeas).symm
    _ = ∫ z in e.val.target, f z ∂ν := by rw [hmap]
    _ = ∫ z in e.val.target, f z * ρ z := hweight

end LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreen
