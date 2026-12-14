module

public import LowDimensionalTopology.Geometry.Teichmuller.RawMetricAreaDensity
public import LowDimensionalTopology.Geometry.Auxiliary.Measure.OpenChartMeasure
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Compatible original metric area measures on chart sources

The actual Gram density and the weighted change-of-variables theorem give
exact agreement of the local measures on every original chart overlap.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Auxiliary.Measure
universe u
variable {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {R : RiemannSurface X}

/-- The same original metric's local area, transported through an actual chart. -/
def originalMetricChartArea (g : SmoothSurfaceMetric R) (e : OriginalComplexChart R) : Measure X :=
  openChartMeasure e.val ((volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (metricAreaDensity g e z)))

theorem originalMetricChartArea_apply (g : SmoothSurfaceMetric R)
    (e : OriginalComplexChart R) {s : Set X} (hs : MeasurableSet s) :
    originalMetricChartArea g e s =
      ((volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (metricAreaDensity g e z)))
        (e.val '' (s ∩ e.val.source)) :=
  openChartMeasure_apply e.val _ hs

theorem originalMetricChartArea_restrict_source (g : SmoothSurfaceMetric R)
    (e : OriginalComplexChart R) :
    (originalMetricChartArea g e).restrict e.val.source = originalMetricChartArea g e :=
  openChartMeasure_restrict_source e.val _

/-- Weighted change of variables for the actual Gram density, on any
measurable subset of an original chart overlap. -/
theorem originalMetricChartArea_eq_on_overlap (g : SmoothSurfaceMetric R)
    (e f : OriginalComplexChart R) {s : Set X} (hs : MeasurableSet s)
    (he : s ⊆ e.val.source) (hf : s ⊆ f.val.source) :
    originalMetricChartArea g e s = originalMetricChartArea g f s := by
  let F := e.val.symm.trans f.val
  let t := e.val '' s
  have ht : MeasurableSet t := by
    simpa only [inter_eq_left.mpr he] using measurableSet_chart_image_inter_source e.val hs
  have htf : t ⊆ F.source := by
    rintro z ⟨x, hx, rfl⟩
    refine ⟨e.val.map_source (he hx), ?_⟩
    change e.val.symm (e.val x) ∈ f.val.source
    rw [e.val.left_inv (he hx)]
    exact hf hx
  have himage : F '' t = f.val '' s := by
    ext w
    constructor
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      change f.val x = f.val (e.val.symm (e.val x))
      rw [e.val.left_inv (he hx)]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨e.val x, ⟨x, hx, rfl⟩, ?_⟩
      change f.val (e.val.symm (e.val x)) = f.val x
      rw [e.val.left_inv (he hx)]
  have hft : MeasurableSet (f.val '' s) := by
    simpa only [inter_eq_left.mpr hf] using measurableSet_chart_image_inter_source f.val hs
  have hd (z : ℂ) (hz : z ∈ t) :
      HasFDerivWithinAt F (fderiv ℝ F z) t z :=
    (((R.toRiemannAtlas.compatible e.val e.property f.val f.property z
      (htf hz)).differentiableAt.restrictScalars ℝ).hasFDerivAt).hasFDerivWithinAt
  rw [originalMetricChartArea_apply g e hs, originalMetricChartArea_apply g f hs,
    inter_eq_left.mpr he, inter_eq_left.mpr hf,
    withDensity_apply _ ht, withDensity_apply _ hft, ← himage,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ht hd (F.injOn.mono htf)]
  apply setLIntegral_congr_fun ht
  intro z hz
  change ENNReal.ofReal (metricAreaDensity g e z) =
    ENNReal.ofReal |(fderiv ℝ F z).det| * ENNReal.ofReal (metricAreaDensity g f (F z))
  rw [metricAreaDensity_change_coordinates g e f z (htf hz),
    ENNReal.ofReal_mul (metricAreaDensity_nonneg g f (F z))]
  exact mul_comm _ _

/-- The local measures agree on the whole overlap; no connectedness
restriction on that overlap is needed. -/
theorem originalMetricChartArea_overlap (g : SmoothSurfaceMetric R)
    (e f : OriginalComplexChart R) :
    (originalMetricChartArea g e).restrict (e.val.source ∩ f.val.source) =
      (originalMetricChartArea g f).restrict (e.val.source ∩ f.val.source) := by
  apply Measure.ext
  intro s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  exact originalMetricChartArea_eq_on_overlap g e f
    (hs.inter (e.val.open_source.inter f.val.open_source).measurableSet)
    (fun _ hx => hx.2.1) (fun _ hx => hx.2.2)

/-- A measure with the genuine local Gram-density map law is locally finite.
Continuity bounds that density on a small coordinate ball. -/
theorem originalMetricChartArea_locallyFinite (g : SmoothSurfaceMetric R) (μ : Measure X)
    (hloc : ∀ x : X, ∃ e : OriginalComplexChart R, x ∈ e.val.source ∧
      Measure.map e.val (μ.restrict e.val.source) =
        ((volume : Measure ℂ).withDensity
          (fun z => ENNReal.ofReal (metricAreaDensity g e z))).restrict e.val.target) :
    IsLocallyFiniteMeasure μ := by
  constructor
  intro x
  obtain ⟨e, hx, hmap⟩ := hloc x
  let z := e.val x
  let ρ := metricAreaDensity g e
  let ν := (volume : Measure ℂ).withDensity (fun w => ENNReal.ofReal (ρ w))
  have hz : z ∈ e.val.target := e.val.map_source hx
  have hρ : ContinuousAt ρ z := (metricAreaDensity_continuousOn g e).continuousAt
    (e.val.open_target.mem_nhds hz)
  have hupper : ∀ᶠ w in 𝓝 z, ρ w < ρ z + 1 :=
    hρ.eventually (isOpen_Iio.mem_nhds (lt_add_one (ρ z)))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (e.val.open_target.mem_nhds hz) hupper)
  have hbt : ball z r ⊆ e.val.target := fun w hw => (hball hw).1
  have hν : ν (ball z r) < ∞ := by
    have hbound : ν (ball z r) ≤
        ENNReal.ofReal (ρ z + 1) * (volume : Measure ℂ) (ball z r) := by
      change (volume : Measure ℂ).withDensity (fun w => ENNReal.ofReal (ρ w)) (ball z r) ≤ _
      rw [withDensity_apply _ measurableSet_ball, ← setLIntegral_const]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
      exact ENNReal.ofReal_le_ofReal (hball hw).2.le
    exact hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
  let U : Set X := e.val ⁻¹' ball z r ∩ e.val.source
  have hU : IsOpen U := by
    simpa only [U, inter_comm] using
      e.val.isOpen_inter_preimage (show IsOpen (ball z r) from isOpen_ball)
  have hxU : x ∈ U := ⟨mem_ball_self hr, hx⟩
  refine ⟨U, hU.mem_nhds hxU, ?_⟩
  have hval := congrArg (fun ξ : Measure ℂ => ξ (ball z r)) hmap
  rw [Measure.map_apply_of_aemeasurable
      (e.val.continuousOn.aemeasurable e.val.open_source.measurableSet) measurableSet_ball,
    Measure.restrict_apply' e.val.open_source.measurableSet,
    Measure.restrict_apply' e.val.open_target.measurableSet, inter_eq_left.mpr hbt] at hval
  exact hval.trans_lt hν

end LowDimensionalTopology.Geometry.Teichmuller
