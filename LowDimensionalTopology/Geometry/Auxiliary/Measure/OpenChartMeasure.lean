module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Transporting a local measure through an open chart

Only the source and target of the chart enter the measure. Its arbitrary
totalization outside those sets is irrelevant to the two inverse map laws.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory

namespace LowDimensionalTopology.Geometry.Auxiliary.Measure

universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

theorem measurableSet_chart_image_inter_source (e : OpenPartialHomeomorph X Y)
    {s : Set X} (hs : MeasurableSet s) : MeasurableSet (e '' (s ∩ e.source)) := by
  have h := e.isOpenEmbedding_restrict.measurableEmbedding.measurableSet_image.mpr
    (hs.preimage (measurable_subtype_coe : Measurable (Subtype.val : e.source → X)))
  convert h using 1
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxs⟩, rfl⟩
    exact ⟨⟨x, hxs⟩, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.val, ⟨hx, x.property⟩, rfl⟩

theorem measurableSet_chart_preimage_inter_source (e : OpenPartialHomeomorph X Y)
    {s : Set Y} (hs : MeasurableSet s) : MeasurableSet (e ⁻¹' s ∩ e.source) := by
  have he : e.symm '' (s ∩ e.target) = e ⁻¹' s ∩ e.source := by
    ext x
    constructor
    · rintro ⟨y, ⟨hys, hyt⟩, rfl⟩
      exact ⟨by simpa only [mem_preimage, e.right_inv hyt] using hys, e.map_target hyt⟩
    · rintro ⟨hxs, hxe⟩
      exact ⟨e x, ⟨hxs, e.map_source hxe⟩, e.left_inv hxe⟩
  rw [← he]
  exact measurableSet_chart_image_inter_source e.symm hs

/-- A target measure transported back to the genuine source of an open chart. -/
def openChartMeasure (e : OpenPartialHomeomorph X Y) (ν : Measure Y) : Measure X :=
  Measure.map e.symm (ν.restrict e.target)

theorem openChartMeasure_apply (e : OpenPartialHomeomorph X Y) (ν : Measure Y)
    {s : Set X} (hs : MeasurableSet s) :
    openChartMeasure e ν s = ν (e '' (s ∩ e.source)) := by
  have hinv : AEMeasurable (e.symm : Y → X) (ν.restrict e.target) :=
    e.symm.continuousOn.aemeasurable e.open_target.measurableSet
  rw [openChartMeasure, Measure.map_apply_of_aemeasurable hinv hs,
    Measure.restrict_apply' e.open_target.measurableSet]
  congr 1
  ext y
  constructor
  · rintro ⟨hy, hyt⟩
    exact ⟨e.symm y, ⟨hy, e.map_target hyt⟩, e.right_inv hyt⟩
  · rintro ⟨x, ⟨hxs, hxe⟩, rfl⟩
    exact ⟨by simpa only [mem_preimage, e.left_inv hxe] using hxs, e.map_source hxe⟩

theorem openChartMeasure_restrict_source (e : OpenPartialHomeomorph X Y) (ν : Measure Y) :
    (openChartMeasure e ν).restrict e.source = openChartMeasure e ν := by
  apply Measure.ext
  intro s hs
  rw [Measure.restrict_apply hs,
    openChartMeasure_apply e ν (hs.inter e.open_source.measurableSet),
    openChartMeasure_apply e ν hs]
  simp only [inter_assoc, inter_self]

/-- Mapping the transported measure back through the same chart recovers
the actual target restriction. -/
theorem map_openChartMeasure (e : OpenPartialHomeomorph X Y) (ν : Measure Y) :
    Measure.map e ((openChartMeasure e ν).restrict e.source) = ν.restrict e.target := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply_of_aemeasurable
      (e.continuousOn.aemeasurable e.open_source.measurableSet) hs,
    Measure.restrict_apply' e.open_source.measurableSet,
    openChartMeasure_apply e ν (measurableSet_chart_preimage_inter_source e hs),
    Measure.restrict_apply hs]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨⟨hxs, hxe⟩, _⟩, rfl⟩
    exact ⟨hxs, e.map_source hxe⟩
  · rintro ⟨hys, hyt⟩
    refine ⟨e.symm y, ⟨⟨?_, e.map_target hyt⟩, e.map_target hyt⟩, e.right_inv hyt⟩
    simpa only [mem_preimage, e.right_inv hyt] using hys

/-- The chart map law determines the original measure on the whole source. -/
theorem restrict_eq_openChartMeasure_of_map_eq
    (e : OpenPartialHomeomorph X Y) (μ : Measure X) (ν : Measure Y)
    (h : Measure.map e (μ.restrict e.source) = ν.restrict e.target) :
    μ.restrict e.source = openChartMeasure e ν := by
  have he : AEMeasurable e (μ.restrict e.source) :=
    e.continuousOn.aemeasurable e.open_source.measurableSet
  have hinv : AEMeasurable e.symm (Measure.map e (μ.restrict e.source)) := by
    rw [h]
    exact e.symm.continuousOn.aemeasurable e.open_target.measurableSet
  have hid : e.symm ∘ e =ᵐ[μ.restrict e.source] id := by
    filter_upwards [ae_restrict_mem e.open_source.measurableSet] with x hx
    exact e.left_inv hx
  unfold openChartMeasure
  rw [← h, AEMeasurable.map_map_of_aemeasurable hinv he, Measure.map_congr hid, Measure.map_id]

end LowDimensionalTopology.Geometry.Auxiliary.Measure
