module

public import LowDimensionalTopology.Geometry.Teichmuller.RawMetricGramSmooth
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricChartArea
public import LowDimensionalTopology.Geometry.Auxiliary.Measure.CompatibleMeasure

/-!
# The finite area measure of every original smooth surface metric

The actual Gram densities agree under weighted change of variables, and the
existing compatible-measure construction glues them on the original surface.
Local density bounds and compactness give finiteness. The prescribed map law
in every preferred original chart also determines the measure uniquely.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped Manifold

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Auxiliary.Measure
universe u

/-- Every arbitrary original smooth metric has exactly its prescribed finite
Borel area measure, with the same Gram density in every preferred chart. -/
theorem originalSmoothMetricAreaMeasure {X : Type u} [TopologicalSpace X]
    (R : ClosedRiemannSurface X) (g : SmoothSurfaceMetric R.toRiemannSurface) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI : MeasurableSpace X := borel X
    ∃! μ : Measure X,
      IsFiniteMeasure μ ∧
      ∀ p : X,
        let e : OriginalComplexChart R.toRiemannSurface :=
          ⟨chartAt ℂ p, chart_mem_atlas ℂ p⟩
        let B : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
          fun z => metricGramInChart g e (e.val.symm z)
        Measure.map (e.val : X → ℂ) (μ.restrict e.val.source) =
          ((volume : Measure ℂ).withDensity (fun z =>
            ENNReal.ofReal (Real.sqrt
              (B z 1 1 * B z Complex.I Complex.I - (B z 1 Complex.I) ^ 2)))).restrict e.val.target := by
  let := R.toRiemannAtlas.toChartedSpace
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : Nonempty X := R.nonempty
  let : SecondCountableTopology X := R.secondCountableTopology
  let : CompactSpace X := R.compactSpace
  let e (p : X) : OriginalComplexChart R.toRiemannSurface :=
    ⟨chartAt ℂ p, chart_mem_atlas ℂ p⟩
  have hcover : ⋃ p : X, (e p).val.source = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨x, mem_chart_source ℂ x⟩
  obtain ⟨μ, hμ, hunique⟩ := existsUnique_measure_of_secondCountable_open_cover
    (fun p : X => (e p).val.source) (fun p => (e p).val.open_source) hcover
    (fun p => originalMetricChartArea g (e p))
    (fun p q => originalMetricChartArea_overlap g (e p) (e q))
  have hmap (p : X) : Measure.map (e p).val (μ.restrict (e p).val.source) =
      ((volume : Measure ℂ).withDensity
        (fun z => ENNReal.ofReal (metricAreaDensity g (e p) z))).restrict (e p).val.target := by
    rw [hμ p]
    exact map_openChartMeasure (e p).val _
  let : IsLocallyFiniteMeasure μ := originalMetricChartArea_locallyFinite g μ
    (fun x => ⟨e x, mem_chart_source ℂ x, hmap x⟩)
  refine ⟨μ, ⟨inferInstance, ?_⟩, ?_⟩
  · exact hmap
  · intro ν hν
    apply hunique ν
    intro p
    have he := restrict_eq_openChartMeasure_of_map_eq (e p).val ν
      ((volume : Measure ℂ).withDensity
        (fun z => ENNReal.ofReal (metricAreaDensity g (e p) z))) (hν.2 p)
    exact he.trans (originalMetricChartArea_restrict_source g (e p)).symm

end LowDimensionalTopology.Geometry.Teichmuller
