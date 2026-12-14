module

public import LowDimensionalTopology.Geometry.Quasiconformal.SmoothCompactBeltramiRegularity
public import LowDimensionalTopology.Geometry.Teichmuller.RawMetricIsothermalRealization

/-!
# Existence of the complex structure induced by an original smooth metric

The existing isothermal construction now receives the proved elliptic
regularity theorem. Its actual target atlas and positive smooth marking
recover the whole original metric on all original tangent vectors, and
their coefficient identity holds in every original chart.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces
universe u
variable {X : Type u} [TopologicalSpace X]

/-- Every original smooth metric produces a compatible complex surface on
the canonical homeomorphic copy, a positive smooth marking equal to that
copy map, and an atlas-induced target metric whose pullback recovers the
original metric on every tangent pair. All original chart coefficients
agree with those of the same marking. -/
theorem exists_rawMetric_isothermal_realization (R : RiemannSurface X)
    (g : SmoothSurfaceMetric R) :
    ∃ (S : RiemannSurface (ULift.{0} X)) (f : SmoothSurfaceEquiv R S)
      (h : AtlasInducedMetric S),
      f.toHomeomorph = (Homeomorph.ulift : ULift.{0} X ≃ₜ X).symm ∧
      PreservesComplexOrientation R.toRiemannAtlas S.toRiemannAtlas f.toHomeomorph ∧
      (let := R.toRiemannAtlas.toChartedSpace
       let := R.toRiemannAtlas.isRealManifold
       ∀ (x : X) (v t : RealSurfaceTangent R x),
         (SmoothSurfaceMetric.pullback f h.metric).inner x v t = g.inner x v t) ∧
      ∀ (e : OriginalComplexChart R) (x : X) (hx : x ∈ e.val.source),
        metricBeltramiInOriginalChart g e x hx = f.rawBeltramiCoefficient e (e.val x) := by
  let hreg := Quasiconformal.smoothCompactBeltramiRegularity
  refine ⟨rawMetricIsothermalSurface R hreg g, rawMetricIsothermalMarking R hreg g,
    rawMetricIsothermalTargetMetric R hreg g,
    rawMetricIsothermalMarking_toHomeomorph R hreg g,
    rawMetricIsothermalMarking_preservesComplexOrientation R hreg g, ?_, ?_⟩
  · exact fun x v t => rawMetricIsothermalTargetMetric_pullback_inner R hreg g x v t
  · exact fun e x hx => rawMetricIsothermalMarking_metricBeltrami R hreg g e x hx

end LowDimensionalTopology.Geometry.Teichmuller
