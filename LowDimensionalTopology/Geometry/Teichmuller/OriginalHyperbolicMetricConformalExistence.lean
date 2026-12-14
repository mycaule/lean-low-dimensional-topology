module

public import LowDimensionalTopology.Geometry.Teichmuller.DiscCoverGaussianCurvature
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGaussianCurvature
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGaussianCurvatureCovariance
public import LowDimensionalTopology.Geometry.Teichmuller.RawMetricEquivalence
public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.Closed

/-!
# A hyperbolic metric in the conformal class of an arbitrary native metric

Uniformization is applied to the actual complex structure induced by the
given positive metric. The Poincaré metric on that surface is pulled back
along the same isothermal marking, preserving all original tangent slots.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces
universe u

/-- Every smooth positive metric on the same closed surface of genus greater
than one is identity-conformal to a native metric of Gaussian curvature
minus one. The complex structure used for uniformization is induced by the
supplied metric. -/
theorem exists_originalHyperbolicMetric_conformal
    {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (hreg : Unproved.Quasiconformal.SmoothCompactBeltramiRegularity)
    (hcurv : Unproved.Teichmuller.OriginalSmoothMetricGaussianCurvature.{u})
    {genus : ℕ} (hgenus : R.HasGenus genus) (hg : 1 < genus)
    (g : SmoothSurfaceMetric R.toRiemannSurface) :
    ∃ h : SmoothSurfaceMetric R.toRiemannSurface,
      h ∈ curvatureMinusOneMetrics R hreg hcurv ∧
        IsRawMetricConformal g h (SmoothSurfaceEquiv.refl R.toRiemannSurface) := by
  let S := rawMetricIsothermalClosedSurface R hreg g
  let f : SmoothSurfaceEquiv R.toRiemannSurface S.toRiemannSurface :=
    rawMetricIsothermalMarking R.toRiemannSurface hreg g
  have hSgenus : S.HasGenus genus := by
    obtain ⟨e⟩ := hgenus
    exact ⟨(Homeomorph.ulift : ULift.{0} X ≃ₜ X).trans e⟩
  let M : HyperbolicSurfaceModel S.toRiemannSurface :=
    (S.hyperbolicOfGenusGeTwo hg hSgenus).model
  let G := discCoverAtlasInducedMetric M
  let h := SmoothSurfaceMetric.pullback f G.metric
  refine ⟨h, ?_, ?_⟩
  · intro x
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    let := S.toRiemannAtlas.toChartedSpace
    let := S.toRiemannAtlas.isRealManifold
    let y := f.toHomeomorph x
    let c : OriginalComplexChart S.toRiemannSurface :=
      ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩
    have hc : y ∈ c.val.source := mem_chart_source ℂ y
    have hz : c.val y ∈ c.val.target := c.val.map_source hc
    have hcoord := originalMetricGaussianCurvatureCovariance X R hreg h
      (metricGaussianCurvature R hreg hcurv h)
      (metricGaussianCurvature_spec R hreg hcurv h).2 S.toRiemannSurface f G
      (fun a v w => (SmoothSurfaceMetric.pullback_inner f G.metric a v w).symm)
      c (c.val y) hz
    have hvalue := G.gaussianCurvature_coordinate_formula c (c.val y) hz
    rw [c.val.left_inv hc] at hcoord hvalue
    have hback : (SmoothSurfaceEquiv.symm f).toHomeomorph y = x :=
      f.toHomeomorph.symm_apply_apply x
    rw [hback] at hcoord
    calc
      metricGaussianCurvature R hreg hcurv h x = G.gaussianCurvature y :=
        hcoord.trans hvalue.symm
      _ = -1 := discCoverAtlasInducedMetric_gaussianCurvature M y
  · change RawMetricConformal R g h 1
    apply (rawMetricConformal_one_iff_beltrami_eq R g h).mpr
    intro e x hx
    calc
      metricBeltramiInOriginalChart g e x hx = f.rawBeltramiCoefficient e (e.val x) :=
        rawMetricIsothermalMarking_metricBeltrami R.toRiemannSurface hreg g e x hx
      _ = metricBeltramiInOriginalChart h e x hx :=
        (pullback_metricBeltrami_eq_marking f
          (rawMetricIsothermalMarking_preservesComplexOrientation R.toRiemannSurface hreg g)
          G e x hx).symm

end LowDimensionalTopology.Geometry.Teichmuller
