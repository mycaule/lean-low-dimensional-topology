module

public import LowDimensionalTopology.Geometry.Quasiconformal.SmoothCompactBeltramiRegularity
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHyperbolicMetricConformalExistence
public import LowDimensionalTopology.Geometry.Teichmuller.AtlasMetricGaussianRigidity
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGaussianCurvature
public import LowDimensionalTopology.Geometry.Teichmuller.RawMetricEquivalence
public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.Closed

/-!
# The unique hyperbolic representative of an original metric conformal class

The same identity-conformal metrics become compatible metrics on the actual
complex structure induced by one of them. Gaussian covariance and compact
conformal rigidity identify their full tensors. Together with existence this
proves the normalization statement on the unchanged original surface.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces
universe u

private theorem realization_gaussianCurvature_neg_one
    {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (g : SmoothSurfaceMetric R.toRiemannSurface)
    (hg : g ∈ curvatureMinusOneMetrics R)
    (S : RiemannSurface (ULift.{0} X)) (f : SmoothSurfaceEquiv R.toRiemannSurface S)
    (G : AtlasInducedMetric S)
    (hmetric :
      let := R.toRiemannAtlas.toChartedSpace
      let := R.toRiemannAtlas.isRealManifold
      let := S.toRiemannAtlas.toChartedSpace
      let := S.toRiemannAtlas.isRealManifold
      ∀ (x : X) (v w : RealSurfaceTangent R.toRiemannSurface x),
        G.metric.inner (f.toHomeomorph x)
            (surfaceDifferential R.toRiemannSurface S f x v)
            (surfaceDifferential R.toRiemannSurface S f x w) = g.inner x v w) :
    ∀ y, G.gaussianCurvature y = -1 := by
  intro y
  let := S.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.isRealManifold
  let e : OriginalComplexChart S := ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩
  have he : y ∈ e.val.source := mem_chart_source ℂ y
  have hz : e.val y ∈ e.val.target := e.val.map_source he
  have hcoord := originalMetricGaussianCurvatureCovariance X R g
    (metricGaussianCurvature R g)
    (metricGaussianCurvature_spec R g).2 S f G hmetric e (e.val y) hz
  have hvalue := G.gaussianCurvature_coordinate_formula e (e.val y) hz
  rw [e.val.left_inv he] at hcoord hvalue
  exact (hvalue.trans hcoord.symm).trans (hg _)

private theorem curvatureMinusOne_eq_of_identity_conformal
    {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (g h : SmoothSurfaceMetric R.toRiemannSurface)
    (hg : g ∈ curvatureMinusOneMetrics R)
    (hh : h ∈ curvatureMinusOneMetrics R)
    (hconf : IsRawMetricConformal g h (SmoothSurfaceEquiv.refl R.toRiemannSurface)) :
    g = h := by
  let S := rawMetricIsothermalClosedSurface R g
  let f : SmoothSurfaceEquiv R.toRiemannSurface S.toRiemannSurface :=
    rawMetricIsothermalMarking R.toRiemannSurface g
  let j := SmoothSurfaceEquiv.symm f
  let G : AtlasInducedMetric S.toRiemannSurface :=
    rawMetricIsothermalTargetMetric R.toRiemannSurface g
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  let := S.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.isRealManifold
  obtain ⟨φ, hφ, hform⟩ := hconf
  have hscale (x : X) (v w : RealSurfaceTangent R.toRiemannSurface x) :
      h.inner x v w = Real.exp (φ x) * g.inner x v w := by
    have h₀ := hform x v w
    change h.inner x
      (surfaceDifferential _ _ (SmoothSurfaceEquiv.refl R.toRiemannSurface) x v)
      (surfaceDifferential _ _ (SmoothSurfaceEquiv.refl R.toRiemannSurface) x w) = _ at h₀
    simpa only [surfaceDifferential_refl_apply] using h₀
  have hψ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (φ ∘ j.toHomeomorph) :=
    hφ.comp j.contMDiff_toFun
  have hexp : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞
      (fun y => Real.exp (φ (j.toHomeomorph y))) := by
    intro y
    exact Real.contDiff_exp.contDiffAt.comp_contMDiffAt (hψ y)
  let H : AtlasInducedMetric S.toRiemannSurface :=
    { metric := SmoothSurfaceMetric.pullback j h
      density := fun e y => Real.exp (φ (j.toHomeomorph y)) * G.density e y
      density_smooth := fun e => hexp.contMDiffOn.mul (G.density_smooth e)
      density_pos := fun e y hy => mul_pos (Real.exp_pos _) (G.density_pos e y hy)
      inner_eq := by
        intro e y hy a b
        rw [SmoothSurfaceMetric.pullback_inner, hscale]
        change Real.exp (φ (j.toHomeomorph y)) * G.metric.inner y a b = _
        rw [G.inner_eq e y hy]
        ring }
  have hf : SmoothSurfaceEquiv.trans f j = SmoothSurfaceEquiv.refl R.toRiemannSurface :=
    Diffeomorph.self_trans_symm f
  have hGpull (x : X) (v w : RealSurfaceTangent R.toRiemannSurface x) :
      (SmoothSurfaceMetric.pullback f G.metric).inner x v w = g.inner x v w :=
    rawMetricIsothermalTargetMetric_pullback_inner R.toRiemannSurface g x v w
  have hHpull (x : X) (v w : RealSurfaceTangent R.toRiemannSurface x) :
      (SmoothSurfaceMetric.pullback f H.metric).inner x v w = h.inner x v w := by
    change (SmoothSurfaceMetric.pullback f (SmoothSurfaceMetric.pullback j h)).inner x v w = _
    rw [← SmoothSurfaceMetric.pullback_trans_inner, hf, SmoothSurfaceMetric.pullback_refl_inner]
  have hGK := realization_gaussianCurvature_neg_one R g hg
    S.toRiemannSurface f G (fun x v w =>
      (SmoothSurfaceMetric.pullback_inner f G.metric x v w).symm.trans (hGpull x v w))
  have hHK := realization_gaussianCurvature_neg_one R h hh
    S.toRiemannSurface f H (fun x v w =>
      (SmoothSurfaceMetric.pullback_inner f H.metric x v w).symm.trans (hHpull x v w))
  have heq := atlasMetric_inner_eq_of_gaussianCurvature_neg_one S G H hGK hHK
  have hfull (x : X) (v w : RealSurfaceTangent R.toRiemannSurface x) :
      g.inner x v w = h.inner x v w := by
    calc
      g.inner x v w = (SmoothSurfaceMetric.pullback f G.metric).inner x v w :=
        (hGpull x v w).symm
      _ = (SmoothSurfaceMetric.pullback f H.metric).inner x v w := by
        rw [SmoothSurfaceMetric.pullback_inner, SmoothSurfaceMetric.pullback_inner]
        exact heq _ _ _
      _ = h.inner x v w := hHpull x v w
  have hinner : g.inner = h.inner := by
    funext x
    ext v w
    exact hfull x v w
  cases g
  cases h
  cases hinner
  rfl

/-- Every original smooth positive metric on a closed higher-genus surface
has exactly one identity-conformal native metric of Gaussian curvature
minus one. -/
theorem originalHyperbolicMetricConformalNormalization :
    ∀ (X : Type u) [TopologicalSpace X] (R : ClosedRiemannSurface X)
        (genus : ℕ), R.HasGenus genus → 1 < genus →
      ∀ g : SmoothSurfaceMetric R.toRiemannSurface,
        ∃! h : SmoothSurfaceMetric R.toRiemannSurface,
          h ∈ curvatureMinusOneMetrics R ∧
            IsRawMetricConformal g h (SmoothSurfaceEquiv.refl R.toRiemannSurface) := by
  intro X _ R genus hgenus hg g
  obtain ⟨h, hh, hconf⟩ := exists_originalHyperbolicMetric_conformal R hgenus hg g
  refine ⟨h, ⟨hh, hconf⟩, ?_⟩
  intro k hk
  have hkh : IsRawMetricConformal k h (SmoothSurfaceEquiv.refl R.toRiemannSurface) := by
    apply (rawMetricConformal_one_iff_beltrami_eq R k h).mpr
    intro e x hx
    exact ((rawMetricConformal_one_iff_beltrami_eq R g k).mp hk.2 e x hx).symm.trans
      ((rawMetricConformal_one_iff_beltrami_eq R g h).mp hconf e x hx)
  exact curvatureMinusOne_eq_of_identity_conformal R k h hk.1 hh hkh

end LowDimensionalTopology.Geometry.Teichmuller
