module

public import LowDimensionalTopology.Geometry.Teichmuller.AtlasMetricDensityTransitions
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.ConformalLaplacian

/-!
# Smooth Gaussian curvature of an atlas-induced metric

The actual positive metric densities give the local expression
`-Δ log ρ / (2ρ)`. Their transition law and the local conformal Laplacian
chain rule prove equality on every genuine chart overlap. Local equality
then gives a smooth function on the unchanged surface carrier.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology InnerProductSpace
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Auxiliary.Analysis

universe u
variable {X : Type u} [TopologicalSpace X] {R : RiemannSurface X}

namespace AtlasInducedMetric

/-- The actual density pulled to the target of an original chart. -/
def coordinateDensity (G : AtlasInducedMetric R) (e : OriginalComplexChart R) : ℂ → ℝ :=
  fun z => G.density e (e.val.symm z)

theorem coordinateDensity_pos (G : AtlasInducedMetric R) (e : OriginalComplexChart R)
    {z : ℂ} (hz : z ∈ e.val.target) : 0 < G.coordinateDensity e z :=
  G.density_pos e (e.val.symm z) (e.val.map_target hz)

theorem coordinateDensity_contDiffOn (G : AtlasInducedMetric R)
    (e : OriginalComplexChart R) :
    ContDiffOn ℝ ∞ (G.coordinateDensity e) e.val.target := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  have hi : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.val.symm e.val.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas e.property)
  exact contMDiffOn_iff_contDiffOn.1
    ((G.density_smooth e).comp hi (fun z hz => e.val.map_target hz))

/-- The logarithm in the ordinary Gaussian curvature formula. -/
def coordinateLogDensity (G : AtlasInducedMetric R) (e : OriginalComplexChart R) : ℂ → ℝ :=
  fun z => Real.log (G.coordinateDensity e z)

theorem coordinateLogDensity_contDiffOn (G : AtlasInducedMetric R)
    (e : OriginalComplexChart R) :
    ContDiffOn ℝ ∞ (G.coordinateLogDensity e) e.val.target :=
  (G.coordinateDensity_contDiffOn e).log fun _ hz => (G.coordinateDensity_pos e hz).ne'

/-- The Gaussian curvature expression in one actual original chart. -/
def coordinateGaussianCurvature (G : AtlasInducedMetric R)
    (e : OriginalComplexChart R) : ℂ → ℝ :=
  fun z => -Laplacian.laplacian (G.coordinateLogDensity e) z /
    (2 * G.coordinateDensity e z)

theorem coordinateGaussianCurvature_contDiffOn (G : AtlasInducedMetric R)
    (e : OriginalComplexChart R) :
    ContDiffOn ℝ ∞ (G.coordinateGaussianCurvature e) e.val.target := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ (G.coordinateLogDensity e)) e.val.target :=
    (G.coordinateLogDensity_contDiffOn e).fderiv_of_isOpen e.val.open_target (by simp)
  have hDD : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ (G.coordinateLogDensity e)))
      e.val.target := hD.fderiv_of_isOpen e.val.open_target (by simp)
  have hL : ContDiffOn ℝ ∞ (Laplacian.laplacian (G.coordinateLogDensity e))
      e.val.target := by
    simpa only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
      iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using
      ((hDD.clm_apply (contDiffOn_const (c := (1 : ℂ)))).clm_apply
        (contDiffOn_const (c := (1 : ℂ)))).add
        ((hDD.clm_apply (contDiffOn_const (c := Complex.I))).clm_apply
          (contDiffOn_const (c := Complex.I)))
  exact hL.neg.fun_div ((contDiffOn_const (c := (2 : ℝ))).mul
    (G.coordinateDensity_contDiffOn e))
    fun z hz => mul_ne_zero (by norm_num) (G.coordinateDensity_pos e hz).ne'

/-- The logarithmic formula has identical values on actual chart overlaps. -/
theorem coordinateGaussianCurvature_change (G : AtlasInducedMetric R)
    (e f : OriginalComplexChart R) (z : ℂ)
    (hz : z ∈ (e.val.symm.trans f.val).source) :
    G.coordinateGaussianCurvature e z =
      G.coordinateGaussianCurvature f ((e.val.symm.trans f.val) z) := by
  let F := e.val.symm.trans f.val
  let H : ℂ → ℝ := fun w => 2 * Real.log ‖deriv F w‖
  have hF : AnalyticAt ℂ F z :=
    R.toRiemannAtlas.compatible e.val e.property f.val f.property z hz
  have hFz : F z ∈ f.val.target := f.val.map_source hz.2
  have hLf : ContDiffAt ℝ 2 (G.coordinateLogDensity f) (F z) :=
    ((G.coordinateLogDensity_contDiffOn f).contDiffAt
      (f.val.open_target.mem_nhds hFz)).of_le (by simp)
  have hH : HarmonicAt H z := harmonicAt_log_norm_chart_transition_deriv e f z hz
  have hlog : G.coordinateLogDensity e =ᶠ[𝓝 z]
      ((fun w => G.coordinateLogDensity f (F w)) + H) := by
    filter_upwards [F.open_source.mem_nhds hz] with w hw
    have hxe : e.val.symm w ∈ e.val.source := e.val.map_target hw.1
    have hxf : e.val.symm w ∈ f.val.source := hw.2
    have h := G.log_density_change_coordinates e f (e.val.symm w) hxe hxf
    simpa only [coordinateLogDensity, coordinateDensity, Pi.add_apply, H, F,
      OpenPartialHomeomorph.trans_apply, e.val.right_inv hw.1, f.val.left_inv hxf] using h
  have hcomp : ContDiffAt ℝ 2 (fun w => G.coordinateLogDensity f (F w)) z :=
    hLf.comp z (hF.contDiffAt.restrict_scalars ℝ)
  have hzero : Laplacian.laplacian H z = 0 := hH.2.self_of_nhds
  have hLap : Laplacian.laplacian (G.coordinateLogDensity e) z =
      ‖deriv F z‖ ^ 2 * Laplacian.laplacian (G.coordinateLogDensity f) (F z) := by
    calc
      _ = Laplacian.laplacian ((fun w => G.coordinateLogDensity f (F w)) + H) z :=
        (laplacian_congr_nhds hlog).self_of_nhds
      _ = Laplacian.laplacian (fun w => G.coordinateLogDensity f (F w)) z +
          Laplacian.laplacian H z := hcomp.laplacian_add hH.1
      _ = _ := by rw [laplacian_comp_analyticAt hLf hF, hzero, add_zero]
  have hρ : G.coordinateDensity e z = G.coordinateDensity f (F z) * ‖deriv F z‖ ^ 2 := by
    have h := G.density_change_coordinates e f (e.val.symm z)
      (e.val.map_target hz.1) hz.2
    have hinv : f.val.symm (F z) = e.val.symm z := by
      change f.val.symm (f.val (e.val.symm z)) = e.val.symm z
      exact f.val.left_inv hz.2
    change G.density e (e.val.symm z) = G.density f (f.val.symm (F z)) * ‖deriv F z‖ ^ 2
    rw [hinv]
    simpa only [e.val.right_inv hz.1] using h
  change -Laplacian.laplacian (G.coordinateLogDensity e) z /
      (2 * G.coordinateDensity e z) =
    -Laplacian.laplacian (G.coordinateLogDensity f) (F z) /
      (2 * G.coordinateDensity f (F z))
  apply (div_eq_div_iff
    (mul_ne_zero (by norm_num) (G.coordinateDensity_pos e hz.1).ne')
    (mul_ne_zero (by norm_num) (G.coordinateDensity_pos f hFz).ne')).2
  rw [hLap, hρ]
  ring

/-- Choose a chart only to define the intrinsic scalar; the overlap theorem
proves the result equals every actual coordinate formula. -/
def gaussianCurvature (G : AtlasInducedMetric R) (x : X) : ℝ :=
  G.coordinateGaussianCurvature
    ⟨(R.cover x).choose, (R.cover x).choose_spec.1⟩ ((R.cover x).choose x)

theorem gaussianCurvature_eq_coordinate (G : AtlasInducedMetric R)
    (e : OriginalComplexChart R) (x : X) (hx : x ∈ e.val.source) :
    G.gaussianCurvature x = G.coordinateGaussianCurvature e (e.val x) := by
  let c : OriginalComplexChart R := ⟨(R.cover x).choose, (R.cover x).choose_spec.1⟩
  have hc : x ∈ c.val.source := (R.cover x).choose_spec.2
  have hz : c.val x ∈ (c.val.symm.trans e.val).source := by
    refine ⟨c.val.map_source hc, ?_⟩
    change c.val.symm (c.val x) ∈ e.val.source
    rwa [c.val.left_inv hc]
  change G.coordinateGaussianCurvature c (c.val x) = G.coordinateGaussianCurvature e (e.val x)
  simpa only [OpenPartialHomeomorph.trans_apply, c.val.left_inv hc] using
    G.coordinateGaussianCurvature_change c e (c.val x) hz

/-- Local equality with a fixed original coordinate formula proves native
smoothness independently of the pointwise choice of chart. -/
theorem gaussianCurvature_contMDiff (G : AtlasInducedMetric R) :
    let := R.toRiemannAtlas.toChartedSpace
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ G.gaussianCurvature := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  change ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ G.gaussianCurvature
  intro x
  obtain ⟨e, he, hx⟩ := R.cover x
  let E : OriginalComplexChart R := ⟨e, he⟩
  have hplane : ContDiffAt ℝ ∞ (G.coordinateGaussianCurvature E) (e x) :=
    (G.coordinateGaussianCurvature_contDiffOn E).contDiffAt
      (e.open_target.mem_nhds (e.map_source hx))
  have hchart : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e x :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) hx
  apply (hplane.comp_contMDiffAt hchart).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact G.gaussianCurvature_eq_coordinate E y hy

/-- The native scalar has the exact two-directional-partial formula in
every original chart, using the original positive density. -/
theorem gaussianCurvature_coordinate_formula (G : AtlasInducedMetric R)
    (e : OriginalComplexChart R) (z : ℂ) (hz : z ∈ e.val.target) :
    G.gaussianCurvature (e.val.symm z) =
      -(fderiv ℝ (fun w => fderiv ℝ (fun t => Real.log (G.density e (e.val.symm t))) w 1) z 1 +
        fderiv ℝ (fun w => fderiv ℝ (fun t => Real.log (G.density e (e.val.symm t))) w Complex.I)
          z Complex.I) / (2 * G.density e (e.val.symm z)) := by
  rw [G.gaussianCurvature_eq_coordinate e (e.val.symm z) (e.val.map_target hz),
    e.val.right_inv hz]
  have hL : ContDiffAt ℝ 2 (G.coordinateLogDensity e) z :=
    ((G.coordinateLogDensity_contDiffOn e).contDiffAt
      (e.val.open_target.mem_nhds hz)).of_le (by simp)
  rw [coordinateGaussianCurvature, laplacian_eq_coordinate_second_partials hL]
  rfl

end AtlasInducedMetric

end LowDimensionalTopology.Geometry.Teichmuller
