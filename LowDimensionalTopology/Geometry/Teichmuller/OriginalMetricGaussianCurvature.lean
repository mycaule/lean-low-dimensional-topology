module

public import LowDimensionalTopology.Geometry.Quasiconformal.SmoothCompactBeltramiRegularity
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalSmoothMetricGaussianCurvature
public import LowDimensionalTopology.Geometry.Teichmuller.MetricGaussianCurvatureCoordinates

/-!
# Gaussian curvature and the two original metric slices

The chosen scalar function is smooth and satisfies the displayed formula
on every genuine chart of the same metric's actual isothermal realization.
Gaussian curvature minus one and minus one half are distinct metric slices.
The latter corresponds to real scalar curvature minus one under Scal = 2 K.
No metric rescaling or geometric quotient comparison is asserted here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces
universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)

/-- The same coordinate law determines a function uniquely, by genuine
chart coverage and the inverse of the actual original marking. -/
theorem metricGaussianCurvatureCoordinates_unique
    (g : SmoothSurfaceMetric R.toRiemannSurface) (K L : X → ℝ)
    (hK : HasMetricGaussianCurvatureCoordinates R g K)
    (hL : HasMetricGaussianCurvatureCoordinates R g L) : K = L := by
  let S := rawMetricIsothermalSurface R.toRiemannSurface g
  let f := rawMetricIsothermalMarking R.toRiemannSurface g
  let := S.toRiemannAtlas.toChartedSpace
  funext x
  let y := f.toHomeomorph x
  let e : OriginalComplexChart S := ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩
  have hy : y ∈ e.val.source := mem_chart_source ℂ y
  have hz : e.val y ∈ e.val.target := e.val.map_source hy
  have hKz := hK e (e.val y) hz
  have hLz := hL e (e.val y) hz
  have hx : (SmoothSurfaceEquiv.symm f).toHomeomorph
      (e.val.symm (e.val y)) = x := by
    rw [e.val.left_inv hy]
    exact f.toHomeomorph.symm_apply_apply x
  have hKL : K ((SmoothSurfaceEquiv.symm f).toHomeomorph (e.val.symm (e.val y))) =
      L ((SmoothSurfaceEquiv.symm f).toHomeomorph (e.val.symm (e.val y))) :=
    hKz.trans hLz.symm
  simpa only [hx] using hKL

/-- The actual Gaussian curvature function on the original point carrier. -/
def metricGaussianCurvature (g : SmoothSurfaceMetric R.toRiemannSurface) : X → ℝ :=
  (originalSmoothMetricGaussianCurvature X R g).choose

/-- Smoothness and the exact same-metric coordinate formula of the chosen function. -/
theorem metricGaussianCurvature_spec (g : SmoothSurfaceMetric R.toRiemannSurface) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isRealManifold
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (metricGaussianCurvature R g) ∧
      HasMetricGaussianCurvatureCoordinates R g
        (metricGaussianCurvature R g) := by
  exact (originalSmoothMetricGaussianCurvature X R g).choose_spec

/-- The coordinate law alone identifies any other candidate with the
chosen Gaussian curvature; no smoothness premise is needed for uniqueness. -/
theorem metricGaussianCurvature_unique (g : SmoothSurfaceMetric R.toRiemannSurface)
    (K : X → ℝ) (hK : HasMetricGaussianCurvatureCoordinates R g K) :
    K = metricGaussianCurvature R g := by
  exact metricGaussianCurvatureCoordinates_unique R g K
    (metricGaussianCurvature R g) hK (metricGaussianCurvature_spec R g).2

/-- All original smooth metrics whose Gaussian curvature is minus one. -/
def curvatureMinusOneMetrics : Set (SmoothSurfaceMetric R.toRiemannSurface) :=
  {g | ∀ x : X, metricGaussianCurvature R g x = -1}

/-- The separate Gaussian level minus one half, corresponding to standard
real scalar curvature minus one in dimension two. -/
def gaussianCurvatureMinusHalfMetrics : Set (SmoothSurfaceMetric R.toRiemannSurface) :=
  {g | ∀ x : X, metricGaussianCurvature R g x = -(1 / 2 : ℝ)}

end LowDimensionalTopology.Geometry.Teichmuller
