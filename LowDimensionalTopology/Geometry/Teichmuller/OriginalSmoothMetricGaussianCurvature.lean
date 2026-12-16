module

public import LowDimensionalTopology.Geometry.Teichmuller.AtlasMetricGaussianCurvature
public import LowDimensionalTopology.Geometry.Teichmuller.MetricGaussianCurvatureCoordinates

/-!
# Gaussian curvature of the same original smooth metric

Apply the intrinsic log-density construction to the actual isothermal
realization of the full original metric. Pull the resulting smooth scalar
back along the original smooth marking. This proves the exact registered
coordinate law for every original point and every target chart.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff
universe u

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces

/-- The exact original metric Gaussian curvature input, with the original
arbitrary metric and the actual isothermal realization appearing in its
registered contract. -/
theorem originalSmoothMetricGaussianCurvature :
    ∀ (X : Type u) [TopologicalSpace X] (R : ClosedRiemannSurface X)
        (g : SmoothSurfaceMetric R.toRiemannSurface),
      letI := R.toRiemannAtlas.toChartedSpace
      letI := R.toRiemannAtlas.isRealManifold
      ∃ K : X → ℝ,
        ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ K ∧ HasMetricGaussianCurvatureCoordinates R g K := by
  intro X _ R g
  let S := rawMetricIsothermalSurface R.toRiemannSurface g
  let f := rawMetricIsothermalMarking R.toRiemannSurface g
  let G := rawMetricIsothermalTargetMetric R.toRiemannSurface g
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  let := S.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.isRealManifold
  refine ⟨fun x => G.gaussianCurvature (f.toHomeomorph x), ?_, ?_⟩
  · exact G.gaussianCurvature_contMDiff.comp f.contMDiff_toFun
  · intro e z hz
    change G.gaussianCurvature (f.toHomeomorph (f.toHomeomorph.symm (e.val.symm z))) = _
    rw [f.toHomeomorph.apply_symm_apply]
    exact G.gaussianCurvature_coordinate_formula e z hz

end LowDimensionalTopology.Geometry.Teichmuller
