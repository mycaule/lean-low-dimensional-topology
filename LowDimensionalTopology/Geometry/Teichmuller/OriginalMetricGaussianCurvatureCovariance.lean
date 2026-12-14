module

public import LowDimensionalTopology.Geometry.Teichmuller.AtlasMetricGaussianCurvatureIsometry
public import LowDimensionalTopology.Statements.Teichmuller.OriginalMetricGaussianCurvatureCovariance

/-!
# The same original Gaussian scalar in every actual isothermal realization

Two genuine realizations of the same full metric differ by an actual smooth
isometry. Its two possible local orientations both preserve the Gaussian
log-density formula. The original scalar is identified by its given law on
the canonical realization, without assuming its continuity or replacing it.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped Manifold ContDiff
universe u

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces

/-- The exact registered covariance input, retaining the arbitrary given
scalar, the same original metric, every actual realization, and both
orientations of its smooth marking. -/
theorem originalMetricGaussianCurvatureCovariance :
    LowDimensionalTopology.Unproved.Teichmuller.OriginalMetricGaussianCurvatureCovariance.{u} := by
  intro X _ R hreg g K hK S f G
  let S₀ := rawMetricIsothermalSurface R.toRiemannSurface hreg g
  let f₀ := rawMetricIsothermalMarking R.toRiemannSurface hreg g
  let G₀ := rawMetricIsothermalTargetMetric R.toRiemannSurface hreg g
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  let := S.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.isRealManifold
  change (∀ (x : X) (a b : RealSurfaceTangent R.toRiemannSurface x),
    G.metric.inner (f.toHomeomorph x)
        (surfaceDifferential R.toRiemannSurface S f x a)
        (surfaceDifferential R.toRiemannSurface S f x b) = g.inner x a b) → _
  intro hpull
  have hK₀ (x : X) : K x = G₀.gaussianCurvature (f₀.toHomeomorph x) := by
    obtain ⟨c, hc, hy⟩ := S₀.cover (f₀.toHomeomorph x)
    let C : OriginalComplexChart S₀ := ⟨c, hc⟩
    have hz : c (f₀.toHomeomorph x) ∈ c.target := c.map_source hy
    have h₁ := hK C (c (f₀.toHomeomorph x)) hz
    have h₂ := G₀.gaussianCurvature_coordinate_formula C (c (f₀.toHomeomorph x)) hz
    have hinv : (SmoothSurfaceEquiv.symm f₀).toHomeomorph
        (c.symm (c (f₀.toHomeomorph x))) = x := by
      rw [c.left_inv hy]
      exact f₀.toHomeomorph.symm_apply_apply x
    change K ((SmoothSurfaceEquiv.symm f₀).toHomeomorph
      (c.symm (c (f₀.toHomeomorph x)))) = _ at h₁
    rw [hinv] at h₁
    have hinvC : C.val.symm (c (f₀.toHomeomorph x)) = f₀.toHomeomorph x := c.left_inv hy
    rw [hinvC] at h₁
    change G₀.gaussianCurvature (c.symm (c (f₀.toHomeomorph x))) = _ at h₂
    rw [c.left_inv hy] at h₂
    exact h₁.trans h₂.symm
  let j : SmoothSurfaceEquiv S₀ S := SmoothSurfaceEquiv.trans (SmoothSurfaceEquiv.symm f₀) f
  have hfg (x : X) (a b : RealSurfaceTangent R.toRiemannSurface x) :
      (SmoothSurfaceMetric.pullback f G.metric).inner x a b = g.inner x a b :=
    (SmoothSurfaceMetric.pullback_inner f G.metric x a b).trans (hpull x a b)
  have hmetric :
      let := S₀.toRiemannAtlas.toChartedSpace
      let := S₀.toRiemannAtlas.isRealManifold
      ∀ (y : ULift.{0} X) (a b : RealSurfaceTangent S₀ y),
        (SmoothSurfaceMetric.pullback j G.metric).inner y a b = G₀.metric.inner y a b := by
    let := S₀.toRiemannAtlas.toChartedSpace
    let := S₀.toRiemannAtlas.isRealManifold
    change ∀ (y : ULift.{0} X) (a b : RealSurfaceTangent S₀ y),
      (SmoothSurfaceMetric.pullback j G.metric).inner y a b = G₀.metric.inner y a b
    intro y a b
    change (SmoothSurfaceMetric.pullback
      (SmoothSurfaceEquiv.trans (SmoothSurfaceEquiv.symm f₀) f) G.metric).inner y a b =
        (SmoothSurfaceMetric.pullback (SmoothSurfaceEquiv.symm f₀) g).inner y a b
    rw [SmoothSurfaceMetric.pullback_trans_inner (SmoothSurfaceEquiv.symm f₀) f G.metric y a b,
      SmoothSurfaceMetric.pullback_inner (SmoothSurfaceEquiv.symm f₀)
        (SmoothSurfaceMetric.pullback f G.metric) y a b,
      SmoothSurfaceMetric.pullback_inner (SmoothSurfaceEquiv.symm f₀) g y a b]
    exact hfg _ _ _
  have hiso (x : X) : G.gaussianCurvature (f.toHomeomorph x) =
      G₀.gaussianCurvature (f₀.toHomeomorph x) := by
    have h := G₀.gaussianCurvature_isometry G j
      (fun y a b => (SmoothSurfaceMetric.pullback_inner j G.metric y a b).symm.trans
        (hmetric y a b)) (f₀.toHomeomorph x)
    have hjx : j.toHomeomorph (f₀.toHomeomorph x) = f.toHomeomorph x := by
      change f.toHomeomorph (f₀.toHomeomorph.symm (f₀.toHomeomorph x)) = f.toHomeomorph x
      rw [f₀.toHomeomorph.symm_apply_apply]
    simpa only [hjx] using h
  intro e z hz
  change K (f.toHomeomorph.symm (e.val.symm z)) = _
  calc
    _ = G₀.gaussianCurvature (f₀.toHomeomorph (f.toHomeomorph.symm (e.val.symm z))) := hK₀ _
    _ = G.gaussianCurvature (f.toHomeomorph (f.toHomeomorph.symm (e.val.symm z))) := (hiso _).symm
    _ = G.gaussianCurvature (e.val.symm z) := by rw [f.toHomeomorph.apply_symm_apply]
    _ = _ := G.gaussianCurvature_coordinate_formula e z hz

end LowDimensionalTopology.Geometry.Teichmuller
