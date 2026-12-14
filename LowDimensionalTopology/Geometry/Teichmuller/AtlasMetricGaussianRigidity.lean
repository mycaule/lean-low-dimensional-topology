module

public import LowDimensionalTopology.Geometry.Teichmuller.AtlasMetricGaussianCurvature
public import LowDimensionalTopology.Geometry.Teichmuller.RawMetricConformality
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.LocalMaximumLaplacian

/-!
# Uniqueness of the negative-curvature metric in a compact conformal class

At a maximum of the logarithmic conformal factor, the difference of the
two log-density curvature equations has nonpositive Laplacian. Positivity
of the densities bounds the conformal factor by zero. Interchanging the
metrics gives equality on every native tangent pair.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology InnerProductSpace
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Auxiliary.Analysis
universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)

private theorem conformalExponent_nonpos
    (G H : AtlasInducedMetric R.toRiemannSurface) (φ : X → ℝ)
    (hc : Continuous φ)
    (hscale : ∀ (e : OriginalComplexChart R.toRiemannSurface) (x : X)
      (_hx : x ∈ e.val.source), H.density e x = Real.exp (φ x) * G.density e x)
    (hG : ∀ x, G.gaussianCurvature x = -1)
    (hH : ∀ x, H.gaussianCurvature x = -1) : ∀ x, φ x ≤ 0 := by
  let := R.compactSpace
  let : Nonempty X := R.nonempty
  obtain ⟨x, _, hmax⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (univ : Set X).Nonempty) hc.continuousOn
  obtain ⟨e₀, he₀, hx⟩ := R.cover x
  let e : OriginalComplexChart R.toRiemannSurface := ⟨e₀, he₀⟩
  let z := e.val x
  have hz : z ∈ e.val.target := e.val.map_source hx
  let ψ : ℂ → ℝ := H.coordinateLogDensity e - G.coordinateLogDensity e
  have hψ (w : ℂ) (hw : w ∈ e.val.target) : ψ w = φ (e.val.symm w) := by
    change Real.log (H.density e (e.val.symm w)) -
      Real.log (G.density e (e.val.symm w)) = _
    rw [hscale e (e.val.symm w) (e.val.map_target hw),
      Real.log_mul (Real.exp_pos _).ne' (G.density_pos e _ (e.val.map_target hw)).ne',
      Real.log_exp]
    ring
  have hm : IsLocalMax ψ z := by
    filter_upwards [e.val.open_target.mem_nhds hz] with w hw
    rw [hψ w hw, hψ z hz, e.val.left_inv hx]
    exact isMaxOn_univ_iff.mp hmax (e.val.symm w)
  have hGL : ContDiffAt ℝ 2 (G.coordinateLogDensity e) z :=
    ((G.coordinateLogDensity_contDiffOn e).contDiffAt
      (e.val.open_target.mem_nhds hz)).of_le (by simp)
  have hHL : ContDiffAt ℝ 2 (H.coordinateLogDensity e) z :=
    ((H.coordinateLogDensity_contDiffOn e).contDiffAt
      (e.val.open_target.mem_nhds hz)).of_le (by simp)
  have hΔ := laplacian_nonpos_of_localMax hm (hHL.sub hGL)
  change Laplacian.laplacian
    (H.coordinateLogDensity e - G.coordinateLogDensity e) z ≤ 0 at hΔ
  rw [hHL.laplacian_sub hGL] at hΔ
  have hKG := hG x
  have hKH := hH x
  rw [G.gaussianCurvature_eq_coordinate e x hx] at hKG
  rw [H.gaussianCurvature_eq_coordinate e x hx] at hKH
  change -Laplacian.laplacian (G.coordinateLogDensity e) z /
    (2 * G.coordinateDensity e z) = -1 at hKG
  change -Laplacian.laplacian (H.coordinateLogDensity e) z /
    (2 * H.coordinateDensity e z) = -1 at hKH
  have hLG := (div_eq_iff (mul_ne_zero two_ne_zero (G.coordinateDensity_pos e hz).ne')).mp hKG
  have hLH := (div_eq_iff (mul_ne_zero two_ne_zero (H.coordinateDensity_pos e hz).ne')).mp hKH
  have hρ : H.coordinateDensity e z ≤ G.coordinateDensity e z := by linarith
  have hs : H.coordinateDensity e z = Real.exp (φ x) * G.coordinateDensity e z := by
    change H.density e (e.val.symm (e.val x)) =
      Real.exp (φ x) * G.density e (e.val.symm (e.val x))
    rw [e.val.left_inv hx]
    exact hscale e x hx
  have hφx : φ x ≤ 0 := by
    apply Real.exp_le_one_iff.mp
    apply (mul_le_mul_iff_left₀ (G.coordinateDensity_pos e hz)).mp
    rw [← hs, one_mul]
    exact hρ
  intro y
  exact (isMaxOn_univ_iff.mp hmax y).trans hφx

/-- Two compatible native metrics of Gaussian curvature minus one on the
same compact complex surface agree on every original tangent pair. -/
theorem atlasMetric_inner_eq_of_gaussianCurvature_neg_one
    (G H : AtlasInducedMetric R.toRiemannSurface)
    (hG : ∀ x, G.gaussianCurvature x = -1)
    (hH : ∀ x, H.gaussianCurvature x = -1) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ (x : X) (v w : RealSurfaceTangent R.toRiemannSurface x),
      G.metric.inner x v w = H.metric.inner x v w := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  change ∀ (x : X) (v w : RealSurfaceTangent R.toRiemannSurface x),
    G.metric.inner x v w = H.metric.inner x v w
  obtain ⟨φ, hφ, hform⟩ := G.metricConformal_of_analytic H
    (SmoothSurfaceEquiv.refl R.toRiemannSurface) (RiemannAnalyticMap.id _)
  have hscale (e : OriginalComplexChart R.toRiemannSurface) (x : X)
      (hx : x ∈ e.val.source) : H.density e x = Real.exp (φ x) * G.density e x := by
    let T := SmoothSurfaceEquiv.originalChartDifferentialEquiv e x hx
    have h := hform x (T.symm 1) (T.symm 1)
    change H.metric.inner x
      (surfaceDifferential _ _ (SmoothSurfaceEquiv.refl R.toRiemannSurface) x (T.symm 1))
      (surfaceDifferential _ _ (SmoothSurfaceEquiv.refl R.toRiemannSurface) x (T.symm 1)) = _ at h
    rw [surfaceDifferential_refl_apply, H.inner_eq e x hx, G.inner_eq e x hx] at h
    have hT : originalChartDifferential R.toRiemannSurface e x (T.symm 1) = 1 :=
      T.apply_symm_apply 1
    simpa only [hT, real_inner_self_eq_norm_sq, norm_one, one_pow, mul_one] using h
  have hnonpos := conformalExponent_nonpos R G H φ hφ.continuous hscale hG hH
  have hreverse (e : OriginalComplexChart R.toRiemannSurface) (x : X)
      (hx : x ∈ e.val.source) : G.density e x = Real.exp (-φ x) * H.density e x := by
    rw [hscale e x hx, Real.exp_neg]
    field_simp [(Real.exp_pos (φ x)).ne']
  have hnonneg := conformalExponent_nonpos R H G (fun x => -φ x)
    hφ.continuous.neg hreverse hH hG
  have hzero (x : X) : φ x = 0 := le_antisymm (hnonpos x) (neg_nonpos.mp (hnonneg x))
  intro x v w
  have h := hform x v w
  change H.metric.inner x
    (surfaceDifferential _ _ (SmoothSurfaceEquiv.refl R.toRiemannSurface) x v)
    (surfaceDifferential _ _ (SmoothSurfaceEquiv.refl R.toRiemannSurface) x w) = _ at h
  simpa only [surfaceDifferential_refl_apply, hzero x, Real.exp_zero, one_mul] using h.symm

end LowDimensionalTopology.Geometry.Teichmuller
