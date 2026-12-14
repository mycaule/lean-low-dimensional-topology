module

public import LowDimensionalTopology.Geometry.Teichmuller.AtlasMetricGaussianCurvature
public import LowDimensionalTopology.Geometry.Teichmuller.ConformalGaussianDensityReal

/-!
# Gaussian curvature under an actual smooth metric isometry

The full metric pullback determines a conformal real coordinate derivative
and its density factor. The local two-orientation Gaussian calculation then
compares the same native scalars on the two original point carriers.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped Manifold ContDiff InnerProductSpace

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Auxiliary.Analysis
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : RiemannSurface X} {S : RiemannSurface Y}

namespace AtlasInducedMetric

/-- Smooth isometries preserve the actual Gaussian scalar in either
orientation. The premise is equality on all original tangent pairs. -/
theorem gaussianCurvature_isometry (G : AtlasInducedMetric R) (H : AtlasInducedMetric S)
    (f : SmoothSurfaceEquiv R S)
    (hmetric :
      let := R.toRiemannAtlas.toChartedSpace
      let := S.toRiemannAtlas.toChartedSpace
      let := R.toRiemannAtlas.isRealManifold
      let := S.toRiemannAtlas.isRealManifold
      ∀ (x : X) (a b : RealSurfaceTangent R x),
        H.metric.inner (f.toHomeomorph x)
            (surfaceDifferential R S f x a) (surfaceDifferential R S f x b) =
          G.metric.inner x a b)
    (x : X) : H.gaussianCurvature (f.toHomeomorph x) = G.gaussianCurvature x := by
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  let := S.toRiemannAtlas.isRealManifold
  obtain ⟨e, he, hxe⟩ := R.cover x
  obtain ⟨c, hc, hxc⟩ := S.cover (f.toHomeomorph x)
  let E : OriginalComplexChart R := ⟨e, he⟩
  let C : OriginalComplexChart S := ⟨c, hc⟩
  let F := riemannChartMap e f.toHomeomorph c
  let D := riemannChartMapDomain e f.toHomeomorph c
  have hD : IsOpen D := riemannChartMapDomain_isOpen e f.toHomeomorph c
    f.toHomeomorph.continuous
  have hz : e x ∈ D := riemannChartMapDomain_mem e f.toHomeomorph c x hxe hxc
  have hFx : F (e x) = c (f.toHomeomorph x) := by
    simp only [F, riemannChartMap, Function.comp_apply, e.left_inv hxe]
  have htarget (w : ℂ) (hw : w ∈ D) : F w ∈ c.target := c.map_source hw.2
  have hcoord (w : ℂ) (hw : w ∈ D) (a b : ℂ) :
      H.coordinateDensity C (F w) *
          inner ℝ (fderiv ℝ F w a) (fderiv ℝ F w b) =
        G.coordinateDensity E w * inner ℝ a b := by
    let y := e.symm w
    have hye : y ∈ e.source := e.map_target hw.1
    have hyc : f.toHomeomorph y ∈ c.source := hw.2
    let T := SmoothSurfaceEquiv.originalChartDifferentialEquiv E y hye
    let v : RealSurfaceTangent R y := T.symm a
    let t : RealSurfaceTangent R y := T.symm b
    have hva : originalChartDifferential R E y v = a := T.apply_symm_apply a
    have htb : originalChartDifferential R E y t = b := T.apply_symm_apply b
    have hlocal := hmetric y v t
    rw [H.inner_eq C _ hyc, G.inner_eq E y hye,
      ← f.chartDifferential_intertwines E C y hye hyc v,
      ← f.chartDifferential_intertwines E C y hye hyc t,
      hva, htb] at hlocal
    have hey : e y = w := e.right_inv hw.1
    change H.density C (f.toHomeomorph y) *
        inner ℝ (fderiv ℝ F (e y) a) (fderiv ℝ F (e y) b) =
      G.density E y * inner ℝ a b at hlocal
    rw [hey] at hlocal
    have hinv : c.symm (F w) = f.toHomeomorph y := c.left_inv hyc
    change H.density C (c.symm (F w)) *
        inner ℝ (fderiv ℝ F w a) (fderiv ℝ F w b) = G.density E y * inner ℝ a b
    rw [hinv]
    exact hlocal
  have hconf (w : ℂ) (hw : w ∈ D) : IsConformalMap (fderiv ℝ F w) := by
    refine (isConformalMap_iff _).mpr
      ⟨G.coordinateDensity E w / H.coordinateDensity C (F w),
        div_pos (G.coordinateDensity_pos E hw.1)
          (H.coordinateDensity_pos C (htarget w hw)), ?_⟩
    intro a b
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff (H.coordinateDensity_pos C (htarget w hw)).ne').mpr
    nlinarith [hcoord w hw a b]
  have hconfNear : ∀ᶠ w in 𝓝 (e x), IsConformalMap (fderiv ℝ F w) := by
    filter_upwards [hD.mem_nhds hz] with w hw
    exact hconf w hw
  have hscale : ∀ᶠ w in 𝓝 (e x), G.coordinateDensity E w =
      H.coordinateDensity C (F w) * ‖fderiv ℝ F w 1‖ ^ 2 := by
    filter_upwards [hD.mem_nhds hz] with w hw
    simpa only [real_inner_self_eq_norm_sq, norm_one, one_pow, mul_one] using
      (hcoord w hw 1 1).symm
  have hσ : ContDiffAt ℝ 2 (H.coordinateDensity C) (F (e x)) :=
    ((H.coordinateDensity_contDiffOn C).contDiffAt
      (c.open_target.mem_nhds (htarget (e x) hz))).of_le (by simp)
  have hF : ContDiffAt ℝ 2 F (e x) :=
    ((f.chartMap_contDiffOn_real_infty E C).contDiffAt (hD.mem_nhds hz)).of_le (by simp)
  have hvalues : G.coordinateGaussianCurvature E (e x) =
      H.coordinateGaussianCurvature C (F (e x)) :=
    gaussianDensityValue_comp_locally_conformal hσ
      (H.coordinateDensity_pos C (htarget (e x) hz)) hF hconfNear hscale
  rw [H.gaussianCurvature_eq_coordinate C (f.toHomeomorph x) hxc,
    G.gaussianCurvature_eq_coordinate E x hxe, ← hFx]
  exact hvalues.symm

end AtlasInducedMetric

end LowDimensionalTopology.Geometry.Teichmuller
