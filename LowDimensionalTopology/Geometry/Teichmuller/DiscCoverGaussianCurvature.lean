module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.DiscGaussianDensity
public import LowDimensionalTopology.Geometry.Teichmuller.DiscCoverPoincareMetric
public import LowDimensionalTopology.Geometry.Teichmuller.AtlasMetricGaussianCurvature

/-!
# Gaussian curvature of the native disk-cover metric

Every actual inverse covering sheet is holomorphic and has nonzero
derivative. The existing density formula and the local Gaussian covariance
calculation identify the native curvature with the disk value.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Hyperbolic Auxiliary.Analysis

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}

/-- The full native Poincaré metric obtained from an actual disk cover has
Gaussian curvature minus one at every original surface point. -/
theorem discCoverAtlasInducedMetric_gaussianCurvature
    (M : HyperbolicSurfaceModel R) (x : X) :
    (discCoverAtlasInducedMetric M).gaussianCurvature x = -1 := by
  let G := discCoverAtlasInducedMetric M
  let e := AtlasMetricConstruction.chosenChart R x
  let l := DiscCoverMetricConstruction.chosenSheet M x
  let F := discCoverSheetCoordinate e l
  have he : x ∈ e.val.source := DiscCoverMetricConstruction.chosenChart_mem x
  have hl : M.discCover = (l : extendedUnitDisc → X) :=
    DiscCoverMetricConstruction.chosenSheet_eq M x
  have hxl : x ∈ l.target := DiscCoverMetricConstruction.chosenSheet_mem M x
  have hF : AnalyticOnNhd ℂ F F.source := discCoverSheetCoordinate_analytic M e l hl
  have hz : e.val x ∈ F.source := by
    change (e.val x ∈ e.val.target ∧ e.val.symm (e.val x) ∈ l.target) ∧
      l.symm (e.val.symm (e.val x)) ∈ discFiniteChart.source
    rw [e.val.left_inv he, discFiniteChart_source]
    exact ⟨⟨e.val.map_source he, hxl⟩, mem_univ _⟩
  have hdisc : ‖F (e.val x)‖ < 1 := by
    have h : F (e.val x) ∈ discFiniteChart.target := (F.map_source hz).1
    simpa only [discFiniteChart_target, Metric.mem_ball, dist_zero_right] using h
  have hd : 1 - ‖F (e.val x)‖ ^ 2 ≠ 0 := by
    have hn := norm_nonneg (F (e.val x))
    nlinarith
  have hρ : ContDiffAt ℝ 2 (fun w => poincareLengthDensity w ^ 2) (F (e.val x)) := by
    exact ((contDiffAt_const (c := (2 : ℝ))).div
      (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt) hd).pow 2
  have hscale : ∀ᶠ w in 𝓝 (e.val x), G.coordinateDensity e w =
      poincareLengthDensity (F w) ^ 2 * ‖deriv F w‖ ^ 2 := by
    filter_upwards [F.open_source.mem_nhds hz] with w hw
    have hwe : w ∈ e.val.target := hw.1.1
    have hwl : e.val.symm w ∈ l.target := hw.1.2
    change DiscCoverMetricConstruction.density M e (e.val.symm w) = _
    rw [DiscCoverMetricConstruction.density_eq_sheet M e l hl
      (e.val.symm w) ⟨e.val.map_target hwe, hwl⟩]
    change poincareLengthDensity (F (e.val (e.val.symm w))) ^ 2 *
        ‖deriv F (e.val (e.val.symm w))‖ ^ 2 = _
    rw [e.val.right_inv hwe]
  rw [G.gaussianCurvature_eq_coordinate e x he]
  change gaussianDensityValue (G.coordinateDensity e) (e.val x) = -1
  rw [gaussianDensityValue_comp_analyticAt hρ
    (sq_pos_of_pos (poincareLengthDensity_pos hdisc)) (hF _ hz)
    (openPartialHomeomorph_analytic_forward_deriv_ne_zero F hF _ hz) hscale]
  exact gaussianDensityValue_poincareLengthDensity_sq hdisc

end LowDimensionalTopology.Geometry.Teichmuller
