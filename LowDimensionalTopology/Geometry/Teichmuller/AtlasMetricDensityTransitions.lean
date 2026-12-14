module

public import LowDimensionalTopology.Geometry.Teichmuller.AtlasMetricLocalForms
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# The actual transition law for isothermal metric densities

The original tangent metric determines its density change on every genuine
chart overlap. The logarithmic correction is harmonic, using the nonzero
holomorphic derivative of the actual transition map.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped Manifold ContDiff InnerProductSpace

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces AtlasMetricConstruction InnerProductSpace

universe u
variable {X : Type u} [TopologicalSpace X] {R : RiemannSurface X}

private theorem transitionScale_eq_norm_deriv_sq
    (e f : OriginalComplexChart R) (x : X)
    (he : x ∈ e.val.source) (hf : x ∈ f.val.source) :
    transitionScale R e f x = ‖deriv (e.val.symm.trans f.val) (e.val x)‖ ^ 2 := by
  have hz : e.val x ∈ (e.val.symm.trans f.val).source := by
    refine ⟨e.val.map_source he, ?_⟩
    change e.val.symm (e.val x) ∈ f.val.source
    rwa [e.val.left_inv he]
  have hF := (R.toRiemannAtlas.compatible e.val e.property f.val f.property
    (e.val x) hz).differentiableAt
  change ‖fderiv ℝ (e.val.symm.trans f.val) (e.val x) 1‖ ^ 2 = _
  rw [hF.fderiv_restrictScalars ℝ]
  rfl

namespace AtlasInducedMetric

/-- The positive densities of the same metric transform by the squared
absolute value of the actual holomorphic chart transition derivative. -/
theorem density_change_coordinates (G : AtlasInducedMetric R)
    (e f : OriginalComplexChart R) (x : X)
    (he : x ∈ e.val.source) (hf : x ∈ f.val.source) :
    G.density e x = G.density f x * ‖deriv (e.val.symm.trans f.val) (e.val x)‖ ^ 2 := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  let D := SmoothSurfaceEquiv.originalChartDifferentialEquiv e x he
  let v : RealSurfaceTangent R x := D.symm 1
  have hDv : originalChartDifferential R e x v = 1 := D.apply_symm_apply 1
  calc
    G.density e x = G.metric.inner x v v := by
      rw [G.inner_eq e x he v v, hDv]
      simp only [real_inner_self_eq_norm_sq, norm_one, one_pow, mul_one]
    _ = G.density f x * chartForm R f x v v := G.inner_eq f x hf v v
    _ = G.density f x * (transitionScale R e f x * chartForm R e x v v) := by
      rw [chartForm_change R e f x he hf]
    _ = G.density f x * ‖deriv (e.val.symm.trans f.val) (e.val x)‖ ^ 2 := by
      rw [transitionScale_eq_norm_deriv_sq e f x he hf, chartForm_apply, hDv]
      simp only [real_inner_self_eq_norm_sq, norm_one, one_pow, mul_one]

/-- Taking logarithms gives the exact correction needed in the local
Gaussian curvature formula, with no choice of metric or coordinates. -/
theorem log_density_change_coordinates (G : AtlasInducedMetric R)
    (e f : OriginalComplexChart R) (x : X)
    (he : x ∈ e.val.source) (hf : x ∈ f.val.source) :
    Real.log (G.density e x) = Real.log (G.density f x) +
      2 * Real.log ‖deriv (e.val.symm.trans f.val) (e.val x)‖ := by
  have hz : e.val x ∈ (e.val.symm.trans f.val).source := by
    refine ⟨e.val.map_source he, ?_⟩
    change e.val.symm (e.val x) ∈ f.val.source
    rwa [e.val.left_inv he]
  have hd := R.toRiemannAtlas.transition_deriv_ne_zero e.val f.val
    e.property f.property (e.val x) hz
  rw [G.density_change_coordinates e f x he hf,
    Real.log_mul (G.density_pos f x hf).ne'
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)), Real.log_pow]
  norm_num only [Nat.cast_ofNat]

end AtlasInducedMetric

/-- The logarithmic correction in an isothermal metric density is
harmonic on the actual chart overlap. -/
theorem harmonicAt_log_norm_chart_transition_deriv
    (e f : OriginalComplexChart R) (z : ℂ)
    (hz : z ∈ (e.val.symm.trans f.val).source) :
    HarmonicAt (fun w => 2 * Real.log ‖deriv (e.val.symm.trans f.val) w‖) z := by
  have hA := R.toRiemannAtlas.compatible e.val e.property f.val f.property z hz
  have hd := R.toRiemannAtlas.transition_deriv_ne_zero e.val f.val
    e.property f.property z hz
  simpa only [Pi.smul_def, smul_eq_mul] using
    (hA.deriv.harmonicAt_log_norm hd).const_smul (c := (2 : ℝ))

end LowDimensionalTopology.Geometry.Teichmuller
