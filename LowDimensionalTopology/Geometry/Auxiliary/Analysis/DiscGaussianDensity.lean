module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.ConformalGaussianDensity
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.Disk.PoincareLineElement
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Gaussian curvature of the Poincaré disk density

The ordinary logarithmic Gaussian expression evaluates to minus one for
the square of the Poincaré length density on the open unit disk.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology InnerProductSpace

namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis

private theorem fderiv_log_one_sub_norm_sq_apply (z v : ℂ)
    (hz : 1 - ‖z‖ ^ 2 ≠ 0) :
    fderiv ℝ (fun w : ℂ => Real.log (1 - ‖w‖ ^ 2)) z v =
      -2 * inner ℝ v z * (1 - ‖z‖ ^ 2)⁻¹ := by
  have hd := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_sub (1 : ℝ)
  rw [(hd.log hz).fderiv]
  simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul]
  rw [real_inner_comm z v]
  ring

private theorem second_log_one_sub_norm_sq (z v : ℂ)
    (hz : 1 - ‖z‖ ^ 2 ≠ 0) :
    fderiv ℝ (fun w =>
        fderiv ℝ (fun t : ℂ => Real.log (1 - ‖t‖ ^ 2)) w v) z v =
      -2 * ‖v‖ ^ 2 * (1 - ‖z‖ ^ 2)⁻¹ -
        4 * (inner ℝ v z) ^ 2 * ((1 - ‖z‖ ^ 2) ^ 2)⁻¹ := by
  have hd := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_sub (1 : ℝ)
  have hi := (hasDerivAt_inv hz).comp_hasFDerivAt z hd
  have hn : HasFDerivAt (fun w : ℂ => -2 * inner ℝ v w)
      ((-2 : ℝ) • innerSL ℝ v) z :=
    (innerSL ℝ v).hasFDerivAt.const_mul (-2 : ℝ)
  have hnear : (fun w =>
        fderiv ℝ (fun t : ℂ => Real.log (1 - ‖t‖ ^ 2)) w v) =ᶠ[𝓝 z]
      (fun w => (-2 * inner ℝ v w) * (1 - ‖w‖ ^ 2)⁻¹) := by
    have hcont : ContinuousAt (fun w : ℂ => 1 - ‖w‖ ^ 2) z := by fun_prop
    filter_upwards [hcont.eventually_ne hz] with w hw
    exact fderiv_log_one_sub_norm_sq_apply w v hw
  rw [((hn.mul hi).congr_of_eventuallyEq hnear).fderiv]
  simp only [add_apply, smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul,
    real_inner_self_eq_norm_sq, Function.comp_apply]
  rw [real_inner_comm z v]
  ring

/-- The logarithmic defining function of the unit disk has this exact
Euclidean Laplacian throughout the disk. -/
theorem laplacian_log_one_sub_norm_sq {z : ℂ} (hz : ‖z‖ < 1) :
    Laplacian.laplacian (fun w : ℂ => Real.log (1 - ‖w‖ ^ 2)) z =
      -4 / (1 - ‖z‖ ^ 2) ^ 2 := by
  have hd : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hL : ContDiffAt ℝ 2 (fun w : ℂ => Real.log (1 - ‖w‖ ^ 2)) z :=
    (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).log hd.ne'
  rw [laplacian_eq_coordinate_second_partials hL,
    second_log_one_sub_norm_sq z 1 hd.ne',
    second_log_one_sub_norm_sq z Complex.I hd.ne']
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply]
    ring
  simp only [norm_one, one_pow, Complex.norm_I, Complex.inner, map_one,
    mul_one, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.conj_re,
    Complex.conj_im, mul_zero, mul_neg, neg_neg, zero_sub]
  field_simp [hd.ne']
  nlinarith [hnorm]

/-- The Poincaré disk density has Gaussian curvature minus one, with the
same logarithmic convention as the native atlas-induced metric scalar. -/
theorem gaussianDensityValue_poincareLengthDensity_sq {z : ℂ} (hz : ‖z‖ < 1) :
    gaussianDensityValue (fun w => Hyperbolic.poincareLengthDensity w ^ 2) z = -1 := by
  let L : ℂ → ℝ := fun w => Real.log (1 - ‖w‖ ^ 2)
  have hd : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hL : ContDiffAt ℝ 2 L z :=
    (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).log hd.ne'
  have hlog : (fun w => Real.log (Hyperbolic.poincareLengthDensity w ^ 2)) =ᶠ[𝓝 z]
      ((fun _ => 2 * Real.log 2) - (2 : ℝ) • L) := by
    have hcont : ContinuousAt (fun w : ℂ => 1 - ‖w‖ ^ 2) z := by fun_prop
    filter_upwards [hcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hd)] with w hw
    simp only [Hyperbolic.poincareLengthDensity, Real.log_pow,
      Real.log_div (by norm_num : (2 : ℝ) ≠ 0) hw.ne',
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, L, Nat.cast_ofNat]
    ring
  have hLap : Laplacian.laplacian
      (fun w : ℂ => Real.log (Hyperbolic.poincareLengthDensity w ^ 2)) z =
      8 / (1 - ‖z‖ ^ 2) ^ 2 := by
    have hsm : ContDiffAt ℝ 2 ((2 : ℝ) • L) z := by
      simpa only [Pi.smul_def] using hL.const_smul (2 : ℝ)
    rw [(laplacian_congr_nhds hlog).self_of_nhds,
      (contDiffAt_const (c := 2 * Real.log 2)).laplacian_sub hsm,
      laplacian_const, Pi.zero_apply, laplacian_smul 2 hL]
    change 0 - 2 * Laplacian.laplacian L z = _
    rw [laplacian_log_one_sub_norm_sq hz]
    ring
  unfold gaussianDensityValue
  rw [hLap]
  change -(8 / (1 - ‖z‖ ^ 2) ^ 2) /
    (2 * Hyperbolic.poincareLengthDensity z ^ 2) = -1
  rw [Hyperbolic.poincareLengthDensity_sq]
  field_simp [hd.ne']
  ring

end LowDimensionalTopology.Geometry.Auxiliary.Analysis
