/-
Adapted from the full harmonic-projector covariance proof
s8w_proj_inv_elem in xiaodaonaoyangyang-prog/takhtajan_teo_wp,
TakhtajanTeo/Ch1/S8Lemma84Conditional.lean, commit
8f343944cb72613d5e5b76e23e6717ee06079637. Apache-2.0.
The same conformal change of variables and finite fourth-order kernel
cancellation are applied to two coefficients related almost everywhere.
-/
module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.DiscAutomorphismKernel
public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.DiscWPDefinitions
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter Metric Topology
open scoped ComplexConjugate

namespace TakhtajanTeo
open LiZhongQC

private theorem conformal_disc_kernel {A : ℂ → ℂ}
    (hA : IsConformalOnto A unitDisc unitDisc)
    {u z : ℂ} (hu : u ∈ unitDisc) (hz : z ∈ unitDisc) :
    deriv A u * conj (deriv A z) / (1 - A u * conj (A z)) ^ 2 =
      1 / (1 - u * conj z) ^ 2 := by
  obtain ⟨c, a, hc, ha, hform⟩ := exists_rotation_blaschke_of_isConformalOnto_unitDisc hA
  have hd (w : ℂ) (hw : w ∈ unitDisc) :
      deriv A w = c * ((1 - a * conj a) / (1 - conj a * w) ^ 2) := by
    have he : A =ᶠ[𝓝 w] fun x => c * blaschke a x := by
      filter_upwards [isOpen_ball.mem_nhds hw] with x hx
      exact hform hx
    rw [he.deriv_eq]
    exact ((hasDerivAt_blaschke ha (mem_ball_zero_iff.mp hw)).const_mul c).deriv
  rw [hd u hu, hd z hz, hform hu, hform hz]
  exact s8g_c_mob hc ha (mem_ball_zero_iff.mp hu) (mem_ball_zero_iff.mp hz)

private theorem disc_one_sub_norm_sq_ne_zero {z : ℂ} (hz : z ∈ unitDisc) :
    (1 : ℂ) - (‖z‖ : ℂ) ^ 2 ≠ 0 := by
  have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h : (1 : ℝ) - ‖z‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg z]
  exact_mod_cast h

private theorem disc_kernel_den_ne_zero {u z : ℂ}
    (hu : u ∈ unitDisc) (hz : z ∈ unitDisc) : 1 - u * conj z ≠ 0 := by
  have hlt : ‖u * conj z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    calc
      ‖u‖ * ‖z‖ ≤ ‖u‖ * 1 :=
        mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le (norm_nonneg u)
      _ = ‖u‖ := mul_one _
      _ < 1 := mem_ball_zero_iff.mp hu
  intro hzero
  rw [← sub_eq_zero.mp hzero, norm_one] at hlt
  exact (lt_irrefl (1 : ℝ)) hlt

private theorem conformal_disc_weight {A : ℂ → ℂ}
    (hA : IsConformalOnto A unitDisc unitDisc) {z : ℂ} (hz : z ∈ unitDisc) :
    (1 - (‖A z‖ : ℂ) ^ 2) ^ 2 =
      (1 - (‖z‖ : ℂ) ^ 2) ^ 2 * deriv A z * conj (deriv A z) := by
  have h := conformal_disc_kernel hA hz hz
  rw [Complex.mul_conj' (A z), Complex.mul_conj' z] at h
  have he := (div_eq_div_iff
    (pow_ne_zero 2 (disc_one_sub_norm_sq_ne_zero (hA.mapsTo hz)))
    (pow_ne_zero 2 (disc_one_sub_norm_sq_ne_zero hz))).mp h
  simpa only [one_mul, mul_assoc, mul_comm, mul_left_comm] using he.symm

private theorem conformal_disc_integral {A : ℂ → ℂ}
    (hA : IsConformalOnto A unitDisc unitDisc) (f : ℂ → ℂ) :
    (∫ z in unitDisc, f z) =
      ∫ u in unitDisc, (‖deriv A u‖ ^ 2 : ℝ) • f (A u) := by
  have hchange := integral_image_eq_integral_abs_det_fderiv_smul volume
    (f := A)
    (f' := fun u => (ContinuousLinearMap.toSpanSingleton ℂ (deriv A u)).restrictScalars ℝ)
    (show MeasurableSet unitDisc from measurableSet_ball)
    (fun u hu => ((hA.1.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt) hA.2.1 f
  rw [hA.2.2] at hchange
  refine hchange.trans ?_
  apply setIntegral_congr_fun measurableSet_ball
  intro u _
  simp only [det_restrictScalars_toSpanSingleton]
  rw [abs_of_nonneg (sq_nonneg ‖deriv A u‖)]

/-- The unchanged source projector commutes with a conformal disc map for
two coefficients with the actual Beltrami phase relation almost everywhere. -/
theorem harmonicProjD_conformal_covariance_ae {A f g : ℂ → ℂ}
    (hA : IsConformalOnto A unitDisc unitDisc)
    (hfg : ∀ᵐ u ∂(volume.restrict unitDisc),
      f (A u) * (conj (deriv A u) / deriv A u) = g u)
    {z : ℂ} (hz : z ∈ unitDisc) :
    harmonicProjD f (A z) * (conj (deriv A z) / deriv A z) = harmonicProjD g z := by
  have ha : deriv A z ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hA.1 hA.2.1 hz
  have hI : conj (deriv A z) ^ 2 *
      (∫ w in unitDisc, f w / (1 - w * conj (A z)) ^ 4) =
        ∫ u in unitDisc, g u / (1 - u * conj z) ^ 4 := by
    rw [conformal_disc_integral hA, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hfg, ae_restrict_mem isOpen_ball.measurableSet] with u hfu hu
    have hd : deriv A u ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hA.1 hA.2.1 hu
    have hcd : conj (deriv A u) ≠ 0 := star_ne_zero.mpr hd
    have hfval : f (A u) = g u * (deriv A u / conj (deriv A u)) := by
      rw [← hfu]
      field_simp [hd, hcd]
    have hnorm : ((‖deriv A u‖ ^ 2 : ℝ) : ℂ) = deriv A u * conj (deriv A u) := by
      rw [Complex.ofReal_pow]
      exact (Complex.mul_conj' _).symm
    have hK : deriv A u ^ 2 * conj (deriv A z) ^ 2 /
        (1 - A u * conj (A z)) ^ 4 = 1 / (1 - u * conj z) ^ 4 := by
      calc
        _ = (deriv A u * conj (deriv A z) / (1 - A u * conj (A z)) ^ 2) ^ 2 := by
          rw [div_pow, mul_pow,
            show ((1 - A u * conj (A z)) ^ 2) ^ 2 = (1 - A u * conj (A z)) ^ 4 by ring]
        _ = (1 / (1 - u * conj z) ^ 2) ^ 2 :=
          congrArg (fun t : ℂ => t ^ 2) (conformal_disc_kernel hA hu hz)
        _ = _ := by
          rw [div_pow, one_pow,
            show ((1 - u * conj z) ^ 2) ^ 2 = (1 - u * conj z) ^ 4 by ring]
    rw [Complex.real_smul, hnorm, hfval]
    calc
      _ = g u * (deriv A u ^ 2 * conj (deriv A z) ^ 2 /
          (1 - A u * conj (A z)) ^ 4) := by
        field_simp [hcd, disc_kernel_den_ne_zero (hA.mapsTo hu) (hA.mapsTo hz)]
      _ = _ := by rw [hK]; ring
  unfold harmonicProjD
  rw [conformal_disc_weight hA hz, ← hI]
  field_simp [ha, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  simp only [mul_comm]

end TakhtajanTeo
