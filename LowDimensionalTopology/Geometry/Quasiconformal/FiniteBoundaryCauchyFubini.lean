module

public import LowDimensionalTopology.Geometry.Quasiconformal.CircularHilbertPotential
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cauchy-kernel integration along a compact parameter interval

The absolute-value potential of a continuous compactly supported density is
continuous. It controls the full product integral with any continuous curve
and continuous velocity on a compact interval, including poles on the curve.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Topology Complex

namespace LowDimensionalTopology.Geometry.Quasiconformal

/-- The Cauchy kernel is genuinely integrable jointly in a compact curve
parameter and the planar density variable. -/
theorem integrable_curve_cauchy_kernel {ψ : ℂ → ℂ} {c v : ℝ → ℂ}
    {a b : ℝ} (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hc : Continuous c) (hv : ContinuousOn v (Icc a b)) :
    Integrable (fun p : ℝ × ℂ => ψ p.2 / (c p.1 - p.2) * v p.1)
      ((volume.restrict (Icc a b)).prod (volume : Measure ℂ)) := by
  let H : ℝ × ℂ → ℂ := fun p => ψ p.2 / (c p.1 - p.2) * v p.1
  let M : ℂ → ℝ := convolution (fun z : ℂ => ‖inverseNormKernel z‖)
    (fun z : ℂ => ‖ψ z‖) (ContinuousLinearMap.mul ℝ ℝ) volume
  have hK : LocallyIntegrable (fun z : ℂ => ‖inverseNormKernel z‖)
      (volume : Measure ℂ) :=
    locallyIntegrableOn_univ.mp
      ((locallyIntegrable_inverseNormKernel.locallyIntegrableOn univ).norm)
  have hM : Continuous M :=
    hcψ.norm.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hK hψ.norm
  have hMf (w : ℂ) : M w = ∫ z : ℂ, ‖ψ z‖ * ‖z - w‖⁻¹ := by
    dsimp only [M]
    rw [convolution_eq_swap]
    apply integral_congr_ae
    filter_upwards with z
    simp only [ContinuousLinearMap.mul_apply', inverseNormKernel, norm_inv,
      Complex.norm_real, norm_norm, norm_sub_rev]
    exact mul_comm _ _
  have hHm : AEStronglyMeasurable H
      ((volume.restrict (Icc a b)).prod (volume : Measure ℂ)) := by
    exact ((hψ.measurable.comp measurable_snd).div
      ((hc.measurable.comp measurable_fst).sub measurable_snd)).aestronglyMeasurable.mul
        (hv.aestronglyMeasurable measurableSet_Icc).comp_fst
  have hsection (t : ℝ) : Integrable (fun z => H (t, z)) := by
    apply ((LiZhongQC.integrable_div_sub_of_hasCompactSupport hψ hcψ (c t)).neg.mul_const
      (v t)).congr
    filter_upwards with z
    change -(ψ z / (z - c t)) * v t = ψ z / (c t - z) * v t
    rw [← neg_sub z (c t), div_neg]
  have hN (t : ℝ) : (∫ z : ℂ, ‖H (t, z)‖) = M (c t) * ‖v t‖ := by
    rw [hMf, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with z
    simp only [H, div_eq_mul_inv, norm_mul, norm_inv, norm_sub_rev]
  apply (integrable_prod_iff hHm).mpr
  refine ⟨Eventually.of_forall hsection, ?_⟩
  have hi : Integrable (fun t : ℝ => M (c t) * ‖v t‖)
      (volume.restrict (Icc a b)) :=
    ((hM.comp hc).continuousOn.mul hv.norm).integrableOn_Icc
  exact hi.congr (Eventually.of_forall fun t => (hN t).symm)

/-- Fubini for the actual Cauchy kernel and actual curve velocity. -/
theorem curve_cauchy_kernel_fubini {ψ : ℂ → ℂ} {c v : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hc : Continuous c) (hv : ContinuousOn v (Icc a b)) :
    (∫ t in a..b, (∫ z : ℂ, ψ z / (c t - z)) * v t) =
      ∫ z : ℂ, ψ z * (∫ t in a..b, (1 / (c t - z)) * v t) := by
  have hi := integrable_curve_cauchy_kernel hψ hcψ hc hv
  have h := integral_integral_swap
    (μ := volume.restrict (Icc a b)) (ν := (volume : Measure ℂ))
    (f := fun t z => ψ z / (c t - z) * v t) hi
  calc
    (∫ t in a..b, (∫ z : ℂ, ψ z / (c t - z)) * v t) =
        ∫ t in Icc a b, ∫ z : ℂ, ψ z / (c t - z) * v t := by
      simp only [integral_mul_const, integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le hab]
    _ = ∫ z : ℂ, ∫ t in Icc a b, ψ z / (c t - z) * v t := h
    _ = ∫ z : ℂ, ψ z * (∫ t in a..b, (1 / (c t - z)) * v t) := by
      apply integral_congr_ae
      filter_upwards with z
      rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
        ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      ring

/-- The planar integral obtained after integrating the Cauchy kernel along
the curve remains integrable, as required before summing boundary pieces. -/
theorem integrable_curve_cauchy_integral {ψ : ℂ → ℂ} {c v : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hc : Continuous c) (hv : ContinuousOn v (Icc a b)) :
    Integrable (fun z : ℂ => ψ z * (∫ t in a..b, (1 / (c t - z)) * v t)) := by
  have hi := (integrable_curve_cauchy_kernel hψ hcψ hc hv).integral_prod_right
  apply hi.congr
  filter_upwards with z
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  ring

end LowDimensionalTopology.Geometry.Quasiconformal
