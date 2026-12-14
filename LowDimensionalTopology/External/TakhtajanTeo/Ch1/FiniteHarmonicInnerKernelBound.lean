/-
Adapted from s7g_r1_pt in TakhtajanTeo/Ch1/S7FirstVarL1.lean and
s8r_inner in TakhtajanTeo/Ch1/S8Gamma85.lean, credited there to 下属1,
xiaodaonaoyangyang-prog/takhtajan_teo_wp, commit
8f343944cb72613d5e5b76e23e6717ee06079637 (Apache-2.0).
The same sharp Jacobian algebra and image change of variables are retained.
The required Jacobian inequalities are proved almost everywhere directly
from the actual normalized-solution equation and the accepted QC API.
No spatial C1, D4, global harmonic L2, or tail estimate is assumed.
-/
module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.FiniteHarmonicSolutionEnergy
public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.FiniteHarmonicImageKernelBound

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter Metric Topology
open scoped ENNReal NNReal ComplexConjugate BigOperators Real

namespace TakhtajanTeo
open LiZhongQC

private theorem normalized_solution_jacobian_lower_ae {m W : ℂ → ℂ} {k : ℝ}
    (hk0 : 0 ≤ k) (hm : IsBeltramiCoeff m univ k) (hW : IsNormalizedSolution W m) :
    ∀ᵐ z ∂volume, (1 - k ^ 2) * ‖dz W z‖ ^ 2 ≤ jacobian W z := by
  obtain ⟨K, hK⟩ := hW.1
  have hA := abW_ae_dilatation hK
  have hb := hm.2
  rw [Measure.restrict_univ] at hA hb
  filter_upwards [hA, hW.2.2.2.2, hb] with z hz hdil hbound
  have hbel := hz.1
  rw [hdil] at hbel
  have hsq : ‖m z‖ ^ 2 ≤ k ^ 2 := by
    simpa only [pow_two] using mul_le_mul hbound hbound (norm_nonneg (m z)) hk0
  unfold jacobian
  rw [hbel, norm_mul]
  calc
    (1 - k ^ 2) * ‖dz W z‖ ^ 2 ≤ (1 - ‖m z‖ ^ 2) * ‖dz W z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left hsq 1) (sq_nonneg _)
    _ = _ := by ring

private theorem qc_inner_kernel_point_bound {W : ℂ → ℂ} {k : ℝ} {u v : ℂ}
    (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hu : (1 - k ^ 2) * ‖dz W u‖ ^ 2 ≤ jacobian W u)
    (hv : (1 - k ^ 2) * ‖dz W v‖ ^ 2 ≤ jacobian W v)
    (hw : W u - W v ≠ 0) :
    ‖dz W u * dz W v / (W u - W v) ^ 2‖ₑ ^ 2 ≤
      ENNReal.ofReal ((1 - k ^ 2)⁻¹) ^ 2 * ENNReal.ofReal (jacobian W v) *
        (ENNReal.ofReal (jacobian W u) * (‖W u - W v‖₊ : ℝ≥0∞)⁻¹ ^ 4) := by
  have hc : 0 < 1 - k ^ 2 := by nlinarith
  have hb : ∀ y : ℂ, (1 - k ^ 2) * ‖dz W y‖ ^ 2 ≤ jacobian W y →
      ‖dz W y‖ₑ ^ 2 ≤ ENNReal.ofReal ((1 - k ^ 2)⁻¹) * ENNReal.ofReal (jacobian W y) := by
    intro y hy
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact hy
  have hnorm : ‖dz W u * dz W v / (W u - W v) ^ 2‖ₑ ^ 2 =
      ‖dz W u‖ₑ ^ 2 * ‖dz W v‖ₑ ^ 2 / ‖W u - W v‖ₑ ^ 4 := by
    have h1 : ‖dz W u * dz W v / (W u - W v) ^ 2‖ₑ =
        ‖dz W u‖ₑ * ‖dz W v‖ₑ / ‖W u - W v‖ₑ ^ 2 := by
      rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, eNorm_eq_nnNorm, eNorm_eq_nnNorm,
        nnNorm_div, nnNorm_mul, nnNorm_pow,
        ENNReal.coe_div (pow_ne_zero 2 (nnNorm_ne_zero_iff.2 hw)), ENNReal.coe_mul,
        ENNReal.coe_pow]
    rw [h1, div_eq_mul_inv, div_eq_mul_inv, mul_pow, mul_pow, ENNReal.inv_pow,
      ← pow_mul, ENNReal.inv_pow]
  rw [hnorm]
  calc
    _ ≤ (ENNReal.ofReal ((1 - k ^ 2)⁻¹) * ENNReal.ofReal (jacobian W u)) *
        (ENNReal.ofReal ((1 - k ^ 2)⁻¹) * ENNReal.ofReal (jacobian W v)) /
        ‖W u - W v‖ₑ ^ 4 := by
      gcongr
      · exact hb u hu
      · exact hb v hv
    _ = _ := by
      rw [div_eq_mul_inv, eNorm_eq_nnNorm, ENNReal.inv_pow]
      ring

private theorem normalized_solution_inner_kernel_bound_ae {m W : ℂ → ℂ} {k : ℝ}
    (hk0 : 0 ≤ k) (hk1 : k < 1) (hm : IsBeltramiCoeff m univ k)
    (hW : IsNormalizedSolution W m) :
    ∀ᵐ s ∂(volume.restrict upperHalf),
      0 < infDist (W (conj s)) (W '' {u : ℂ | u.im < 0})ᶜ ∧
      (∫⁻ τ in upperHalf, ‖dz W τ * dz W (conj s) / (W τ - W (conj s)) ^ 2‖ₑ ^ 2) ≤
        ENNReal.ofReal ((1 - k ^ 2)⁻¹) ^ 2 * ENNReal.ofReal (jacobian W (conj s)) *
          ENNReal.ofReal (π / infDist (W (conj s)) (W '' {u : ℂ | u.im < 0})ᶜ ^ 2) := by
  obtain ⟨K, hK⟩ := hW.1
  obtain ⟨e, he⟩ := t1_homeomorph hK hW.2.1
  have hinj : Function.Injective W := by rw [← he]; exact e.injective
  have hUo : IsOpen upperHalf := isOpen_lt continuous_const Complex.continuous_im
  have hker := normalized_solution_jacobian_lower_ae hk0 hm hW
  have hconj := gzE_conj_measurePreserving.quasiMeasurePreserving.ae hker
  filter_upwards [ae_restrict_mem hUo.measurableSet, ae_restrict_of_ae hconj] with s hs hcs
  obtain ⟨hd, himage⟩ := qc_reflected_image_kernel_bound hK hW.2.1 hs
  refine ⟨hd, ?_⟩
  have hpt : ∀ᵐ τ ∂(volume.restrict upperHalf),
      ‖dz W τ * dz W (conj s) / (W τ - W (conj s)) ^ 2‖ₑ ^ 2 ≤
        ENNReal.ofReal ((1 - k ^ 2)⁻¹) ^ 2 * ENNReal.ofReal (jacobian W (conj s)) *
          (ENNReal.ofReal (jacobian W τ) * (‖W τ - W (conj s)‖₊ : ℝ≥0∞)⁻¹ ^ 4) := by
    filter_upwards [ae_restrict_mem hUo.measurableSet, ae_restrict_of_ae hker] with τ hτ ht
    have hw : W τ - W (conj s) ≠ 0 := by
      intro h
      have h1 := hinj (sub_eq_zero.1 h)
      have h2 : τ.im = (conj s).im := by rw [h1]
      rw [Complex.conj_im] at h2
      have hs0 : 0 < s.im := hs
      have hτ0 : 0 < τ.im := hτ
      linarith
    exact qc_inner_kernel_point_bound hk0 hk1 ht hcs hw
  calc
    _ ≤ ∫⁻ τ in upperHalf,
        ENNReal.ofReal ((1 - k ^ 2)⁻¹) ^ 2 * ENNReal.ofReal (jacobian W (conj s)) *
          (ENNReal.ofReal (jacobian W τ) * (‖W τ - W (conj s)‖₊ : ℝ≥0∞)⁻¹ ^ 4) :=
      lintegral_mono_ae hpt
    _ = ENNReal.ofReal ((1 - k ^ 2)⁻¹) ^ 2 * ENNReal.ofReal (jacobian W (conj s)) *
        ∫⁻ x in W '' upperHalf, (‖x - W (conj s)‖₊ : ℝ≥0∞)⁻¹ ^ 4 := by
      rw [lintegral_const_mul' _ _ (by finiteness),
        QCV.qcv_lintegral_image_eq (nx_isKQC_restrict hK hUo (subset_univ _))]
    _ ≤ _ := mul_le_mul_right himage _

/-- For every actual finite parameter in one closed ball, the full inner
kernel integral satisfies the source's sharp image/pole estimate for almost
every upper-half-plane point. The null set may depend on the parameter; no
uniform outer-domain or parameter-holomorphy conclusion is asserted. -/
theorem finiteHarmonicComplexCoefficient_inner_kernel_bound_ae {d : ℕ}
    (a φ : Fin d → ℂ → ℂ) (ha : ∀ i, IsHarmonicU (a i) (φ i)) :
    ∃ r : ℝ, 0 < r ∧ ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧
      ∀ Q ∈ closedBall (0 : (Fin d → ℂ) × (Fin d → ℂ)) r,
        ∀ᵐ s ∂(volume.restrict upperHalf),
          let W := normalizedSolution (finiteHarmonicComplexCoefficient a Q)
          0 < infDist (W (conj s)) (W '' {u : ℂ | u.im < 0})ᶜ ∧
          (∫⁻ τ in upperHalf, ‖dz W τ * dz W (conj s) / (W τ - W (conj s)) ^ 2‖ₑ ^ 2) ≤
            ENNReal.ofReal ((1 - k ^ 2)⁻¹) ^ 2 * ENNReal.ofReal (jacobian W (conj s)) *
              ENNReal.ofReal (π / infDist (W (conj s)) (W '' {u : ℂ | u.im < 0})ᶜ ^ 2) := by
  choose C hC0 hC using fun i => harmonicU_bounded (ha i)
  have hM : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC0 i
  obtain ⟨hk0, hk1, hQC⟩ :=
    finiteHarmonicComplexCoefficient_solution_uniformQC a φ ha C hC0 hC
  refine ⟨1 / ((∑ i, C i) + 1), by positivity,
    (∑ i, C i) / ((∑ i, C i) + 1), hk0, hk1, ?_⟩
  intro Q hQ
  exact normalized_solution_inner_kernel_bound_ae hk0 hk1 (hQC Q hQ).1
    (QCV.qcv_ns_spec hk0 hk1 (hQC Q hQ).1)

end TakhtajanTeo
