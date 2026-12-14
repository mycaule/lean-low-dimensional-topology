module

public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonMixedInputL2Difference
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicMixedKernelSource
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicPassiveInputZero

/-!
# The local scalar remainder of the actual second mixed input

The input difference at its outer pole has a local square bound in the
original inner evaluation point. A weighted scalar Cauchy--Schwarz estimate
and genuine product integrability control its integral over a small disc.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set Metric MeasureTheory Filter Topology
open scoped UpperHalfPlane ComplexConjugate ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation

open Surfaces LiZhongQC GammaMeasurableBeltrami WeilPetersson

private instance mixedBallFlat_sigmaFinite : SigmaFinite flatArea := by
  apply SigmaFinite.of_map flatArea UpperHalfPlane.measurableEmbedding_coe.measurable.aemeasurable
  rw [map_flat_coe]
  infer_instance

private theorem mixed_inverse_distance_ball (ξ : ℂ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun ρ : ℂ => 1 / ‖ρ - ξ‖) (ball ξ r) ∧
      (∫ ρ in ball ξ r, 1 / ‖ρ - ξ‖) ≤ 2 * Real.pi * r := by
  let g : ℂ → ℂ := fun ρ => ((1 / ‖ρ - ξ‖ : ℝ) : ℂ)
  have hgm : Measurable g := by dsimp only [g]; fun_prop
  have hgn (ρ : ℂ) : ‖g ρ‖ = 1 / ‖ρ - ξ‖ := by
    dsimp only [g]
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg zero_le_one (norm_nonneg _))]
  have hgb (ρ : ℂ) (_hρ : ρ ≠ ξ) : ‖g ρ‖ ≤ 1 / ‖ρ - ξ‖ := (hgn ρ).le
  have hgi := integrableOn_ball_of_norm_le_div (by norm_num : (0 : ℝ) ≤ 1)
    hr hgm.aestronglyMeasurable hgb
  refine ⟨hgi.norm.congr (Eventually.of_forall hgn), ?_⟩
  have hlin := lintegral_enorm_le_of_norm_le_div (by norm_num : (0 : ℝ) ≤ 1) (ball ξ r) hgb
  rw [lintegral_ball_sub_enorm_rpow_neg (a := 1) (by norm_num) hr ξ] at hlin
  have hfin : ENNReal.ofReal (1 : ℝ) *
      (ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (r ^ (2 - (1 : ℝ)) / (2 - 1))) ≠ ⊤ := by
    finiteness
  have hreal := ENNReal.toReal_mono hfin hlin
  rw [← integral_norm_eq_lintegral_eNorm hgm.aestronglyMeasurable.restrict] at hreal
  simpa only [hgn, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1),
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, div_one,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi),
    ENNReal.toReal_ofReal hr.le, one_mul] using hreal

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} (p : ℍ → X)
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)

include hp in
/-- The actual second mixed input minus its outer pole value is absolutely
integrable on almost every scalar inner section of each sufficiently small
disc. Its disc integral has a uniform square bound in the original inner
evaluation point. This is a local remainder estimate, without a singular
limit or an interchange of the original spatial integrals. -/
theorem canonicalMixedSecondInput_ball_remainder_square_bound
    (φ : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    let J₂ := fun (η : ℍ) => SourceKernel.upperExtension (fun ρ : ℍ => harmonicPlane R p φ ρ *
      conj (hilbertHSmooth (canonicalPassiveWeightedKernelInput R p φ ρ 0) η))
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ξ : ℍ) (r : ℝ), 0 < r → r ≤ ξ.im / 4 →
      (∀ᵐ η : ℍ ∂flatArea, IntegrableOn
        (fun ρ : ℂ => (J₂ η ρ - J₂ η ξ) / (ρ - ξ) ^ 2) (ball (ξ : ℂ) r)) ∧
      MemLp (fun η : ℍ => ∫ ρ : ℂ in ball (ξ : ℂ) r,
        (J₂ η ρ - J₂ η ξ) / (ρ - ξ) ^ 2) 2 flatArea ∧
      (∫ η : ℍ, ‖∫ ρ : ℂ in ball (ξ : ℂ) r,
        (J₂ η ρ - J₂ η ξ) / (ρ - ξ) ^ 2‖ ^ 2 ∂flatArea) ≤
          C * (ξ.im ^ 4)⁻¹ * r ^ 2 := by
  let J₂ := fun (η : ℍ) => SourceKernel.upperExtension (fun ρ : ℍ => harmonicPlane R p φ ρ *
    conj (hilbertHSmooth (canonicalPassiveWeightedKernelInput R p φ ρ 0) η))
  let J : ℍ → ℍ → ℂ := fun ρ η => NativeHarmonicBeltrami.coefficient R p φ ρ *
    conj (hilbertHSmooth (SourceKernel.innerInput
      (NativeHarmonicBeltrami.coefficient R p φ) ρ) η)
  have hupper (ρ η : ℍ) : J₂ η ρ = J ρ η := by
    simp only [J₂, J, SourceKernel.upperExtension,
      dite_eq_left (show 0 < (ρ : ℂ).im from ρ.im_pos),
      harmonicPlane_eq_coefficient, canonicalPassiveWeightedKernelInput_zero]
  have hJm : Measurable (fun v : ℍ × ℂ => J₂ v.1 v.2) :=
    actual_reflected_inner_input_jointly_measurable R p hp φ
  obtain ⟨C₀, hC₀, hrows, hlocal⟩ :=
    SourceKernel.mixedSecondInput_row_memLp_and_local_square_bound R p hp φ
  refine ⟨4 * Real.pi ^ 2 * C₀, by positivity, ?_⟩
  intro ξ r hr hrY
  let ν : Measure ℂ := volume.restrict (ball (ξ : ℂ) r)
  let S : ℝ := C₀ * (ξ.im ^ 4)⁻¹
  let K : ℂ → ℝ := fun ρ => 1 / ‖ρ - ξ‖
  let D : ℂ × ℍ → ℂ := fun v => J₂ v.2 v.1 - J₂ v.2 ξ
  let G : ℂ × ℍ → ℝ := fun v => ‖D v‖ ^ 2 / ‖v.1 - ξ‖ ^ 3
  let F : ℂ × ℍ → ℂ := fun v => D v / (v.1 - ξ) ^ 2
  let E : ℍ → ℂ := fun η => ∫ ρ : ℂ, F (ρ, η) ∂ν
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hKm : Measurable K := by dsimp only [K]; fun_prop
  have hK0 (ρ : ℂ) : 0 ≤ K ρ := div_nonneg zero_le_one (norm_nonneg _)
  have hKi : Integrable K ν := (mixed_inverse_distance_ball (ξ : ℂ) hr).1
  have hKb : (∫ ρ : ℂ, K ρ ∂ν) ≤ 2 * Real.pi * r :=
    (mixed_inverse_distance_ball (ξ : ℂ) hr).2
  have hDm : Measurable D :=
    (hJm.comp measurable_swap).sub (hJm.comp (measurable_snd.prodMk measurable_const))
  have hGm : Measurable G := by
    exact (hDm.norm.pow_const 2).div (by fun_prop)
  have hFm : Measurable F := hDm.div (by fun_prop)
  have hG0 (v : ℂ × ℍ) : 0 ≤ G v := div_nonneg (sq_nonneg _) (by positivity)
  have hrow (ρ : ℂ) (hρ : ρ ∈ ball (ξ : ℂ) r) :
      Integrable (fun η : ℍ => G (ρ, η)) flatArea ∧
        (∫ η : ℍ, G (ρ, η) ∂flatArea) ≤ S * K ρ := by
    have hd : ‖ρ - (ξ : ℂ)‖ ≤ ξ.im / 4 := by
      exact (show ‖ρ - (ξ : ℂ)‖ < r from mem_ball_iff_norm.mp hρ).le.trans hrY
    have him : |ρ.im - ξ.im| ≤ ‖ρ - (ξ : ℂ)‖ := by
      simpa only [sub_im, UpperHalfPlane.coe_im] using Complex.abs_im_le_norm (ρ - ξ)
    have hρim : 0 < ρ.im := by
      have h := (abs_le.mp (him.trans hd)).1
      linarith [ξ.im_pos]
    let ρH : ℍ := ⟨ρ, hρim⟩
    have hde (η : ℍ) : D (ρ, η) = J ρH η - J ξ η := by
      change J₂ η (ρH : ℂ) - J₂ η (ξ : ℂ) = J ρH η - J ξ η
      rw [hupper, hupper]
    have hdlp : MemLp (fun η : ℍ => D (ρ, η)) 2 flatArea := by
      exact MeasureTheory.MemLp.ae_eq
        (Eventually.of_forall fun η => (hde η).symm) ((hrows ρH).1.sub (hrows ξ).1)
    have hdi := (memLp_two_iff_integrable_sq_norm hdlp.aestronglyMeasurable).1 hdlp
    have hGi : Integrable (fun η : ℍ => G (ρ, η)) flatArea := by
      change Integrable (fun η : ℍ => ‖D (ρ, η)‖ ^ 2 / ‖ρ - (ξ : ℂ)‖ ^ 3) flatArea
      exact hdi.div_const _
    refine ⟨hGi, ?_⟩
    have hdsq : (∫ η : ℍ, ‖D (ρ, η)‖ ^ 2 ∂flatArea) ≤ S * ‖ρ - ξ‖ ^ 2 := by
      simpa only [hde, S] using hlocal ξ ρH hd
    calc
      _ = (∫ η : ℍ, ‖D (ρ, η)‖ ^ 2 ∂flatArea) / ‖ρ - ξ‖ ^ 3 := integral_div _ _
      _ ≤ (S * ‖ρ - ξ‖ ^ 2) / ‖ρ - ξ‖ ^ 3 :=
        div_le_div_of_nonneg_right hdsq (by positivity)
      _ = _ := by
        by_cases hn : ‖ρ - (ξ : ℂ)‖ = 0
        · simp only [hn, zero_pow (by decide : (2 : ℕ) ≠ 0),
            zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero, K, div_zero]
        · dsimp only [K]
          field_simp [hn]
  have hmassm : StronglyMeasurable (fun ρ : ℂ => ∫ η : ℍ, G (ρ, η) ∂flatArea) :=
    hGm.stronglyMeasurable.integral_prod_right'
  have hmass : Integrable (fun ρ : ℂ => ∫ η : ℍ, G (ρ, η) ∂flatArea) ν := by
    apply (hKi.const_mul S).mono' hmassm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_ball] with ρ hρ
    rw [Real.norm_of_nonneg (integral_nonneg fun η => hG0 (ρ, η))]
    exact (hrow ρ hρ).2
  have hGi : Integrable G (ν.prod flatArea) := by
    apply (integrable_prod_iff hGm.aestronglyMeasurable).2
    refine ⟨ae_restrict_of_forall_mem measurableSet_ball fun ρ hρ => (hrow ρ hρ).1, ?_⟩
    simpa only [Real.norm_of_nonneg (hG0 _)] using hmass
  have htotal : (∫ η : ℍ, ∫ ρ : ℂ, G (ρ, η) ∂ν ∂flatArea) ≤ S * (2 * Real.pi * r) := by
    calc
      _ = ∫ v : ℂ × ℍ, G v ∂(ν.prod flatArea) := (integral_prod_symm G hGi).symm
      _ = ∫ ρ : ℂ, ∫ η : ℍ, G (ρ, η) ∂flatArea ∂ν := integral_prod G hGi
      _ ≤ ∫ ρ : ℂ, S * K ρ ∂ν := by
        apply integral_mono_ae hmass (hKi.const_mul S)
        exact ae_restrict_of_forall_mem measurableSet_ball fun ρ hρ => (hrow ρ hρ).2
      _ = S * ∫ ρ : ℂ, K ρ ∂ν := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hKb hS
  have hEm : StronglyMeasurable E :=
    (hFm.comp measurable_swap).stronglyMeasurable.integral_prod_right'
  have hCS : ∀ᵐ η : ℍ ∂flatArea,
      Integrable (fun ρ : ℂ => F (ρ, η)) ν ∧
        ‖E η‖ ^ 2 ≤ (2 * Real.pi * r) * ∫ ρ : ℂ, G (ρ, η) ∂ν := by
    filter_upwards [hGi.prod_left_ae] with η hη
    let a : ℂ → ℝ := fun ρ => Real.sqrt (K ρ)
    let b : ℂ → ℝ := fun ρ => Real.sqrt (G (ρ, η))
    have ham : Measurable a := hKm.sqrt
    have hbm : Measurable b := (hGm.comp (measurable_id.prodMk measurable_const)).sqrt
    have hasq (ρ : ℂ) : a ρ ^ 2 = K ρ := Real.sq_sqrt (hK0 ρ)
    have hbsq (ρ : ℂ) : b ρ ^ 2 = G (ρ, η) := Real.sq_sqrt (hG0 (ρ, η))
    have ha : MemLp a 2 ν := (memLp_two_iff_integrable_sq ham.aestronglyMeasurable).2
      (hKi.congr (Eventually.of_forall fun ρ => (hasq ρ).symm))
    have hb : MemLp b 2 ν := (memLp_two_iff_integrable_sq hbm.aestronglyMeasurable).2
      (hη.congr (Eventually.of_forall fun ρ => (hbsq ρ).symm))
    have hfactor (ρ : ℂ) : ‖a ρ‖ * ‖b ρ‖ = ‖F (ρ, η)‖ := by
      apply (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)).1
      rw [mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hasq, hbsq]
      dsimp only [K, G, F]
      rw [norm_div, norm_pow]
      by_cases hn : ‖ρ - (ξ : ℂ)‖ = 0
      · simp only [hn, zero_pow (by decide : (2 : ℕ) ≠ 0),
          zero_pow (by decide : (3 : ℕ) ≠ 0), div_zero, mul_zero]
      · field_simp [hn]
    have hFi : Integrable (fun ρ : ℂ => F (ρ, η)) ν := by
      apply ((MeasureTheory.MemLp.norm ha).integrable_mul (MeasureTheory.MemLp.norm hb)).mono'
        (hFm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      exact Eventually.of_forall fun ρ => (hfactor ρ).symm.le
    have htwo : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
    have hpq : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
    have hcs := integral_mul_norm_le_Lp_mul_Lq hpq
      (show MemLp a (ENNReal.ofReal (2 : ℝ)) ν from htwo ▸ ha)
      (show MemLp b (ENNReal.ofReal (2 : ℝ)) ν from htwo ▸ hb)
    have hE : ‖E η‖ ≤ Real.sqrt (∫ ρ : ℂ, K ρ ∂ν) *
        Real.sqrt (∫ ρ : ℂ, G (ρ, η) ∂ν) := by
      calc
        _ ≤ ∫ ρ : ℂ, ‖F (ρ, η)‖ ∂ν := norm_integral_le_integral_norm _
        _ = ∫ ρ : ℂ, ‖a ρ‖ * ‖b ρ‖ ∂ν :=
          integral_congr_ae (Eventually.of_forall fun ρ => (hfactor ρ).symm)
        _ ≤ _ := by
          simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs, hasq, hbsq,
            ← Real.sqrt_eq_rpow] using hcs
    have hsq := pow_le_pow_left₀ (norm_nonneg (E η)) hE 2
    rw [mul_pow, Real.sq_sqrt (integral_nonneg hK0),
      Real.sq_sqrt (integral_nonneg fun ρ => hG0 (ρ, η))] at hsq
    exact ⟨hFi, hsq.trans (mul_le_mul_of_nonneg_right hKb
      (integral_nonneg fun ρ => hG0 (ρ, η)))⟩
  have hmajor := hGi.integral_prod_right.const_mul (2 * Real.pi * r)
  have hEsq : Integrable (fun η : ℍ => ‖E η‖ ^ 2) flatArea := by
    apply hmajor.mono' (hEm.norm.aemeasurable.pow_const 2).aestronglyMeasurable
    filter_upwards [hCS] with η hη
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hη.2
  refine ⟨hCS.mono fun η hη => hη.1,
    (memLp_two_iff_integrable_sq_norm hEm.aestronglyMeasurable).2 hEsq, ?_⟩
  calc
    _ ≤ ∫ η : ℍ, (2 * Real.pi * r) * ∫ ρ : ℂ, G (ρ, η) ∂ν ∂flatArea :=
      integral_mono_ae hEsq hmajor (hCS.mono fun η hη => hη.2)
    _ = (2 * Real.pi * r) * ∫ η : ℍ, ∫ ρ : ℂ, G (ρ, η) ∂ν ∂flatArea :=
      integral_const_mul _ _
    _ ≤ (2 * Real.pi * r) * (S * (2 * Real.pi * r)) :=
      mul_le_mul_of_nonneg_left htotal (by positivity)
    _ = _ := by dsimp only [S]; ring

end LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation
