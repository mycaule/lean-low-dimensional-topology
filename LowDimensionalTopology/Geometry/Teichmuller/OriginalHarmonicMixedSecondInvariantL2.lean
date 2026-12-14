module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicMixedSecondRadialL2
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonMixedInputL2Difference

/-!
# The invariant outer error of the actual second mixed input

The difference between invariant and centered radial exclusions lies in a
thin annulus. The actual scalar row square bound and Cauchy--Schwarz on
this finite annulus control its square integral in the original inner
evaluation point. The original reflected inner principal value is fixed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set Metric MeasureTheory Filter Topology
open scoped UpperHalfPlane ComplexConjugate ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation

open Surfaces LiZhongQC GammaMeasurableBeltrami WeilPetersson

private instance mixedInvariantFlat_sigmaFinite : SigmaFinite flatArea := by
  apply SigmaFinite.of_map flatArea UpperHalfPlane.measurableEmbedding_coe.measurable.aemeasurable
  rw [map_flat_coe]
  infer_instance

private theorem mixed_invariant_two_square_bound (a b : ℂ) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  nlinarith [norm_add_le a b, norm_nonneg (a + b), norm_nonneg a, norm_nonneg b,
    sq_nonneg (‖a‖ - ‖b‖)]

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} (p : ℍ → X)
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)

include hp in
private theorem mixed_actual_shell_error_square_bound
    (hcomm : LowDimensionalTopology.Unproved.Quasiconformal.ConformalCauchyCommutatorDifferentiation)
    (φ : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    let J₂ := fun (η : ℍ) => SourceKernel.upperExtension (fun ρ : ℍ => harmonicPlane R p φ ρ *
      conj (hilbertHSmooth (canonicalPassiveWeightedKernelInput R p φ ρ 0) η))
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ξ : ℍ) (e : ℝ), 0 < e → e < 1 / 16 →
      let rm := 2 * e * ξ.im / (1 + e)
      let shape : ℍ → ℂ := fun η =>
        (-(1 / (Real.pi : ℂ)) *
          ∫ ρ : ℂ in SourceKernel.actualInvariantExterior ξ e, J₂ η ρ / (ρ - ξ) ^ 2) -
        (-(1 / (Real.pi : ℂ)) * ∫ ρ : ℂ in {ρ : ℂ | rm < ‖ρ - ξ‖},
          J₂ η ρ / (ρ - ξ) ^ 2)
      MemLp shape 2 flatArea ∧
        (∫ η : ℍ, ‖shape η‖ ^ 2 ∂flatArea) ≤ C * e ^ 2 * (ξ.im ^ 2)⁻¹ := by
  let μ := NativeHarmonicBeltrami.coefficient R p φ
  let J : ℍ → ℍ → ℂ := fun ρ η => μ ρ * conj (hilbertHSmooth (SourceKernel.innerInput μ ρ) η)
  let J₂ := fun (η : ℍ) => SourceKernel.upperExtension (fun ρ : ℍ => harmonicPlane R p φ ρ *
    conj (hilbertHSmooth (canonicalPassiveWeightedKernelInput R p φ ρ 0) η))
  have hupper (ρ η : ℍ) : J₂ η ρ = J ρ η := by
    simp only [J₂, J, μ, SourceKernel.upperExtension,
      dite_eq_left (show 0 < (ρ : ℂ).im from ρ.im_pos),
      harmonicPlane_eq_coefficient, canonicalPassiveWeightedKernelInput_zero]
  have hJm : Measurable (fun v : ℍ × ℂ => J₂ v.1 v.2) :=
    actual_reflected_inner_input_jointly_measurable R p hp φ
  obtain ⟨C₀, hC₀, hrows, _⟩ :=
    SourceKernel.mixedSecondInput_row_memLp_and_local_square_bound R p hp φ
  refine ⟨100 * C₀, by positivity, ?_⟩
  intro ξ e he he16
  let rm : ℝ := 2 * e * ξ.im / (1 + e)
  let rp : ℝ := 2 * e * ξ.im / (1 - e)
  let A : Set ℂ := {ρ : ℂ | rm < ‖ρ - ξ‖} \ SourceKernel.actualInvariantExterior ξ e
  let ν : Measure ℂ := volume.restrict A
  let F : ℂ × ℍ → ℂ := fun v => J₂ v.2 v.1 / (v.1 - ξ) ^ 2
  let G : ℂ × ℍ → ℝ := fun v => ‖F v‖ ^ 2
  let E : ℍ → ℂ := fun η => ∫ ρ : ℂ, F (ρ, η) ∂ν
  let L : ℝ := 4 * C₀ * (ξ.im ^ 2)⁻¹ / rm ^ 4
  let shape : ℍ → ℂ := fun η =>
    (-(1 / (Real.pi : ℂ)) *
      ∫ ρ : ℂ in SourceKernel.actualInvariantExterior ξ e, J₂ η ρ / (ρ - ξ) ^ 2) -
    (-(1 / (Real.pi : ℂ)) * ∫ ρ : ℂ in {ρ : ℂ | rm < ‖ρ - ξ‖},
      J₂ η ρ / (ρ - ξ) ^ 2)
  have he1 : e < 1 := he16.trans (by norm_num)
  have hplus : 0 < 1 + e := by linarith
  have hminus : 0 < 1 - e := by linarith
  have hrm : 0 < rm := by dsimp only [rm]; positivity
  have hrmrp : rm ≤ rp :=
    div_le_div_of_nonneg_left (by positivity) hminus (by linarith)
  have hrpY : rp ≤ ξ.im / 4 := by
    apply (div_le_iff₀ hminus).2
    have heY := mul_le_mul_of_nonneg_right he16.le ξ.im_pos.le
    nlinarith
  have hgeo := SourceKernel.actualInvariantExterior_between ξ he he1
  have hD : MeasurableSet (SourceKernel.actualInvariantExterior ξ e) :=
    measurableSet_lt
      (measurable_const.mul (measurable_id.sub_const (conj (ξ : ℂ))).norm)
      (measurable_id.sub_const (ξ : ℂ)).norm
  have hAm : MeasurableSet A :=
    (measurableSet_lt measurable_const (by fun_prop)).diff hD
  have hAsub : A ⊆ closedBall (ξ : ℂ) rp \ closedBall (ξ : ℂ) rm := by
    intro ρ hρ
    have hρrp : ‖ρ - (ξ : ℂ)‖ ≤ rp := by
      by_contra hn
      exact hρ.2 (hgeo.1 (lt_of_not_ge hn))
    exact ⟨by simpa only [mem_closedBall, dist_eq_norm] using hρrp,
      by simpa only [mem_closedBall, dist_eq_norm, not_le, mem_ofPred_eq] using hρ.1⟩
  have hAfin : volume A < ⊤ :=
    (measure_mono (hAsub.trans sdiff_subset)).trans_lt measure_closedBall_lt_top
  let : IsFiniteMeasure ν := (isFiniteMeasure_restrict).2 hAfin.ne
  have hνreal : ν.real univ = volume.real A := by
    simp only [ν, Measure.real, Measure.restrict_apply_univ]
  have hA0 : 0 ≤ volume.real A := measureReal_nonneg
  have hArea : volume.real A ≤ Real.pi * (rp ^ 2 - rm ^ 2) :=
    (measureReal_mono hAsub (measure_ne_top_of_subset sdiff_subset
      measure_closedBall_lt_top.ne)).trans_eq
      (SourceKernel.actual_annulus_real_area (ξ : ℂ) hrm.le hrmrp)
  have hFm : Measurable F := (hJm.comp measurable_swap).div (by fun_prop)
  have hGm : Measurable G := hFm.norm.pow_const 2
  have hG0 (v : ℂ × ℍ) : 0 ≤ G v := sq_nonneg _
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hrow (ρ : ℂ) (hρ : ρ ∈ A) :
      Integrable (fun η : ℍ => G (ρ, η)) flatArea ∧
        (∫ η : ℍ, G (ρ, η) ∂flatArea) ≤ L := by
    have hd : ‖ρ - (ξ : ℂ)‖ ≤ ξ.im / 4 := by
      exact (show ‖ρ - (ξ : ℂ)‖ ≤ rp from by
        simpa only [mem_closedBall, dist_eq_norm] using (hAsub hρ).1).trans hrpY
    have him : |ρ.im - ξ.im| ≤ ξ.im / 4 :=
      (show |ρ.im - ξ.im| ≤ ‖ρ - (ξ : ℂ)‖ from by
        simpa only [sub_im, UpperHalfPlane.coe_im] using Complex.abs_im_le_norm (ρ - ξ)).trans hd
    have hlo : ξ.im / 2 ≤ ρ.im := by linarith [(abs_le.mp him).1]
    have hρim : 0 < ρ.im := (half_pos ξ.im_pos).trans_le hlo
    let ρH : ℍ := ⟨ρ, hρim⟩
    have hJρ : MemLp (fun η : ℍ => J₂ η ρ) 2 flatArea :=
      MeasureTheory.MemLp.ae_eq
        (Eventually.of_forall fun η => (hupper ρH η).symm) (hrows ρH).1
    have hJi := (memLp_two_iff_integrable_sq_norm hJρ.aestronglyMeasurable).1 hJρ
    have hGeq (η : ℍ) : G (ρ, η) = ‖J₂ η ρ‖ ^ 2 / ‖ρ - ξ‖ ^ 4 := by
      norm_num only [G, F, norm_div, norm_pow, div_pow, ← pow_mul]
    have hGint : Integrable (fun η : ℍ => G (ρ, η)) flatArea :=
      (hJi.div_const _).congr (Eventually.of_forall fun η => (hGeq η).symm)
    have hJsq : (∫ η : ℍ, ‖J₂ η ρ‖ ^ 2 ∂flatArea) ≤ 4 * C₀ * (ξ.im ^ 2)⁻¹ := by
      calc
        _ = ∫ η : ℍ, ‖J ρH η‖ ^ 2 ∂flatArea :=
          integral_congr_ae (Eventually.of_forall fun η => by rw [show ρ = (ρH : ℂ) from rfl, hupper])
        _ ≤ C₀ * (ρH.im ^ 2)⁻¹ := (hrows ρH).2
        _ ≤ C₀ * ((ξ.im / 2) ^ 2)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ hC₀
          change (ρ.im ^ 2)⁻¹ ≤ ((ξ.im / 2) ^ 2)⁻¹
          simpa only [one_div] using
            one_div_le_one_div_of_le (sq_pos_of_pos (half_pos ξ.im_pos))
              (pow_le_pow_left₀ (half_pos ξ.im_pos).le hlo 2)
        _ = _ := by field_simp [ξ.im_pos.ne']; ring
    refine ⟨hGint, ?_⟩
    calc
      _ = (∫ η : ℍ, ‖J₂ η ρ‖ ^ 2 ∂flatArea) / ‖ρ - ξ‖ ^ 4 := by
        simp_rw [hGeq]
        exact integral_div _ _
      _ ≤ (4 * C₀ * (ξ.im ^ 2)⁻¹) / ‖ρ - ξ‖ ^ 4 :=
        div_le_div_of_nonneg_right hJsq (by positivity)
      _ ≤ L := div_le_div_of_nonneg_left (by positivity) (pow_pos hrm 4)
        (pow_le_pow_left₀ hrm.le hρ.1.le 4)
  have hmassm : StronglyMeasurable (fun ρ : ℂ => ∫ η : ℍ, G (ρ, η) ∂flatArea) :=
    hGm.stronglyMeasurable.integral_prod_right'
  have hmass : Integrable (fun ρ : ℂ => ∫ η : ℍ, G (ρ, η) ∂flatArea) ν := by
    apply (integrable_const L).mono' hmassm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hAm] with ρ hρ
    rw [Real.norm_of_nonneg (integral_nonneg fun η => hG0 (ρ, η))]
    exact (hrow ρ hρ).2
  have hGi : Integrable G (ν.prod flatArea) := by
    apply (integrable_prod_iff hGm.aestronglyMeasurable).2
    refine ⟨ae_restrict_of_forall_mem hAm fun ρ hρ => (hrow ρ hρ).1, ?_⟩
    simpa only [Real.norm_of_nonneg (hG0 _)] using hmass
  have htotal : (∫ η : ℍ, ∫ ρ : ℂ, G (ρ, η) ∂ν ∂flatArea) ≤ L * volume.real A := by
    calc
      _ = ∫ v : ℂ × ℍ, G v ∂(ν.prod flatArea) := (integral_prod_symm G hGi).symm
      _ = ∫ ρ : ℂ, ∫ η : ℍ, G (ρ, η) ∂flatArea ∂ν := integral_prod G hGi
      _ ≤ ∫ ρ : ℂ, L ∂ν :=
        integral_mono_ae hmass (integrable_const L)
          (ae_restrict_of_forall_mem hAm fun ρ hρ => (hrow ρ hρ).2)
      _ = L * volume.real A := by rw [integral_const, hνreal, smul_eq_mul, mul_comm]
  have hEm : StronglyMeasurable E :=
    (hFm.comp measurable_swap).stronglyMeasurable.integral_prod_right'
  have hCS : ∀ᵐ η : ℍ ∂flatArea,
      ‖E η‖ ^ 2 ≤ volume.real A * ∫ ρ : ℂ, G (ρ, η) ∂ν := by
    filter_upwards [hGi.prod_left_ae] with η hη
    have hFlp : MemLp (fun ρ : ℂ => F (ρ, η)) 2 ν :=
      (memLp_two_iff_integrable_sq_norm
        (hFm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).2 hη
    have htwo : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
    have hpq : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
    have ha : MemLp (fun _ : ℂ => (1 : ℂ)) 2 ν := memLp_const _
    have hcs := integral_mul_norm_le_Lp_mul_Lq hpq
      (show MemLp (fun _ : ℂ => (1 : ℂ)) (ENNReal.ofReal (2 : ℝ)) ν from htwo ▸ ha)
      (show MemLp (fun ρ : ℂ => F (ρ, η)) (ENNReal.ofReal (2 : ℝ)) ν from htwo ▸ hFlp)
    have hE : ‖E η‖ ≤ Real.sqrt (volume.real A) *
        Real.sqrt (∫ ρ : ℂ, G (ρ, η) ∂ν) := by
      calc
        _ ≤ ∫ ρ : ℂ, ‖F (ρ, η)‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ _ := by
          simpa only [norm_one, one_mul, Real.one_rpow, Real.rpow_two, integral_const,
            smul_eq_mul, one_pow, mul_one, hνreal, ← Real.sqrt_eq_rpow, G] using hcs
    have hsq := pow_le_pow_left₀ (norm_nonneg (E η)) hE 2
    rwa [mul_pow, Real.sq_sqrt hA0, Real.sq_sqrt (integral_nonneg fun ρ => hG0 (ρ, η))] at hsq
  have hmajor := hGi.integral_prod_right.const_mul (volume.real A)
  have hEsq : Integrable (fun η : ℍ => ‖E η‖ ^ 2) flatArea := by
    apply hmajor.mono' (hEm.norm.aemeasurable.pow_const 2).aestronglyMeasurable
    filter_upwards [hCS] with η hη
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hη
  have hElp : MemLp E 2 flatArea :=
    (memLp_two_iff_integrable_sq_norm hEm.aestronglyMeasurable).2 hEsq
  have hEsqb : (∫ η : ℍ, ‖E η‖ ^ 2 ∂flatArea) ≤ (volume.real A) ^ 2 * L := by
    calc
      _ ≤ ∫ η : ℍ, volume.real A * ∫ ρ : ℂ, G (ρ, η) ∂ν ∂flatArea :=
        integral_mono_ae hEsq hmajor hCS
      _ = volume.real A * ∫ η : ℍ, ∫ ρ : ℂ, G (ρ, η) ∂ν ∂flatArea := integral_const_mul _ _
      _ ≤ volume.real A * (L * volume.real A) := mul_le_mul_of_nonneg_left htotal hA0
      _ = _ := by ring
  have hshape (η : ℍ) : shape η = (1 / (Real.pi : ℂ)) * E η := by
    have hpv : SourceKernel.PrincipalValueExists (J₂ η) ξ :=
      (canonicalBiparameterKernel_mixed_ordered_principal_values_of_commutator
        R p hcomm hp φ η).2.2.1 ξ
    have heq :
        (-(1 / (Real.pi : ℂ)) * ∫ ρ : ℂ in {ρ : ℂ | rm < ‖ρ - ξ‖},
          J₂ η ρ / (ρ - ξ) ^ 2) -
        (-(1 / (Real.pi : ℂ)) *
          ∫ ρ : ℂ in SourceKernel.actualInvariantExterior ξ e, J₂ η ρ / (ρ - ξ) ^ 2) =
            -(1 / (Real.pi : ℂ)) * E η := by
      rw [← mul_sub, ← setIntegral_sdiff hD (hpv.1 rm hrm) hgeo.2]
    dsimp only [shape]
    linear_combination -heq
  have hslp : MemLp shape 2 flatArea :=
    MeasureTheory.MemLp.ae_eq (Eventually.of_forall fun η => (hshape η).symm)
      (hElp.const_mul (1 / (Real.pi : ℂ)))
  refine ⟨hslp, ?_⟩
  have hratio : 4 * e / (1 - e) ^ 2 ≤ 5 * e := by
    apply (div_le_iff₀ (sq_pos_of_pos hminus)).2
    have hden : (4 : ℝ) / 5 ≤ (1 - e) ^ 2 := by nlinarith [sq_nonneg e]
    nlinarith [mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ 5 * e)]
  calc
    _ = ∫ η : ℍ, ‖(1 / (Real.pi : ℂ)) * E η‖ ^ 2 ∂flatArea :=
      integral_congr_ae (Eventually.of_forall fun η =>
        congrArg (fun z : ℂ => ‖z‖ ^ 2) (hshape η))
    _ = (1 / Real.pi) ^ 2 * ∫ η : ℍ, ‖E η‖ ^ 2 ∂flatArea := by
      simp only [norm_mul, mul_pow, norm_div, norm_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      exact integral_const_mul _ _
    _ ≤ (1 / Real.pi) ^ 2 * ((volume.real A) ^ 2 * L) :=
      mul_le_mul_of_nonneg_left hEsqb (sq_nonneg _)
    _ ≤ (1 / Real.pi) ^ 2 * ((Real.pi * (rp ^ 2 - rm ^ 2)) ^ 2 * L) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA0 hArea 2) hL) (sq_nonneg _)
    _ = 4 * C₀ * (ξ.im ^ 2)⁻¹ * (4 * e / (1 - e) ^ 2) ^ 2 := by
      dsimp only [L, rm, rp]
      field_simp [Real.pi_ne_zero, he.ne', ξ.im_pos.ne', hplus.ne', hminus.ne']
      ring
    _ ≤ 4 * C₀ * (ξ.im ^ 2)⁻¹ * (5 * e) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hratio 2) (by positivity)
    _ = _ := by ring

include hp in
/-- At a fixed outer upper point, the invariant outer exclusion of the
actual second mixed input differs from its original radial value by an
L2 scalar function of the original inner evaluation point. Its square
integral is bounded by a surface-dependent constant times the exclusion
parameter squared divided by the outer height squared. -/
theorem canonicalMixedSecondInput_invariant_error_square_bound
    (hcomm : LowDimensionalTopology.Unproved.Quasiconformal.ConformalCauchyCommutatorDifferentiation)
    (φ : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    let J₂ := fun (η : ℍ) => SourceKernel.upperExtension (fun ρ : ℍ => harmonicPlane R p φ ρ *
      conj (hilbertHSmooth (canonicalPassiveWeightedKernelInput R p φ ρ 0) η))
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ξ : ℍ) (e : ℝ), 0 < e → e < 1 / 16 →
      let error : ℍ → ℂ := fun η =>
        (-(1 / (Real.pi : ℂ)) *
          ∫ ρ : ℂ in SourceKernel.actualInvariantExterior ξ e, J₂ η ρ / (ρ - ξ) ^ 2) -
        hilbertHSmooth (J₂ η) ξ
      MemLp error 2 flatArea ∧
        (∫ η : ℍ, ‖error η‖ ^ 2 ∂flatArea) ≤ C * e ^ 2 * (ξ.im ^ 2)⁻¹ := by
  let J₂ := fun (η : ℍ) => SourceKernel.upperExtension (fun ρ : ℍ => harmonicPlane R p φ ρ *
    conj (hilbertHSmooth (canonicalPassiveWeightedKernelInput R p φ ρ 0) η))
  obtain ⟨Cₛ, hCₛ, hshell⟩ := mixed_actual_shell_error_square_bound R p hp hcomm φ
  obtain ⟨Cᵣ, hCᵣ, hradial⟩ := canonicalMixedSecondInput_radial_error_square_bound R p hp hcomm φ
  refine ⟨2 * Cₛ + 8 * Cᵣ, by positivity, ?_⟩
  intro ξ e he he16
  let rm : ℝ := 2 * e * ξ.im / (1 + e)
  let I : ℍ → ℂ := fun η => -(1 / (Real.pi : ℂ)) *
    ∫ ρ : ℂ in SourceKernel.actualInvariantExterior ξ e, J₂ η ρ / (ρ - ξ) ^ 2
  let T : ℍ → ℂ := fun η => -(1 / (Real.pi : ℂ)) *
    ∫ ρ : ℂ in {ρ : ℂ | rm < ‖ρ - ξ‖}, J₂ η ρ / (ρ - ξ) ^ 2
  let shape : ℍ → ℂ := fun η => I η - T η
  let radial : ℍ → ℂ := fun η => T η - hilbertHSmooth (J₂ η) ξ
  let error : ℍ → ℂ := fun η => I η - hilbertHSmooth (J₂ η) ξ
  have hrm : 0 < rm := by dsimp only [rm]; positivity
  have hrmY : rm ≤ ξ.im / 4 := by
    apply (div_le_iff₀ (by positivity : 0 < 1 + e)).2
    have heY := mul_le_mul_of_nonneg_right he16.le ξ.im_pos.le
    nlinarith
  have hrmUpper : rm ≤ 2 * e * ξ.im := div_le_self (by positivity) (by linarith)
  obtain ⟨hslp, hssq⟩ := hshell ξ e he he16
  obtain ⟨hrlp, hrsq⟩ := hradial ξ rm hrm hrmY
  have heq (η : ℍ) : error η = shape η + radial η := by
    dsimp only [error, shape, radial]
    ring
  have hel : MemLp error 2 flatArea :=
    MeasureTheory.MemLp.ae_eq
      (Eventually.of_forall fun η => (heq η).symm) (hslp.add hrlp)
  have hsi : Integrable (fun η : ℍ => ‖shape η‖ ^ 2) flatArea :=
    (memLp_two_iff_integrable_sq_norm hslp.aestronglyMeasurable).1 hslp
  have hri : Integrable (fun η : ℍ => ‖radial η‖ ^ 2) flatArea :=
    (memLp_two_iff_integrable_sq_norm hrlp.aestronglyMeasurable).1 hrlp
  have hei : Integrable (fun η : ℍ => ‖error η‖ ^ 2) flatArea :=
    (memLp_two_iff_integrable_sq_norm hel.aestronglyMeasurable).1 hel
  have hrbound : (∫ η : ℍ, ‖radial η‖ ^ 2 ∂flatArea) ≤
      4 * Cᵣ * e ^ 2 * (ξ.im ^ 2)⁻¹ := by
    calc
      _ ≤ Cᵣ * (ξ.im ^ 4)⁻¹ * rm ^ 2 := hrsq
      _ ≤ Cᵣ * (ξ.im ^ 4)⁻¹ * (2 * e * ξ.im) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrm.le hrmUpper 2) (by positivity)
      _ = _ := by field_simp [ξ.im_pos.ne']; ring
  refine ⟨hel, ?_⟩
  calc
    _ ≤ ∫ η : ℍ, 2 * ‖shape η‖ ^ 2 + 2 * ‖radial η‖ ^ 2 ∂flatArea := by
      apply integral_mono_ae hei ((hsi.const_mul 2).add (hri.const_mul 2))
      exact Eventually.of_forall fun η => by
        change ‖error η‖ ^ 2 ≤ 2 * ‖shape η‖ ^ 2 + 2 * ‖radial η‖ ^ 2
        rw [heq η]
        exact mixed_invariant_two_square_bound _ _
    _ = 2 * (∫ η : ℍ, ‖shape η‖ ^ 2 ∂flatArea) +
        2 * (∫ η : ℍ, ‖radial η‖ ^ 2 ∂flatArea) := by
      rw [integral_add (hsi.const_mul _) (hri.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ 2 * (Cₛ * e ^ 2 * (ξ.im ^ 2)⁻¹) + 2 * (4 * Cᵣ * e ^ 2 * (ξ.im ^ 2)⁻¹) :=
      add_le_add (mul_le_mul_of_nonneg_left hssq (by norm_num))
        (mul_le_mul_of_nonneg_left hrbound (by norm_num))
    _ = _ := by ring

end LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation
