module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicMixedSecondBallL2
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonNativeRadialComparison
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The actual second mixed input and its centered radial remainder

The constant pole value integrates to zero on each centered annulus.
The original scalar radial principal value therefore differs from a fixed
positive radial integral by the local integrable remainder on the small
disc. Its existing scalar square estimate controls that actual error.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set Metric MeasureTheory Filter Topology
open scoped UpperHalfPlane ComplexConjugate ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation

open Surfaces LiZhongQC GammaMeasurableBeltrami WeilPetersson

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} (p : ℍ → X)
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)

include hp in
private theorem mixed_actual_annulus_remainder_tendsto
    (φ : HolomorphicQuadraticDifferential R.toRiemannAtlas) (ξ η : ℍ) {r : ℝ} (_hr : 0 < r)
    (hi : let f := SourceKernel.upperExtension (fun ρ : ℍ => harmonicPlane R p φ ρ *
      conj (hilbertHSmooth (canonicalPassiveWeightedKernelInput R p φ ρ 0) η))
      IntegrableOn (fun ρ : ℂ => (f ρ - f ξ) / (ρ - ξ) ^ 2) (ball (ξ : ℂ) r)) :
    let f := SourceKernel.upperExtension (fun ρ : ℍ => harmonicPlane R p φ ρ *
      conj (hilbertHSmooth (canonicalPassiveWeightedKernelInput R p φ ρ 0) η))
    let rem : ℂ → ℂ := fun ρ => (f ρ - f ξ) / (ρ - ξ) ^ 2
    Tendsto (fun s : ℝ => ∫ ρ : ℂ in annulusAt (ξ : ℂ) s r, rem ρ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ ρ : ℂ in ball (ξ : ℂ) r, rem ρ)) := by
  let f := SourceKernel.upperExtension (fun ρ : ℍ => harmonicPlane R p φ ρ *
    conj (hilbertHSmooth (canonicalPassiveWeightedKernelInput R p φ ρ 0) η))
  let rem : ℂ → ℂ := fun ρ => (f ρ - f ξ) / (ρ - ξ) ^ 2
  have hfm : Measurable f := (actual_reflected_inner_input_jointly_measurable R p hp φ).comp
    (measurable_const.prodMk measurable_id)
  have hremm : Measurable rem := (hfm.sub_const _).div (by fun_prop)
  have hdom : Integrable ((ball (ξ : ℂ) r).indicator fun ρ => ‖rem ρ‖) volume :=
    (integrable_indicator_iff measurableSet_ball).2 hi.norm
  have hlim : Tendsto
      (fun s : ℝ => ∫ ρ : ℂ, (annulusAt (ξ : ℂ) s r).indicator rem ρ)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ ρ : ℂ, (ball (ξ : ℂ) r).indicator rem ρ)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      ((ball (ξ : ℂ) r).indicator fun ρ => ‖rem ρ‖)
    · exact Eventually.of_forall fun s =>
        (hremm.indicator measurableSet_annulusAt).aestronglyMeasurable
    · exact Eventually.of_forall fun s => Eventually.of_forall fun ρ => by
        by_cases hρ : ρ ∈ annulusAt (ξ : ℂ) s r
        · have hball : ρ ∈ ball (ξ : ℂ) r := by
            simpa only [mem_ball, dist_eq_norm] using hρ.2
          rw [indicator_of_mem hρ, indicator_of_mem hball]
        · rw [indicator_of_notMem hρ, norm_zero]
          exact indicator_nonneg (fun _ _ => norm_nonneg _) _
    · exact hdom
    · filter_upwards [volume.ae_ne (ξ : ℂ)] with ρ hρne
      by_cases hball : ρ ∈ ball (ξ : ℂ) r
      · have hd : 0 < ‖ρ - (ξ : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 hρne)
        have heq : (fun s : ℝ => (annulusAt (ξ : ℂ) s r).indicator rem ρ) =ᶠ[
            𝓝[>] (0 : ℝ)] fun _ => (ball (ξ : ℂ) r).indicator rem ρ := by
          filter_upwards [Ioo_mem_nhdsGT hd] with s hs
          rw [indicator_of_mem (show ρ ∈ annulusAt (ξ : ℂ) s r from
            ⟨hs.2, by simpa only [mem_ball, dist_eq_norm] using hball⟩), indicator_of_mem hball]
        exact (tendsto_congr' heq).2 tendsto_const_nhds
      · have hnot (s : ℝ) : ρ ∉ annulusAt (ξ : ℂ) s r := fun h =>
          hball (by simpa only [mem_ball, dist_eq_norm] using h.2)
        have heq : (fun s : ℝ => (annulusAt (ξ : ℂ) s r).indicator rem ρ) =
            fun _ => (0 : ℂ) := funext fun s => indicator_of_notMem (hnot s) rem
        rw [heq, indicator_of_notMem hball]
        exact tendsto_const_nhds
  simpa only [integral_indicator measurableSet_annulusAt,
    integral_indicator measurableSet_ball] using hlim

include hp in
/-- The original radial outer error of the actual second mixed input is
square integrable in the same inner evaluation point. Its squared norm is
at most a fixed constant times radius squared divided by outer height to
the fourth power. The inner reflected radial value is unchanged. -/
theorem canonicalMixedSecondInput_radial_error_square_bound
    (hcomm : LowDimensionalTopology.Unproved.Quasiconformal.ConformalCauchyCommutatorDifferentiation)
    (φ : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    let J₂ := fun (η : ℍ) => SourceKernel.upperExtension (fun ρ : ℍ => harmonicPlane R p φ ρ *
      conj (hilbertHSmooth (canonicalPassiveWeightedKernelInput R p φ ρ 0) η))
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ξ : ℍ) (r : ℝ), 0 < r → r ≤ ξ.im / 4 →
      let error : ℍ → ℂ := fun η =>
        (-(1 / (Real.pi : ℂ)) * ∫ ρ : ℂ in {ρ : ℂ | r < ‖ρ - ξ‖},
          J₂ η ρ / (ρ - ξ) ^ 2) - hilbertHSmooth (J₂ η) ξ
      MemLp error 2 flatArea ∧
        (∫ η : ℍ, ‖error η‖ ^ 2 ∂flatArea) ≤ C * (ξ.im ^ 4)⁻¹ * r ^ 2 := by
  let J₂ := fun (η : ℍ) => SourceKernel.upperExtension (fun ρ : ℍ => harmonicPlane R p φ ρ *
    conj (hilbertHSmooth (canonicalPassiveWeightedKernelInput R p φ ρ 0) η))
  obtain ⟨C₀, hC₀, hball⟩ := canonicalMixedSecondInput_ball_remainder_square_bound R p hp φ
  refine ⟨(1 / Real.pi) ^ 2 * C₀, by positivity, ?_⟩
  intro ξ r hr hrY
  let B : ℍ → ℂ := fun η => ∫ ρ : ℂ in ball (ξ : ℂ) r,
    (J₂ η ρ - J₂ η ξ) / (ρ - ξ) ^ 2
  let error : ℍ → ℂ := fun η =>
    (-(1 / (Real.pi : ℂ)) * ∫ ρ : ℂ in {ρ : ℂ | r < ‖ρ - ξ‖},
      J₂ η ρ / (ρ - ξ) ^ 2) - hilbertHSmooth (J₂ η) ξ
  obtain ⟨hBsections, hB, hBsq⟩ := hball ξ r hr hrY
  have herror : error =ᵐ[flatArea] fun η => (1 / (Real.pi : ℂ)) * B η := by
    filter_upwards [hBsections] with η hη
    let f : ℂ → ℂ := J₂ η
    let rem : ℂ → ℂ := fun ρ => (f ρ - f ξ) / (ρ - ξ) ^ 2
    let T : ℝ → ℂ := fun s => -(1 / (Real.pi : ℂ)) *
      ∫ ρ : ℂ in {ρ : ℂ | s < ‖ρ - ξ‖}, f ρ / (ρ - ξ) ^ 2
    have hpv : SourceKernel.PrincipalValueExists f ξ :=
      (canonicalBiparameterKernel_mixed_ordered_principal_values_of_commutator
        R p hcomm hp φ η).2.2.1 ξ
    have hfinite (s : ℝ) (hs : 0 < s) (hsr : s < r) :
        T s - T r = -(1 / (Real.pi : ℂ)) *
          ∫ ρ : ℂ in annulusAt (ξ : ℂ) s r, rem ρ := by
      have hsub : {ρ : ℂ | r < ‖ρ - ξ‖} ⊆ {ρ : ℂ | s < ‖ρ - ξ‖} :=
        fun ρ hρ => hsr.trans hρ
      have hF : IntegrableOn (fun ρ : ℂ => f ρ / (ρ - ξ) ^ 2)
          (annulusAt (ξ : ℂ) s r) := (hpv.1 s hs).mono_set fun ρ hρ => hρ.1
      have hAnnBall : annulusAt (ξ : ℂ) s r ⊆ ball (ξ : ℂ) r := by
        intro ρ hρ
        simpa only [mem_ball, dist_eq_norm] using hρ.2
      have hRem : IntegrableOn rem (annulusAt (ξ : ℂ) s r) := hη.mono_set hAnnBall
      have hconstant : (∫ ρ in annulusAt (ξ : ℂ) s r, f ρ / (ρ - ξ) ^ 2) -
          (∫ ρ in annulusAt (ξ : ℂ) s r, rem ρ) = 0 := by
        rw [← integral_sub hF hRem]
        calc
          _ = f ξ * ∫ ρ in annulusAt (ξ : ℂ) s r, 1 / (ρ - ξ) ^ 2 := by
            rw [← integral_const_mul]
            exact integral_congr_ae (Eventually.of_forall fun ρ => by dsimp only [rem]; ring)
          _ = 0 := by rw [integral_annulus_inv_sq (ξ : ℂ) hs hsr, mul_zero]
      have hdiff : (∫ ρ in {ρ : ℂ | s < ‖ρ - ξ‖}, f ρ / (ρ - ξ) ^ 2) -
          (∫ ρ in {ρ : ℂ | r < ‖ρ - ξ‖}, f ρ / (ρ - ξ) ^ 2) =
            ∫ ρ in annulusAt (ξ : ℂ) s r, rem ρ := by
        calc
          _ = ∫ ρ in {ρ : ℂ | s < ‖ρ - ξ‖} \ {ρ : ℂ | r < ‖ρ - ξ‖},
              f ρ / (ρ - ξ) ^ 2 :=
            (setIntegral_sdiff (measurableSet_lt measurable_const (by fun_prop))
              (hpv.1 s hs) hsub).symm
          _ = ∫ ρ in annulusAt (ξ : ℂ) s r, f ρ / (ρ - ξ) ^ 2 :=
            setIntegral_congr_set (SourceKernel.actual_exterior_sdiff_ae (ξ : ℂ) s r)
          _ = _ := sub_eq_zero.mp hconstant
      change -(1 / (Real.pi : ℂ)) * _ - -(1 / (Real.pi : ℂ)) * _ = _
      rw [← mul_sub, hdiff]
    have hann := mixed_actual_annulus_remainder_tendsto R p hp φ ξ η hr hη
    have hrhs : Tendsto (fun s : ℝ => T s - T r) (𝓝[>] (0 : ℝ))
        (𝓝 (-(1 / (Real.pi : ℂ)) * B η)) := by
      apply (tendsto_const_nhds.mul hann).congr'
      filter_upwards [Ioo_mem_nhdsGT hr] with s hs
      exact (hfinite s hs.1 hs.2).symm
    have he := tendsto_nhds_unique (hpv.2.sub_const (T r)) hrhs
    simpa only [error, T, f, neg_sub, neg_mul, neg_neg] using congrArg Neg.neg he
  have hE : MemLp error 2 flatArea :=
    MeasureTheory.MemLp.ae_eq herror.symm (hB.const_mul (1 / (Real.pi : ℂ)))
  refine ⟨hE, ?_⟩
  calc
    _ = ∫ η : ℍ, ‖(1 / (Real.pi : ℂ)) * B η‖ ^ 2 ∂flatArea :=
      integral_congr_ae (herror.mono fun η hη => congrArg (fun x : ℂ => ‖x‖ ^ 2) hη)
    _ = (1 / Real.pi) ^ 2 * ∫ η : ℍ, ‖B η‖ ^ 2 ∂flatArea := by
      simp_rw [norm_mul, mul_pow, norm_div, norm_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      exact integral_const_mul _ _
    _ ≤ (1 / Real.pi) ^ 2 * (C₀ * (ξ.im ^ 4)⁻¹ * r ^ 2) :=
      mul_le_mul_of_nonneg_left hBsq (sq_nonneg _)
    _ = _ := by ring

end LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation
