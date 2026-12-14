module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicMixedKernelSource
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicPassiveInputZero
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonInvariantFourGrouping
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonInvariantSixDomainExchange
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonNativeRadialComparison

/-!
# Removing the actual inner cut with the outer cut fixed

The original simple-input estimate controls the reflected inner error.
The positive outer cut turns its ordinary outer integral into a pair of
cross kernels. Scalar row square bounds then control the error on the
original coefficient cylinder. The inner limit precedes the outer one.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set Metric MeasureTheory Filter Topology
open scoped UpperHalfPlane ComplexConjugate ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation

open Surfaces LiZhongQC GammaMeasurableBeltrami WeilPetersson
open WeilPetersson.SourceKernel (cauchySquare)

private instance mixedInnerCutFlat_sigmaFinite : SigmaFinite flatArea := by
  apply SigmaFinite.of_map flatArea UpperHalfPlane.measurableEmbedding_coe.measurable.aemeasurable
  rw [map_flat_coe]
  infer_instance

private theorem mixed_inner_square_swap (a b : ℂ) : cauchySquare a b = cauchySquare b a := by
  unfold cauchySquare
  congr 1
  ring

private theorem mixed_inner_cross_measurable :
    Measurable (fun v : ℍ × ℍ => cauchySquare v.1 (conj (v.2 : ℂ))) := by
  change Measurable (fun v : ℍ × ℍ => (1 : ℂ) / ((v.1 : ℂ) - conj (v.2 : ℂ)) ^ 2)
  exact measurable_const.div
    (((UpperHalfPlane.measurable_coe.comp measurable_fst).fun_sub
      (Complex.continuous_conj.measurable.comp
        (UpperHalfPlane.measurable_coe.comp measurable_snd))).pow_const 2)

private theorem mixed_inner_cut_integral_measurable
    (μ : ℍ → ℂ) (hμ : Measurable μ) (t : ℝ) :
    Measurable (fun v : ℍ × ℍ => -(1 / (Real.pi : ℂ)) * ∫ σ : ℍ,
      μ σ * cauchySquare σ (conj (v.1 : ℂ)) *
        SourceKernel.invariantFourSameHalfKernel t σ v.2 ∂flatArea) := by
  have hc : Measurable (fun a : (ℍ × ℍ) × ℍ =>
      SourceKernel.invariantFourSameHalfKernel t a.2 a.1.2) :=
    SourceKernel.invariantFourSameHalfKernel_comp_measurable (fun a : (ℍ × ℍ) × ℍ => a.2)
      (fun a : (ℍ × ℍ) × ℍ => a.1.2) measurable_snd
      (measurable_snd.comp measurable_fst) t
  have hk : Measurable (fun a : (ℍ × ℍ) × ℍ =>
      cauchySquare a.2 (conj (a.1.1 : ℂ))) :=
    mixed_inner_cross_measurable.comp
      (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
  have hm : Measurable (fun a : (ℍ × ℍ) × ℍ =>
      μ a.2 * cauchySquare a.2 (conj (a.1.1 : ℂ)) *
        SourceKernel.invariantFourSameHalfKernel t a.2 a.1.2) :=
    ((hμ.comp measurable_snd).fun_mul hk).fun_mul hc
  have hInt : Measurable (fun v : ℍ × ℍ => ∫ σ : ℍ,
      μ σ * cauchySquare σ (conj (v.1 : ℂ)) *
        SourceKernel.invariantFourSameHalfKernel t σ v.2 ∂flatArea) :=
    (hm.stronglyMeasurable.integral_prod_right' (ν := flatArea)).measurable
  exact measurable_const.fun_mul hInt

private theorem mixed_inner_difference_measurable
    (μ : ℍ → ℂ) (H₀ H₁ : ℍ → ℍ → ℂ) (hμ : Measurable μ)
    (h₀ : Measurable (fun v : ℍ × ℍ => H₀ v.1 v.2))
    (h₁ : Measurable (fun v : ℍ × ℍ => H₁ v.1 v.2)) (e : ℝ) :
    Measurable (fun a : (ℍ × ℍ) × ℍ => μ a.2 *
      conj (H₁ a.2 a.1.2 - H₀ a.2 a.1.2) *
        SourceKernel.invariantFourSameHalfKernel e a.2 a.1.1) := by
  have hcut : Measurable (fun a : (ℍ × ℍ) × ℍ =>
      SourceKernel.invariantFourSameHalfKernel e a.2 a.1.1) :=
    SourceKernel.invariantFourSameHalfKernel_comp_measurable (fun a : (ℍ × ℍ) × ℍ => a.2)
      (fun a : (ℍ × ℍ) × ℍ => a.1.1) measurable_snd
      (measurable_fst.comp measurable_fst) e
  have ht : Measurable (fun a : (ℍ × ℍ) × ℍ => H₁ a.2 a.1.2) :=
    h₁.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hh : Measurable (fun a : (ℍ × ℍ) × ℍ => H₀ a.2 a.1.2) :=
    h₀.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  exact ((hμ.comp measurable_snd).fun_mul
    (Complex.continuous_conj.measurable.comp (ht.fun_sub hh))).fun_mul hcut

private theorem mixed_inner_density_measurable
    (u v : ℍ → ℂ) (D : (ℍ × ℍ) → ℍ → ℂ) (hu : Measurable u) (hv : Measurable v)
    (hD : Measurable (fun a : (ℍ × ℍ) × ℍ => D a.1 a.2)) :
    Measurable (fun a : ℍ × ℍ => conj (v a.1) * u a.2 *
      conj (-(Real.pi : ℂ) * cauchySquare a.1 (conj (a.2 : ℂ)) *
        ∫ ρ : ℍ, D a ρ ∂flatArea)) := by
  have hInt : Measurable (fun a : ℍ × ℍ => ∫ ρ : ℍ, D a ρ ∂flatArea) :=
    (hD.stronglyMeasurable.integral_prod_right' (ν := flatArea)).measurable
  have hk : Measurable (fun a : ℍ × ℍ =>
      -(Real.pi : ℂ) * cauchySquare a.1 (conj (a.2 : ℂ))) :=
    measurable_const.fun_mul mixed_inner_cross_measurable
  exact ((Complex.continuous_conj.measurable.comp (hv.comp measurable_fst)).fun_mul
    (hu.comp measurable_snd)).fun_mul
      (Complex.continuous_conj.measurable.comp (hk.fun_mul hInt))

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} (p : ℍ → X)
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)

include hp in
/-- With the original positive outer exclusion fixed, removing the actual
reflected inner exclusion gives an integrable error density with an L1
mass bound and an original ordered integral tending to zero. The error
includes the second term's original minus-pi factor before outer integration.
No convergence of arbitrary hard truncations in L2 is assumed. -/
theorem canonicalMixedSecondInput_fixed_outer_inner_cut_error_tendsto
    (φ qj qk : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F) :
    let μ := NativeHarmonicBeltrami.coefficient R p φ
    let H : ℍ → ℍ → ℂ := fun ρ η =>
      hilbertHSmooth (canonicalPassiveWeightedKernelInput R p φ ρ 0) η
    let Ht : ℝ → ℍ → ℍ → ℂ := fun t ρ η => -(1 / (Real.pi : ℂ)) *
      ∫ σ : ℍ, μ σ * cauchySquare σ (conj (ρ : ℂ)) *
        SourceKernel.invariantFourSameHalfKernel t σ η ∂flatArea
    let inner : ℝ → ℝ → ℍ × ℍ → ℍ → ℂ := fun e t v ρ =>
      μ ρ * conj (Ht t ρ v.2 - H ρ v.2) * SourceKernel.invariantFourSameHalfKernel e ρ v.1
    let density : ℝ → ℝ → ℍ × ℍ → ℂ := fun e t v =>
      conj (harmonicPlane R p qk v.1) * harmonicPlane R p qj v.2 *
        conj (-(Real.pi : ℂ) * cauchySquare v.1 (conj (v.2 : ℂ)) *
          ∫ ρ : ℍ, inner e t v ρ ∂flatArea)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : ℝ, 0 < e →
      (∀ t : ℝ, 0 < t → t < 1 / 16 →
        (∀ v : ℍ × ℍ, Integrable (inner e t v) flatArea) ∧
          Integrable (density e t) ((flatArea.restrict F).prod flatArea) ∧
          ‖∫ ξ : ℍ in F, ∫ η : ℍ, density e t (ξ, η) ∂flatArea ∂flatArea‖ ≤ C / e ^ 2 * t ∧
          (∫ v : ℍ × ℍ, ‖density e t v‖ ∂((flatArea.restrict F).prod flatArea)) ≤ C / e ^ 2 * t) ∧
      Tendsto (fun t : ℝ => ∫ ξ : ℍ in F,
        ∫ η : ℍ, density e t (ξ, η) ∂flatArea ∂flatArea)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
  let μ := NativeHarmonicBeltrami.coefficient R p φ
  let H : ℍ → ℍ → ℂ := fun ρ η =>
    hilbertHSmooth (canonicalPassiveWeightedKernelInput R p φ ρ 0) η
  let Ht : ℝ → ℍ → ℍ → ℂ := fun t ρ η => -(1 / (Real.pi : ℂ)) *
    ∫ σ : ℍ, μ σ * cauchySquare σ (conj (ρ : ℂ)) *
      SourceKernel.invariantFourSameHalfKernel t σ η ∂flatArea
  let inner : ℝ → ℝ → ℍ × ℍ → ℍ → ℂ := fun e t v ρ =>
    μ ρ * conj (Ht t ρ v.2 - H ρ v.2) * SourceKernel.invariantFourSameHalfKernel e ρ v.1
  let density : ℝ → ℝ → ℍ × ℍ → ℂ := fun e t v =>
    conj (harmonicPlane R p qk v.1) * harmonicPlane R p qj v.2 *
      conj (-(Real.pi : ℂ) * cauchySquare v.1 (conj (v.2 : ℂ)) *
        ∫ ρ : ℍ, inner e t v ρ ∂flatArea)
  let b : Ambient := (NativeHarmonicBeltrami.ofQuadratic R p hp qj).val
  let g : ℍ → ℍ → ℂ := fun ξ η => harmonicPlane R p qj η * cauchySquare (conj (η : ℂ)) ξ
  let W : ℍ → ℍ → ℝ := SourceKernel.absoluteCrossPair
  have hμm := (NativeHarmonicBeltrami.coefficient_continuous R p hp φ).measurable
  have hμjm : Measurable (fun η : ℍ => harmonicPlane R p qj η) := by
    simpa only [harmonicPlane_eq_coefficient] using
      (NativeHarmonicBeltrami.coefficient_continuous R p hp qj).measurable
  have hμkm : Measurable (fun ξ : ℍ => harmonicPlane R p qk ξ) := by
    simpa only [harmonicPlane_eq_coefficient] using
      (NativeHarmonicBeltrami.coefficient_continuous R p hp qk).measurable
  have hHm : Measurable (fun v : ℍ × ℍ => H v.1 v.2) :=
    canonicalPassiveWeightedKernelInput_zero_hilbert_jointly_measurable R p hp φ
  have hHtm (t : ℝ) : Measurable (fun v : ℍ × ℍ => Ht t v.1 v.2) :=
    mixed_inner_cut_integral_measurable μ hμm t
  have him (e t : ℝ) : Measurable (fun a : (ℍ × ℍ) × ℍ => inner e t a.1 a.2) :=
    mixed_inner_difference_measurable μ H (Ht t) hμm hHm (hHtm t) e
  have hdm (e t : ℝ) : Measurable (density e t) :=
    mixed_inner_density_measurable _ _ (inner e t) hμjm hμkm (him e t)
  obtain ⟨M, hM, hMb⟩ := QuadraticBergman.uniformizedQuadratic_weightedBound R p hp φ
  obtain ⟨Mk, hMk, hMkb⟩ := QuadraticBergman.uniformizedQuadratic_weightedBound R p hp qk
  have hμ (ρ : ℍ) : ‖μ ρ‖ ≤ M := by
    rw [NativeHarmonicBeltrami.norm_coefficient]
    exact hMb (ρ : ℂ) ρ.im_pos
  have hμk (ξ : ℍ) : ‖harmonicPlane R p qk ξ‖ ≤ Mk := by
    rw [harmonicPlane_eq_coefficient, NativeHarmonicBeltrami.norm_coefficient]
    exact hMkb (ξ : ℂ) ξ.im_pos
  have hHb (t : ℝ) (ht : 0 < t) (ht16 : t < 1 / 16) (ρ η : ℍ) :
      ‖Ht t ρ η - H ρ η‖ ≤ 4096 * M * t * ‖cauchySquare (conj (ρ : ℂ)) η‖ := by
    have hb := SourceKernel.actual_invariant_error_bound R p hp φ M hM hMb η ρ ht ht16
    dsimp only [SourceKernel.actualInvariantExterior] at hb
    rw [SourceKernel.four_inner_original_integral
      (NativeHarmonicBeltrami.coefficient R p φ) t ht ρ η] at hb
    simpa only [Ht, H, μ, canonicalPassiveWeightedKernelInput_zero,
      mixed_inner_square_swap (η : ℂ) (conj (ρ : ℂ))] using hb
  let Dg : ℝ := ‖b‖ ^ 2 * Real.pi / 4
  let Dw : ℝ := SourceKernel.squareRowMass ^ 2 * Real.pi / 4
  let B : ℝ := Real.pi * Mk * (4096 * M ^ 2) * ((Dg + Dw) / 2)
  have hB : 0 ≤ B := by dsimp only [B, Dg, Dw]; positivity
  have hg (ξ : ℍ) : MemLp (g ξ) 2 flatArea ∧
      (∫ η : ℍ, ‖g ξ η‖ ^ 2 ∂flatArea) ≤ Dg * (ξ.im ^ 2)⁻¹ := by
    have hb : (fun η : ℍ => b η) =ᵐ[flatArea] fun η : ℍ => harmonicPlane R p qj η := by
      have h := ae_hyperbolic_iff.mp (NativeHarmonicBeltrami.ofQuadratic_coe_ae R p hp qj)
      change ∀ᵐ η : ℍ ∂flatArea, (b η : ℂ) = NativeHarmonicBeltrami.coefficient R p qj η at h
      filter_upwards [h] with η hη
      rw [harmonicPlane_eq_coefficient]
      exact hη
    have hga := SourceKernel.squareAmbient_mul_memLp_two b
      (fun η : ℍ => cauchySquare (conj (η : ℂ)) ξ) (SourceKernel.squareAnchor_memLp_two ξ)
    have heq : (fun η : ℍ => b η * cauchySquare (conj (η : ℂ)) ξ) =ᵐ[flatArea] g ξ :=
      hb.mono fun η hη => congrArg (fun z : ℂ => z * cauchySquare (conj (η : ℂ)) ξ) hη
    refine ⟨MeasureTheory.MemLp.ae_eq heq hga.1, ?_⟩
    calc
      _ = ∫ η : ℍ, ‖b η * cauchySquare (conj (η : ℂ)) ξ‖ ^ 2 ∂flatArea :=
        integral_congr_ae (heq.mono fun η hη => (congrArg (fun z : ℂ => ‖z‖ ^ 2) hη).symm)
      _ ≤ ‖b‖ ^ 2 * ∫ η : ℍ, ‖cauchySquare (conj (η : ℂ)) ξ‖ ^ 2 ∂flatArea := hga.2
      _ ≤ ‖b‖ ^ 2 * (Real.pi / (4 * ξ.im ^ 2)) :=
        mul_le_mul_of_nonneg_left (SourceKernel.squareAnchor_integral_le ξ) (sq_nonneg _)
      _ = _ := by dsimp only [Dg]; ring
  have hW (ξ : ℍ) : MemLp (W ξ) 2 flatArea ∧
      (∫ η : ℍ, (W ξ η) ^ 2 ∂flatArea) ≤ Dw * (ξ.im ^ 2)⁻¹ := by
    have hw := SourceKernel.absoluteCrossPair_row_memLp_two ξ
    refine ⟨hw.1, ?_⟩
    calc
      _ = ∫ η : ℍ, ‖W ξ η‖ ^ 2 ∂flatArea := by simp only [Real.norm_eq_abs, sq_abs]
      _ ≤ SourceKernel.squareRowMass ^ 2 *
          ∫ η : ℍ, ‖cauchySquare (conj (η : ℂ)) ξ‖ ^ 2 ∂flatArea := hw.2
      _ ≤ SourceKernel.squareRowMass ^ 2 * (Real.pi / (4 * ξ.im ^ 2)) :=
        mul_le_mul_of_nonneg_left (SourceKernel.squareAnchor_integral_le ξ) (sq_nonneg _)
      _ = _ := by dsimp only [Dw]; ring
  have hpair (ξ : ℍ) : Integrable (fun η : ℍ => ‖g ξ η‖ * W ξ η) flatArea ∧
      (∫ η : ℍ, ‖g ξ η‖ * W ξ η ∂flatArea) ≤ ((Dg + Dw) / 2) * (ξ.im ^ 2)⁻¹ := by
    have hi := (MeasureTheory.MemLp.norm (hg ξ).1).integrable_mul (hW ξ).1
    have hgi := (memLp_two_iff_integrable_sq_norm (hg ξ).1.aestronglyMeasurable).1 (hg ξ).1
    have hwi := (memLp_two_iff_integrable_sq (hW ξ).1.aestronglyMeasurable).1 (hW ξ).1
    refine ⟨hi, ?_⟩
    calc
      _ ≤ ∫ η : ℍ, (‖g ξ η‖ ^ 2 + (W ξ η) ^ 2) / 2 ∂flatArea :=
        integral_mono_ae hi ((hgi.add hwi).div_const 2) (Eventually.of_forall fun η => by
          change ‖g ξ η‖ * W ξ η ≤ (‖g ξ η‖ ^ 2 + (W ξ η) ^ 2) / 2
          nlinarith only [sq_nonneg (‖g ξ η‖ - W ξ η)])
      _ = ((∫ η : ℍ, ‖g ξ η‖ ^ 2 ∂flatArea) + ∫ η : ℍ, (W ξ η) ^ 2 ∂flatArea) / 2 := by
        rw [integral_div, integral_add hgi hwi]
      _ ≤ (Dg * (ξ.im ^ 2)⁻¹ + Dw * (ξ.im ^ 2)⁻¹) / 2 := by
        gcongr
        · exact (hg ξ).2
        · exact (hW ξ).2
      _ = _ := by ring
  have hinner (e t : ℝ) (he : 0 < e) (ht : 0 < t) (ht16 : t < 1 / 16) (v : ℍ × ℍ) :
      Integrable (inner e t v) flatArea ∧
        ‖∫ ρ : ℍ, inner e t v ρ ∂flatArea‖ ≤ (4096 * M ^ 2 / e ^ 2) * t * W v.1 v.2 := by
    let c : ℍ → ℝ := fun ρ =>
      ‖cauchySquare (conj (ρ : ℂ)) v.1‖ * ‖cauchySquare (conj (ρ : ℂ)) v.2‖
    have hc : Integrable c flatArea :=
      (MeasureTheory.MemLp.norm (SourceKernel.squareAnchor_memLp_two v.1)).integrable_mul
        (MeasureTheory.MemLp.norm (SourceKernel.squareAnchor_memLp_two v.2))
    have hmass : (∫ ρ : ℍ, c ρ ∂flatArea) = W v.1 v.2 := by
      dsimp only [W, SourceKernel.absoluteCrossPair]
      apply integral_congr_ae
      exact Eventually.of_forall fun ρ => by
        change SourceKernel.squareCrossNorm ρ v.1 * SourceKernel.squareCrossNorm ρ v.2 =
          SourceKernel.squareCrossNorm v.2 ρ * SourceKernel.squareCrossNorm ρ v.1
        rw [SourceKernel.squareCrossNorm_symm v.2 ρ, mul_comm]
    have hb (ρ : ℍ) : ‖inner e t v ρ‖ ≤ (4096 * M ^ 2 / e ^ 2) * t * c ρ := by
      dsimp only [inner]
      simp only [norm_mul, Complex.norm_conj]
      calc
        _ ≤ M * (4096 * M * t * ‖cauchySquare (conj (ρ : ℂ)) v.2‖) *
            (‖cauchySquare (conj (ρ : ℂ)) v.1‖ / e ^ 2) := by
          gcongr
          · exact hμ ρ
          · exact hHb t ht ht16 ρ v.2
          · exact SourceKernel.invariantFourSameHalfKernel_cross_bound e he ρ v.1
        _ = _ := by dsimp only [c]; ring
    have hi : Integrable (inner e t v) flatArea := by
      apply (hc.const_mul ((4096 * M ^ 2 / e ^ 2) * t)).mono'
        ((him e t).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      exact Eventually.of_forall hb
    refine ⟨hi, ?_⟩
    calc
      _ ≤ ∫ ρ : ℍ, ‖inner e t v ρ‖ ∂flatArea := norm_integral_le_integral_norm _
      _ ≤ ∫ ρ : ℍ, ((4096 * M ^ 2 / e ^ 2) * t) * c ρ ∂flatArea :=
        integral_mono_ae hi.norm (hc.const_mul _) (Eventually.of_forall hb)
      _ = _ := by rw [integral_const_mul, hmass]
  have hrow (e t : ℝ) (he : 0 < e) (ht : 0 < t) (ht16 : t < 1 / 16) (ξ : ℍ) :
      Integrable (fun η : ℍ => density e t (ξ, η)) flatArea ∧
        (∫ η : ℍ, ‖density e t (ξ, η)‖ ∂flatArea) ≤ B / e ^ 2 * t * (ξ.im ^ 2)⁻¹ := by
    have hb (η : ℍ) : ‖density e t (ξ, η)‖ ≤
        (Real.pi * Mk * (4096 * M ^ 2) / e ^ 2 * t) * (‖g ξ η‖ * W ξ η) := by
      dsimp only [density]
      simp only [norm_mul, Complex.norm_conj, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      calc
        _ ≤ Mk * ‖harmonicPlane R p qj η‖ *
            (Real.pi * ‖cauchySquare ξ (conj (η : ℂ))‖ *
              ((4096 * M ^ 2 / e ^ 2) * t * W ξ η)) := by
          gcongr
          · exact hμk ξ
          · exact (hinner e t he ht ht16 (ξ, η)).2
        _ = _ := by
          rw [mixed_inner_square_swap (ξ : ℂ) (conj (η : ℂ))]
          simp only [g, norm_mul]
          ring
    have hi : Integrable (fun η : ℍ => density e t (ξ, η)) flatArea := by
      apply ((hpair ξ).1.const_mul (Real.pi * Mk * (4096 * M ^ 2) / e ^ 2 * t)).mono'
        ((hdm e t).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      exact Eventually.of_forall hb
    refine ⟨hi, ?_⟩
    calc
      _ ≤ ∫ η : ℍ, (Real.pi * Mk * (4096 * M ^ 2) / e ^ 2 * t) * (‖g ξ η‖ * W ξ η) ∂flatArea :=
        integral_mono_ae hi.norm ((hpair ξ).1.const_mul _) (Eventually.of_forall hb)
      _ = (Real.pi * Mk * (4096 * M ^ 2) / e ^ 2 * t) *
          ∫ η : ℍ, ‖g ξ η‖ * W ξ η ∂flatArea := integral_const_mul _ _
      _ ≤ (Real.pi * Mk * (4096 * M ^ 2) / e ^ 2 * t) *
          (((Dg + Dw) / 2) * (ξ.im ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (hpair ξ).2 (by positivity)
      _ = _ := by dsimp only [B]; ring
  have hh := SourceKernel.square_inverseHeight_integrable R hp P F hF
  let A : ℝ := ∫ ξ : ℍ in F, (ξ.im ^ 2)⁻¹ ∂flatArea
  have hA : 0 ≤ A := integral_nonneg fun ξ => by positivity
  refine ⟨B * A, mul_nonneg hB hA, ?_⟩
  intro e he
  have htotal (t : ℝ) (ht : 0 < t) (ht16 : t < 1 / 16) :
      (∀ v : ℍ × ℍ, Integrable (inner e t v) flatArea) ∧
        Integrable (density e t) ((flatArea.restrict F).prod flatArea) ∧
        ‖∫ ξ : ℍ in F, ∫ η : ℍ, density e t (ξ, η) ∂flatArea ∂flatArea‖ ≤ (B * A) / e ^ 2 * t ∧
        (∫ v : ℍ × ℍ, ‖density e t v‖ ∂((flatArea.restrict F).prod flatArea)) ≤
          (B * A) / e ^ 2 * t := by
    have hm : Integrable (fun ξ : ℍ => ∫ η : ℍ, ‖density e t (ξ, η)‖ ∂flatArea)
        (flatArea.restrict F) := by
      apply (hh.const_mul (B / e ^ 2 * t)).mono'
        (hdm e t).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      exact Eventually.of_forall fun ξ => by
        rw [Real.norm_of_nonneg (integral_nonneg fun η => norm_nonneg _)]
        exact (hrow e t he ht ht16 ξ).2
    have hj : Integrable (density e t) ((flatArea.restrict F).prod flatArea) :=
      (integrable_prod_iff (hdm e t).aestronglyMeasurable).2
        ⟨Eventually.of_forall fun ξ => (hrow e t he ht ht16 ξ).1, hm⟩
    have hL1 : (∫ v : ℍ × ℍ, ‖density e t v‖ ∂((flatArea.restrict F).prod flatArea)) ≤
        (B * A) / e ^ 2 * t := by
      calc
        _ = ∫ ξ : ℍ in F, ∫ η : ℍ, ‖density e t (ξ, η)‖ ∂flatArea ∂flatArea :=
          integral_prod _ hj.norm
        _ ≤ ∫ ξ : ℍ in F, (B / e ^ 2 * t) * (ξ.im ^ 2)⁻¹ ∂flatArea :=
          integral_mono_ae hm (hh.const_mul _)
            (Eventually.of_forall fun ξ => (hrow e t he ht ht16 ξ).2)
        _ = (B / e ^ 2 * t) * A := integral_const_mul _ _
        _ = _ := by ring
    refine ⟨fun v => (hinner e t he ht ht16 v).1, hj, ?_, hL1⟩
    calc
      _ = ‖∫ v : ℍ × ℍ, density e t v ∂((flatArea.restrict F).prod flatArea)‖ :=
        congrArg norm (integral_prod _ hj).symm
      _ ≤ ∫ v : ℍ × ℍ, ‖density e t v‖ ∂((flatArea.restrict F).prod flatArea) :=
        norm_integral_le_integral_norm _
      _ ≤ (B * A) / e ^ 2 * t := hL1
  refine ⟨htotal, ?_⟩
  apply tendsto_zero_iff_norm_tendsto_zero.2
  apply squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _)
    (show ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖∫ ξ : ℍ in F, ∫ η : ℍ, density e t (ξ, η) ∂flatArea ∂flatArea‖ ≤ (B * A) / e ^ 2 * t from by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16)] with t ht
      exact (htotal t ht.1 ht.2).2.2.1)
  have hId : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [mul_zero] using hId.const_mul ((B * A) / e ^ 2)

end LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation
