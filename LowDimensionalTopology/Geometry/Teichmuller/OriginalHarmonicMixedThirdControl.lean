module

public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonInvariantSixDomainExchange
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonNativeRadialComparison
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonKernelSquareBounds
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicMixedKernelSource
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicPassiveInputZero

/-!
# Bounds for the two independent harmonic Hilbert values

Each finite invariant exclusion is bounded by the ordinary absolute pair
of cross kernels. The existing radial comparison then bounds the actual
Hilbert value by the same pair in both spatial orientations.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set Filter MeasureTheory Topology
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation

open Surfaces GammaMeasurableBeltrami LiZhongQC WeilPetersson
open WeilPetersson.SourceKernel

private instance thirdFlat_sigmaFinite : SigmaFinite flatArea := by
  apply SigmaFinite.of_map flatArea UpperHalfPlane.measurableEmbedding_coe.measurable.aemeasurable
  rw [map_flat_coe]
  infer_instance

private theorem third_cross_conj (σ z : ℍ) :
    conj (cauchySquare (conj (σ : ℂ)) z) = cauchySquare σ (conj (z : ℂ)) := by
  simp only [cauchySquare, map_div₀, map_one, map_pow, map_sub, Complex.conj_conj]

private theorem third_cross_norm (σ z : ℍ) :
    ‖cauchySquare (conj (σ : ℂ)) z‖ = ‖cauchySquare σ (conj (z : ℂ))‖ := by
  rw [← third_cross_conj, norm_conj]

private theorem third_cross_composition (z ξ : ℍ) :
    Integrable (fun σ : ℍ => cauchySquare (conj (σ : ℂ)) z *
      cauchySquare σ (conj (ξ : ℂ))) flatArea ∧
      (∫ σ : ℍ, cauchySquare (conj (σ : ℂ)) z *
        cauchySquare σ (conj (ξ : ℂ)) ∂flatArea) =
        -(Real.pi : ℂ) * cauchySquare z (conj (ξ : ℂ)) := by
  have h := cauchySquare_composition z ξ
  have hi := h.1
  change Integrable _ ((volume : Measure ℂ).restrict upperHalf) at hi
  rw [← map_flat_coe] at hi
  refine ⟨UpperHalfPlane.measurableEmbedding_coe.integrable_map_iff.mp hi, ?_⟩
  have hm := UpperHalfPlane.measurableEmbedding_coe.integral_map (μ := flatArea)
    (fun σ : ℂ => cauchySquare (conj σ) z * cauchySquare σ (conj (ξ : ℂ)))
  rw [map_flat_coe] at hm
  exact hm.symm.trans h.2

private theorem third_cross_pair_integrable (z ξ : ℍ) :
    Integrable (fun σ : ℍ => ‖cauchySquare σ (conj (z : ℂ))‖ *
      ‖cauchySquare σ (conj (ξ : ℂ))‖) flatArea := by
  apply (third_cross_composition z ξ).1.norm.congr
  exact Eventually.of_forall fun σ => by
    dsimp only
    rw [norm_mul, third_cross_norm]

private theorem third_cross_norm_le_pair (z ξ : ℍ) :
    ‖cauchySquare z (conj (ξ : ℂ))‖ ≤ absoluteCrossPair z ξ / Real.pi := by
  have hn : Real.pi * ‖cauchySquare z (conj (ξ : ℂ))‖ ≤ absoluteCrossPair z ξ := by
    calc
      _ = ‖∫ σ : ℍ, cauchySquare (conj (σ : ℂ)) z *
          cauchySquare σ (conj (ξ : ℂ)) ∂flatArea‖ := by
        rw [(third_cross_composition z ξ).2, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      _ ≤ ∫ σ : ℍ, ‖cauchySquare (conj (σ : ℂ)) z *
          cauchySquare σ (conj (ξ : ℂ))‖ ∂flatArea := norm_integral_le_integral_norm _
      _ = absoluteCrossPair z ξ := by
        rw [absoluteCrossPair_literal]
        apply integral_congr_ae
        exact Eventually.of_forall fun σ => by
          dsimp only
          rw [norm_mul, third_cross_norm]
  exact (le_div_iff₀ Real.pi_pos).2 (by simpa only [mul_comm] using hn)

private theorem third_upperExtension_integral (f : ℍ → ℂ) :
    (∫ w : ℂ, upperExtension f w) = ∫ η : ℍ, f η ∂flatArea := by
  have he : upperHalf.indicator (upperExtension f) = upperExtension f := by
    funext w
    by_cases hw : w ∈ upperHalf
    · exact indicator_of_mem hw _
    · simp only [indicator_of_notMem hw, upperExtension, show ¬0 < w.im from hw, dite_false]
  calc
    _ = ∫ w : ℂ, upperHalf.indicator (upperExtension f) w := by rw [he]
    _ = ∫ w : ℂ in upperHalf, upperExtension f w :=
      integral_indicator isOpen_upperHalf.measurableSet
    _ = ∫ η : ℍ, upperExtension f η ∂flatArea := by
      rw [← map_flat_coe]
      exact UpperHalfPlane.measurableEmbedding_coe.integral_map _
    _ = _ := integral_congr_ae (Eventually.of_forall fun η => by
      change upperExtension f (η : ℂ) = f η
      rw [upperExtension, dite_eq_left (show 0 < (η : ℂ).im from η.im_pos)])

private theorem third_finite_plane (μ : ℍ → ℂ) (e : ℝ) (he : 0 < e) (z ξ : ℍ) :
    (∫ σ : ℍ, μ σ * cauchySquare σ (conj (z : ℂ)) *
        invariantFourSameHalfKernel e σ ξ ∂flatArea) =
      ∫ σ : ℂ in actualInvariantExterior ξ e, innerInput μ z σ / (σ - ξ) ^ 2 := by
  have hD : MeasurableSet (actualInvariantExterior ξ e) := by
    unfold actualInvariantExterior
    exact measurableSet_lt (by fun_prop) (by fun_prop)
  rw [← integral_indicator hD]
  rw [← third_upperExtension_integral]
  apply integral_congr_ae
  exact Eventually.of_forall fun σ => by
    change upperExtension (fun a : ℍ => μ a * cauchySquare a (conj (z : ℂ)) *
      invariantFourSameHalfKernel e a ξ) σ =
        (actualInvariantExterior ξ e).indicator
          (fun w : ℂ => innerInput μ z w / (w - ξ) ^ 2) σ
    by_cases hσ : 0 < σ.im
    · have hExt : upperExtension (fun a : ℍ => μ a * cauchySquare a (conj (z : ℂ)) *
          invariantFourSameHalfKernel e a ξ) σ =
        μ ⟨σ, hσ⟩ * cauchySquare σ (conj (z : ℂ)) *
          invariantFourSameHalfKernel e ⟨σ, hσ⟩ ξ := by
        simp only [upperExtension, hσ, dite_true]
      rw [hExt]
      rw [invariantFourSameHalfKernel_original_exclusion e he]
      by_cases hcut : e * ‖σ - conj (ξ : ℂ)‖ < ‖σ - ξ‖
      · rw [indicator_of_mem (show σ ∈ actualInvariantExterior ξ e from hcut)]
        simp only [hcut, ite_eq_left, innerInput, upperExtension, hσ, dite_true, cauchySquare]
        ring
      · rw [indicator_of_notMem (show σ ∉ actualInvariantExterior ξ e from hcut)]
        simp only [hcut, ↓reduceIte, mul_zero]
    · have hInp : innerInput μ z σ = 0 := by
        simp only [innerInput, upperExtension, hσ, dite_false]
      have hExt : upperExtension (fun a : ℍ => μ a * cauchySquare a (conj (z : ℂ)) *
          invariantFourSameHalfKernel e a ξ) σ = 0 := by
        simp only [upperExtension, hσ, dite_false]
      rw [hExt]
      by_cases hcut : σ ∈ actualInvariantExterior ξ e
      · rw [indicator_of_mem hcut, hInp, zero_div]
      · rw [indicator_of_notMem hcut]

private theorem third_finite_norm_le (μ : ℍ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hμ : ∀ σ : ℍ, ‖μ σ‖ ≤ M) (e : ℝ) (he : 0 < e) (z ξ : ℍ) :
    ‖-(1 / (Real.pi : ℂ)) * ∫ σ : ℍ, μ σ * cauchySquare σ (conj (z : ℂ)) *
      invariantFourSameHalfKernel e σ ξ ∂flatArea‖ ≤
        (M / Real.pi) / e ^ 2 * absoluteCrossPair z ξ := by
  let W : ℍ → ℝ := fun σ => ‖cauchySquare σ (conj (z : ℂ))‖ *
    ‖cauchySquare σ (conj (ξ : ℂ))‖
  have hW : Integrable W flatArea := third_cross_pair_integrable z ξ
  have hb (σ : ℍ) :
      ‖μ σ * cauchySquare σ (conj (z : ℂ)) * invariantFourSameHalfKernel e σ ξ‖ ≤
        (M / e ^ 2) * W σ := by
    have hc := invariantFourSameHalfKernel_cross_bound e he σ ξ
    rw [third_cross_norm] at hc
    rw [norm_mul, norm_mul]
    calc
      _ ≤ M * ‖cauchySquare σ (conj (z : ℂ))‖ *
          (‖cauchySquare σ (conj (ξ : ℂ))‖ / e ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hμ σ) (norm_nonneg _)) hc
          (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))
      _ = _ := by dsimp only [W]; ring
  rw [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  calc
    _ ≤ (1 / Real.pi) * ∫ σ : ℍ, (M / e ^ 2) * W σ ∂flatArea :=
      mul_le_mul_of_nonneg_left
        (norm_integral_le_of_norm_le (hW.const_mul (M / e ^ 2))
          (Eventually.of_forall hb)) (by positivity)
    _ = _ := by rw [integral_const_mul, absoluteCrossPair_literal]; dsimp only [W]; ring

private theorem third_finite_measurable (μ : ℍ → ℂ) (hμ : Measurable μ) (e : ℝ) :
    Measurable (fun v : ℍ × ℍ => -(1 / (Real.pi : ℂ)) *
      ∫ σ : ℍ, μ σ * cauchySquare σ (conj (v.1 : ℂ)) *
        invariantFourSameHalfKernel e σ v.2 ∂flatArea) := by
  have hc : Measurable (fun v : (ℍ × ℍ) × ℍ =>
      cauchySquare v.2 (conj (v.1.1 : ℂ))) := by
    unfold cauchySquare
    fun_prop
  have hs := invariantFourSameHalfKernel_comp_measurable
    (fun v : (ℍ × ℍ) × ℍ => v.2) (fun v : (ℍ × ℍ) × ℍ => v.1.2)
    measurable_snd (measurable_snd.comp measurable_fst) e
  have hm := ((hμ.comp measurable_snd).fun_mul hc).fun_mul hs
  exact measurable_const.fun_mul
    (hm.stronglyMeasurable.integral_prod_right' (ν := flatArea)).measurable

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) (p : ℍ → X)

/-- The actual zero-parameter Hilbert value, with anchor before evaluation point. -/
def canonicalMixedThirdHilbert
    (φ : HolomorphicQuadraticDifferential R.toRiemannAtlas) (z ξ : ℍ) : ℂ :=
  hilbertHSmooth (innerInput (NativeHarmonicBeltrami.coefficient R p φ) z) ξ

/-- Its finite invariant exclusion, with the same anchor and evaluation point. -/
def canonicalMixedThirdFiniteHilbert
    (φ : HolomorphicQuadraticDifferential R.toRiemannAtlas) (e : ℝ) (z ξ : ℍ) : ℂ :=
  -(1 / (Real.pi : ℂ)) * ∫ σ : ℍ,
    NativeHarmonicBeltrami.coefficient R p φ σ * cauchySquare σ (conj (z : ℂ)) *
      invariantFourSameHalfKernel e σ ξ ∂flatArea

/-- The actual third-term Hilbert value is jointly measurable. -/
theorem canonicalMixedThirdHilbert_measurable {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (φ : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    Measurable (fun v : ℍ × ℍ => canonicalMixedThirdHilbert R p φ v.1 v.2) := by
  simpa only [canonicalMixedThirdHilbert, canonicalPassiveWeightedKernelInput_zero] using
    canonicalPassiveWeightedKernelInput_zero_hilbert_jointly_measurable R p hp φ

/-- The two independently excluded third-term values are jointly measurable. -/
theorem canonicalMixedThirdFiniteHilbert_measurable {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (φ : HolomorphicQuadraticDifferential R.toRiemannAtlas) (e : ℝ) :
    Measurable (fun v : ℍ × ℍ => canonicalMixedThirdFiniteHilbert R p φ e v.1 v.2) :=
  third_finite_measurable (NativeHarmonicBeltrami.coefficient R p φ)
    (NativeHarmonicBeltrami.coefficient_continuous R p hp φ).measurable e

/-- The actual value, every positive exclusion, and the exclusion error
have one ordinary cross-pair bound. Both spatial orientations are retained. -/
theorem canonicalMixedThirdHilbert_cross_pair_control {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (φ : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ z ξ : ℍ, ‖canonicalMixedThirdHilbert R p φ z ξ‖ ≤ C * absoluteCrossPair z ξ) ∧
      (∀ e : ℝ, 0 < e → ∀ z ξ : ℍ,
        ‖canonicalMixedThirdFiniteHilbert R p φ e z ξ‖ ≤ C / e ^ 2 * absoluteCrossPair z ξ) ∧
      ∀ e : ℝ, 0 < e → e < 1 / 16 → ∀ z ξ : ℍ,
        ‖canonicalMixedThirdFiniteHilbert R p φ e z ξ -
          canonicalMixedThirdHilbert R p φ z ξ‖ ≤ C * e * absoluteCrossPair z ξ := by
  obtain ⟨M, hM, hb⟩ := QuadraticBergman.uniformizedQuadratic_weightedBound R p hp φ
  have hμ (σ : ℍ) : ‖NativeHarmonicBeltrami.coefficient R p φ σ‖ ≤ M := by
    rw [NativeHarmonicBeltrami.norm_coefficient]
    exact hb (σ : ℂ) σ.im_pos
  let a : ℝ := M / Real.pi
  let E : ℝ := 4096 * M / Real.pi
  let d : ℝ := 1 / 32
  let C : ℝ := a + E + a / d ^ 2 + E * d
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hd : 0 < d := by norm_num [d]
  have hd16 : d < 1 / 16 := by norm_num [d]
  have had : 0 ≤ a / d ^ 2 := div_nonneg ha (sq_nonneg d)
  have hEd : 0 ≤ E * d := mul_nonneg hE hd.le
  have hCa : a ≤ C := by dsimp only [C]; linarith
  have hCE : E ≤ C := by dsimp only [C]; linarith
  have hCd : a / d ^ 2 + E * d ≤ C := by dsimp only [C]; linarith
  have hC : 0 ≤ C := ha.trans hCa
  have hfinite (e : ℝ) (he : 0 < e) (z ξ : ℍ) :
      ‖canonicalMixedThirdFiniteHilbert R p φ e z ξ‖ ≤ a / e ^ 2 * absoluteCrossPair z ξ :=
    third_finite_norm_le _ hM hμ e he z ξ
  have herror (e : ℝ) (he : 0 < e) (he16 : e < 1 / 16) (z ξ : ℍ) :
      ‖canonicalMixedThirdFiniteHilbert R p φ e z ξ -
        canonicalMixedThirdHilbert R p φ z ξ‖ ≤ E * e * absoluteCrossPair z ξ := by
    have h := actual_invariant_error_bound R p hp φ M hM hb ξ z he he16
    rw [← third_finite_plane _ e he z ξ] at h
    apply h.trans
    have hk := third_cross_norm_le_pair ξ z
    rw [absoluteCrossPair_symm ξ z] at hk
    calc
      _ ≤ 4096 * M * e * (absoluteCrossPair z ξ / Real.pi) :=
        mul_le_mul_of_nonneg_left hk (by positivity)
      _ = _ := by dsimp only [E]; ring
  refine ⟨C, hC, ?_, ?_, ?_⟩
  · intro z ξ
    calc
      _ ≤ ‖canonicalMixedThirdFiniteHilbert R p φ d z ξ -
          canonicalMixedThirdHilbert R p φ z ξ‖ +
            ‖canonicalMixedThirdFiniteHilbert R p φ d z ξ‖ := by
        simpa only [norm_sub_rev] using
          norm_le_norm_sub_add (canonicalMixedThirdHilbert R p φ z ξ)
            (canonicalMixedThirdFiniteHilbert R p φ d z ξ)
      _ ≤ E * d * absoluteCrossPair z ξ + a / d ^ 2 * absoluteCrossPair z ξ :=
        add_le_add (herror d hd hd16 z ξ) (hfinite d hd z ξ)
      _ ≤ C * absoluteCrossPair z ξ := by
        nlinarith [absoluteCrossPair_nonneg z ξ]
  · intro e he z ξ
    exact (hfinite e he z ξ).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hCa (sq_nonneg e)) (absoluteCrossPair_nonneg z ξ))
  · intro e he he16 z ξ
    exact (herror e he he16 z ξ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCE he.le) (absoluteCrossPair_nonneg z ξ))

end LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation
