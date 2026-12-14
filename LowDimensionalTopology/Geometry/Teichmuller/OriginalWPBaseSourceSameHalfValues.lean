module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPBaseSourceOrderedProducts
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicMixedSecondOrderedPairing
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicMixedThirdOrderedPairing

/-!
# The completed original base second and third pairings
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter Topology
open scoped UpperHalfPlane ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport WeilPetersson
open HarmonicFirstVariation

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})

local notation "I" => Fin (3 * g - 3)
local notation "E" => I → ℂ
local notation "q" => nativeWeilPeterssonHarmonicFrame R hp hg hgenus hΓ

variable (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    (P₀ : Fuchsian.HalfPlaneFuchsianGroup
      ((deformedGroup hΓ (zeroCoefficient Γ)).map Hyperbolic.realSLMobius))
    (hF₀ : Fuchsian.IsHalfPlaneFundamentalRegion P₀ F)

include hfree hsmooth P hF P₀ hF₀

private theorem base_sameHalf_grouped_integrable (j k : I) (w : E) (third : Bool) :
    let Q := ∑ i : I, conj (w i) • q i
    let cj := NativeHarmonicBeltrami.coefficient R p (q j)
    let ck := NativeHarmonicBeltrami.coefficient R p (q k)
    let cQ := NativeHarmonicBeltrami.coefficient R p Q
    Integrable (fun a : ℍ × ℍ => SourceKernel.bilinear cj cQ a.1 a.2 *
      conj (if third then SourceKernel.bilinear cQ ck a.1 a.2 else SourceKernel.bilinear ck cQ a.1 a.2))
      ((flatArea.restrict F).prod flatArea) := by
  classical
  have hj := nativeWeilPeterssonSourceDirection_zeroCoefficient_frame_ae
    R hp hg hgenus hΓ hfree hsmooth P F hF P₀ hF₀ j
  have hk := nativeWeilPeterssonSourceDirection_zeroCoefficient_frame_ae
    R hp hg hgenus hΓ hfree hsmooth P F hF P₀ hF₀ k
  have hw := nativeWeilPeterssonSourceDirection_zeroCoefficient_line_ae
    R hp hg hgenus hΓ hfree hsmooth P F hF P₀ hF₀ w
  simp only [harmonicPlane_eq_coefficient] at hj hk hw
  have ha := nativeWeilPetersson_bilinear_region_memLp_two
    R hp hg hgenus hΓ hfree hsmooth (zeroCoefficient Γ) P₀ F hF₀ (Pi.single j 1) w
  have hA := SourceKernel.bilinear_eq_of_aeEq hj hw
  cases third with
  | false =>
      have hb := nativeWeilPetersson_bilinear_region_memLp_two
        R hp hg hgenus hΓ hfree hsmooth (zeroCoefficient Γ) P₀ F hF₀ (Pi.single k 1) w
      have hB := SourceKernel.bilinear_eq_of_aeEq hk hw
      refine (ha.integrable_mul hb.star).congr (Eventually.of_forall fun a => ?_)
      simp only [Pi.mul_apply, Pi.star_apply, hA, hB, starRingEnd_apply,
        Bool.false_eq_true, ↓reduceIte]
  | true =>
      have hb := nativeWeilPetersson_bilinear_region_memLp_two
        R hp hg hgenus hΓ hfree hsmooth (zeroCoefficient Γ) P₀ F hF₀ w (Pi.single k 1)
      have hB := SourceKernel.bilinear_eq_of_aeEq hw hk
      refine (ha.integrable_mul hb.star).congr (Eventually.of_forall fun a => ?_)
      simp only [Pi.mul_apply, Pi.star_apply, hA, hB, starRingEnd_apply, ↓reduceIte]

/-- The completed original second pairing has its individual L1 integral
and equals the literal second grouped product with its full insertion
normalization, in the original inner-before-outer order. -/
theorem nativeWeilPeterssonBaseFrame_second_pairing_integral
    (hcomm : LowDimensionalTopology.Unproved.Quasiconformal.ConformalCauchyCommutatorDifferentiation)
    (j k : I) (w : E) :
    let Q := ∑ i : I, conj (w i) • q i
    let paired := canonicalMixedSecondCompletedPairingDensity R p Q (q j) (q k)
    let grouped : ℍ × ℍ → ℂ := fun a =>
      SourceKernel.bilinear (NativeHarmonicBeltrami.coefficient R p (q j))
        (NativeHarmonicBeltrami.coefficient R p Q) a.1 a.2 *
      conj (SourceKernel.bilinear (NativeHarmonicBeltrami.coefficient R p (q k))
        (NativeHarmonicBeltrami.coefficient R p Q) a.1 a.2)
    Integrable paired ((flatArea.restrict F).prod flatArea) ∧
      Integrable grouped ((flatArea.restrict F).prod flatArea) ∧
      (∫ ξ in F, ∫ η : ℍ, paired (ξ, η) ∂flatArea ∂flatArea) =
        ((Real.pi : ℂ) ^ 2)⁻¹ * ∫ ζ in F, ∫ z : ℍ, grouped (ζ, z) ∂flatArea ∂flatArea := by
  classical
  let Q := ∑ i : I, conj (w i) • q i
  let paired := canonicalMixedSecondCompletedPairingDensity R p Q (q j) (q k)
  let grouped : ℍ × ℍ → ℂ := fun a =>
    SourceKernel.bilinear (NativeHarmonicBeltrami.coefficient R p (q j))
      (NativeHarmonicBeltrami.coefficient R p Q) a.1 a.2 *
    conj (SourceKernel.bilinear (NativeHarmonicBeltrami.coefficient R p (q k))
      (NativeHarmonicBeltrami.coefficient R p Q) a.1 a.2)
  let raw : ℝ → ℝ → ℂ := fun e t =>
    ∫ a : (ℍ × ℍ) × (ℍ × ℍ) in {a | a.1.2 ∈ F},
      SourceKernel.harmonicInvariantRawBFour R p t e (q j) (q k) Q Q false a
        ∂((flatArea.prod flatArea).prod (flatArea.prod flatArea))
  let outer : ℝ → ℂ := fun e => ∫ ξ in F, ∫ η : ℍ,
    canonicalMixedSecondInvariantPairingDensity R p Q (q j) (q k) e (ξ, η) ∂flatArea ∂flatArea
  have hs := canonicalMixedSecondInput_original_conjugate_pairing_ordered_integral
    R p hp hcomm Q (q j) (q k) P F hF
  have heq : (fun e : ℝ => Filter.limUnder (𝓝[>] (0 : ℝ)) fun t : ℝ => raw e t)
      =ᶠ[𝓝[>] (0 : ℝ)] outer := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16)] with e he
    exact (hs.2.1 e he.1 he.2).2.limUnder_eq
  have hsource : Tendsto (fun e : ℝ => Filter.limUnder (𝓝[>] (0 : ℝ)) fun t : ℝ => raw e t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ ξ in F, ∫ η : ℍ, paired (ξ, η) ∂flatArea ∂flatArea)) :=
    hs.2.2.congr' heq.symm
  have ht := nativeWeilPeterssonBaseFrame_raw_sameHalf_ordered_integral
    R hp hg hgenus hΓ hfree hsmooth P F hF P₀ hF₀ j k w false
  have hv : (∫ ξ in F, ∫ η : ℍ, paired (ξ, η) ∂flatArea ∂flatArea) =
      ((Real.pi : ℂ) ^ 2)⁻¹ * ∫ a : ℍ × ℍ, grouped a ∂((flatArea.restrict F).prod flatArea) := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using tendsto_nhds_unique hsource ht.1
  have hi : Integrable grouped ((flatArea.restrict F).prod flatArea) := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using
      base_sameHalf_grouped_integrable R hp hg hgenus hΓ hfree hsmooth P F hF P₀ hF₀ j k w false
  refine ⟨hs.1, hi, ?_⟩
  exact hv.trans (congrArg (fun z : ℂ => ((Real.pi : ℂ) ^ 2)⁻¹ * z) (integral_prod grouped hi))

/-- The completed original independent-Hilbert third pairing has its own
L1 integral and equals the third grouped product with lower roles Q,k.
Both limits retain their original order and the same region. -/
theorem nativeWeilPeterssonBaseFrame_third_pairing_integral (j k : I) (w : E) :
    let Q := ∑ i : I, conj (w i) • q i
    let paired := canonicalMixedThirdCompletedPairingDensity R p Q (q j) (q k)
    let grouped : ℍ × ℍ → ℂ := fun a =>
      SourceKernel.bilinear (NativeHarmonicBeltrami.coefficient R p (q j))
        (NativeHarmonicBeltrami.coefficient R p Q) a.1 a.2 *
      conj (SourceKernel.bilinear (NativeHarmonicBeltrami.coefficient R p Q)
        (NativeHarmonicBeltrami.coefficient R p (q k)) a.1 a.2)
    Integrable paired ((flatArea.restrict F).prod flatArea) ∧
      Integrable grouped ((flatArea.restrict F).prod flatArea) ∧
      (∫ ξ in F, ∫ η : ℍ, paired (ξ, η) ∂flatArea ∂flatArea) =
        ((Real.pi : ℂ) ^ 2)⁻¹ * ∫ ζ in F, ∫ z : ℍ, grouped (ζ, z) ∂flatArea ∂flatArea := by
  classical
  let Q := ∑ i : I, conj (w i) • q i
  let paired := canonicalMixedThirdCompletedPairingDensity R p Q (q j) (q k)
  let grouped : ℍ × ℍ → ℂ := fun a =>
    SourceKernel.bilinear (NativeHarmonicBeltrami.coefficient R p (q j))
      (NativeHarmonicBeltrami.coefficient R p Q) a.1 a.2 *
    conj (SourceKernel.bilinear (NativeHarmonicBeltrami.coefficient R p Q)
      (NativeHarmonicBeltrami.coefficient R p (q k)) a.1 a.2)
  let raw : ℝ → ℝ → ℂ := fun e t =>
    ∫ a : (ℍ × ℍ) × (ℍ × ℍ) in {a | a.1.2 ∈ F},
      SourceKernel.harmonicInvariantRawBFour R p t e (q j) (q k) Q Q true a
        ∂((flatArea.prod flatArea).prod (flatArea.prod flatArea))
  let outer : ℝ → ℂ := fun e => ∫ ξ in F, ∫ η : ℍ,
    canonicalMixedThirdOuterPairingDensity R p Q (q j) (q k) e (ξ, η) ∂flatArea ∂flatArea
  have hs := canonicalMixedThird_original_conjugate_pairing_ordered_integral
    R p hp Q (q j) (q k) P F hF
  have heq : (fun e : ℝ => Filter.limUnder (𝓝[>] (0 : ℝ)) fun t : ℝ => raw e t)
      =ᶠ[𝓝[>] (0 : ℝ)] outer := by
    filter_upwards [self_mem_nhdsWithin] with e he
    exact (hs.2.1 e he).2.limUnder_eq
  have hsource : Tendsto (fun e : ℝ => Filter.limUnder (𝓝[>] (0 : ℝ)) fun t : ℝ => raw e t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ ξ in F, ∫ η : ℍ, paired (ξ, η) ∂flatArea ∂flatArea)) :=
    hs.2.2.congr' heq.symm
  have ht := nativeWeilPeterssonBaseFrame_raw_sameHalf_ordered_integral
    R hp hg hgenus hΓ hfree hsmooth P F hF P₀ hF₀ j k w true
  have hv : (∫ ξ in F, ∫ η : ℍ, paired (ξ, η) ∂flatArea ∂flatArea) =
      ((Real.pi : ℂ) ^ 2)⁻¹ * ∫ a : ℍ × ℍ, grouped a ∂((flatArea.restrict F).prod flatArea) := by
    simpa only [↓reduceIte] using tendsto_nhds_unique hsource ht.1
  have hi : Integrable grouped ((flatArea.restrict F).prod flatArea) := by
    simpa only [↓reduceIte] using
      base_sameHalf_grouped_integrable R hp hg hgenus hΓ hfree hsmooth P F hF P₀ hF₀ j k w true
  refine ⟨hs.1, hi, ?_⟩
  exact hv.trans (congrArg (fun z : ℂ => ((Real.pi : ℂ) ^ 2)⁻¹ * z) (integral_prod grouped hi))

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
