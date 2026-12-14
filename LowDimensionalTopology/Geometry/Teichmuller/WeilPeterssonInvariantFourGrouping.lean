module

public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonKernelSquareIntegrals
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonInvariantSameHalfCut
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonSameHalfSixKernels

/-!
# Absolute four-variable grouping at positive exclusions
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter Topology
open scoped UpperHalfPlane ComplexConjugate ENNReal Manifold ContDiff Pointwise

namespace LowDimensionalTopology.Geometry.Teichmuller.WeilPetersson.SourceKernel

open Surfaces LiZhongQC GammaMeasurableBeltrami

private theorem four_square_swap (a b : ℂ) : cauchySquare a b = cauchySquare b a := by
  unfold cauchySquare
  congr 1
  ring

private theorem four_square_conj (a b : ℂ) :
    conj (cauchySquare a b) = cauchySquare (conj a) (conj b) := by
  simp only [cauchySquare, map_div₀, map_one, map_pow, map_sub]

private theorem four_cross_norm (a b : ℍ) :
    ‖cauchySquare a (conj (b : ℂ))‖ = squareCrossNorm a b := by
  have hc : cauchySquare (conj (a : ℂ)) b = conj (cauchySquare a (conj (b : ℂ))) := by
    simp only [cauchySquare, map_div₀, map_one, map_pow, map_sub, Complex.conj_conj]
  exact ((congrArg norm hc).trans (Complex.norm_conj _)).symm
/-- The scalar finite three-kernel density at its two coefficient points. -/
def invariantFourTwoValue (μ ν : ℍ → ℂ) (e : ℝ) (ζ z η ρ : ℍ) : ℂ :=
  μ η * cauchySquare η (conj (ζ : ℂ)) *
    (ν ρ * cauchySquare ρ (conj (z : ℂ)) * invariantFourSameHalfKernel e ρ η)

/-- The two original coefficient points of one finite three-kernel A integral. -/
def invariantFourTwoIntegrand (μ ν : ℍ → ℂ) (e : ℝ) (ζ z : ℍ) (a : ℍ × ℍ) : ℂ :=
  invariantFourTwoValue μ ν e ζ z a.1 a.2

private theorem four_cauchySquare_comp_measurable {A : Type*} [MeasurableSpace A]
    (f g : A → ℂ) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a : A => cauchySquare (f a) (g a)) := by
  change Measurable (fun a : A => (1 : ℂ) / (f a - g a) ^ 2)
  exact measurable_const.div ((hf.sub hg).pow_const 2)

private theorem four_upper_coe_comp_measurable {A : Type*} [MeasurableSpace A]
    (f : A → ℍ) (hf : Measurable f) : Measurable (fun a : A => (f a : ℂ)) :=
  UpperHalfPlane.measurable_coe.comp hf

private theorem four_cut_comp_measurable {A : Type*} [MeasurableSpace A]
    (f g : A → ℍ) (hf : Measurable f) (hg : Measurable g) (e : ℝ) :
    Measurable (fun a : A => invariantFourSameHalfKernel e (f a) (g a)) := by
  have hfc := four_upper_coe_comp_measurable f hf
  have hgc := four_upper_coe_comp_measurable g hg
  have hsame : Measurable (fun a : A => cauchySquare (f a) (g a)) :=
    four_cauchySquare_comp_measurable (fun a : A => (f a : ℂ))
      (fun a : A => (g a : ℂ)) hfc hgc
  have hcross : Measurable (fun a : A => cauchySquare (f a) (conj (g a : ℂ))) :=
    four_cauchySquare_comp_measurable (fun a : A => (f a : ℂ))
      (fun a : A => conj (g a : ℂ)) hfc (Complex.continuous_conj.measurable.comp hgc)
  change Measurable (fun a : A =>
    if e ^ 2 * ‖cauchySquare (f a) (g a)‖ < ‖cauchySquare (f a) (conj (g a : ℂ))‖
    then cauchySquare (f a) (g a) else 0)
  exact Measurable.ite
    (measurableSet_lt (measurable_const.mul hsame.norm) hcross.norm) hsame measurable_const

private theorem four_five_product_measurable {A : Type*} [MeasurableSpace A]
    (f₁ f₂ f₃ f₄ f₅ : A → ℂ)
    (h₁ : Measurable f₁) (h₂ : Measurable f₂) (h₃ : Measurable f₃)
    (h₄ : Measurable f₄) (h₅ : Measurable f₅) :
    Measurable (fun a : A => f₁ a * f₂ a * (f₃ a * f₄ a * f₅ a)) :=
  (h₁.mul h₂).mul ((h₃.mul h₄).mul h₅)

private theorem four_twoValue_comp_measurable {A : Type*} [MeasurableSpace A]
    (μ ν : ℍ → ℂ) (hμm : Measurable μ) (hνm : Measurable ν)
    (η ρ : A → ℍ) (hη : Measurable η) (hρ : Measurable ρ) (e : ℝ) (ζ z : ℍ) :
    Measurable (fun a : A => invariantFourTwoValue μ ν e ζ z (η a) (ρ a)) := by
  have hk₁ : Measurable (fun a : A => cauchySquare (η a) (conj (ζ : ℂ))) :=
    four_cauchySquare_comp_measurable (fun a : A => (η a : ℂ))
      (fun _ => conj (ζ : ℂ)) (four_upper_coe_comp_measurable η hη) measurable_const
  have hk₂ : Measurable (fun a : A => cauchySquare (ρ a) (conj (z : ℂ))) :=
    four_cauchySquare_comp_measurable (fun a : A => (ρ a : ℂ))
      (fun _ => conj (z : ℂ)) (four_upper_coe_comp_measurable ρ hρ) measurable_const
  exact four_five_product_measurable
    (fun a : A => μ (η a))
    (fun a : A => cauchySquare (η a) (conj (ζ : ℂ)))
    (fun a : A => ν (ρ a))
    (fun a : A => cauchySquare (ρ a) (conj (z : ℂ)))
    (fun a : A => invariantFourSameHalfKernel e (ρ a) (η a))
    (hμm.comp hη) hk₁ (hνm.comp hρ) hk₂ (four_cut_comp_measurable ρ η hρ hη e)

private theorem four_twoIntegrand_measurable (μ ν : ℍ → ℂ)
    (hμm : Measurable μ) (hνm : Measurable ν) (e : ℝ) (ζ z : ℍ) :
    Measurable (invariantFourTwoIntegrand μ ν e ζ z) :=
  four_twoValue_comp_measurable μ ν hμm hνm Prod.fst Prod.snd
    measurable_fst measurable_snd e ζ z

private theorem four_threeCross_integrable (ζ z : ℍ) :
    Integrable (fun a : ℍ × ℍ =>
      squareCrossNorm ζ a.1 * (squareCrossNorm a.1 a.2 * squareCrossNorm a.2 z))
      (flatArea.prod flatArea) := by
  have hm : Measurable (fun a : ℍ × ℍ =>
      squareCrossNorm ζ a.1 * (squareCrossNorm a.1 a.2 * squareCrossNorm a.2 z)) := by
    unfold squareCrossNorm cauchySquare
    fun_prop
  have hpair (η : ℍ) : Integrable (fun ρ : ℍ =>
      squareCrossNorm η ρ * squareCrossNorm ρ z) flatArea := by
    have hi := (MeasureTheory.MemLp.norm (squareAnchor_memLp_two η)).integrable_mul
      (MeasureTheory.MemLp.norm (squareAnchor_memLp_two z))
    refine hi.congr (Eventually.of_forall fun ρ => ?_)
    change squareCrossNorm ρ η * squareCrossNorm ρ z =
      squareCrossNorm η ρ * squareCrossNorm ρ z
    rw [squareCrossNorm_symm ρ η]
  have hrow (η : ℍ) : Integrable (fun ρ : ℍ =>
      squareCrossNorm ζ η * (squareCrossNorm η ρ * squareCrossNorm ρ z)) flatArea :=
    (hpair η).const_mul _
  have hanchor : MemLp (fun η : ℍ => squareCrossNorm ζ η) 2 flatArea := by
    refine MeasureTheory.MemLp.ae_eq (Eventually.of_forall fun η => ?_)
      (MeasureTheory.MemLp.norm (squareAnchor_memLp_two ζ))
    change squareCrossNorm η ζ = squareCrossNorm ζ η
    exact squareCrossNorm_symm η ζ
  have hmass : Integrable (fun η : ℍ => squareCrossNorm ζ η * absoluteCrossPair z η) flatArea :=
    hanchor.integrable_mul (absoluteCrossPair_row_memLp_two z).1
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  refine ⟨Eventually.of_forall hrow, ?_⟩
  have hnorm (η ρ : ℍ) :
      ‖squareCrossNorm ζ η * (squareCrossNorm η ρ * squareCrossNorm ρ z)‖ =
        squareCrossNorm ζ η * (squareCrossNorm η ρ * squareCrossNorm ρ z) := by
    apply Real.norm_of_nonneg
    unfold squareCrossNorm
    positivity
  simpa only [hnorm, integral_const_mul, absoluteCrossPair] using hmass

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} (p : ℍ → X)
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)

include hp in
/-- Each positive-cut original two-variable integral is genuinely absolute,
using the three-cross majorant before any integration is rearranged. -/
theorem invariantFourTwoIntegrand_ofQuadratic_integrable
    (u q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (e : ℝ) (he : 0 < e) (ζ z : ℍ) :
    Integrable (invariantFourTwoIntegrand (NativeHarmonicBeltrami.coefficient R p u)
      (NativeHarmonicBeltrami.coefficient R p q) e ζ z) (flatArea.prod flatArea) := by
  obtain ⟨Mu, hMu, hbu⟩ := QuadraticBergman.uniformizedQuadratic_weightedBound R p hp u
  obtain ⟨Mq, hMq, hbq⟩ := QuadraticBergman.uniformizedQuadratic_weightedBound R p hp q
  have hμ (η : ℍ) : ‖NativeHarmonicBeltrami.coefficient R p u η‖ ≤ Mu := by
    rw [NativeHarmonicBeltrami.norm_coefficient]
    exact hbu (η : ℂ) η.im_pos
  have hν (ρ : ℍ) : ‖NativeHarmonicBeltrami.coefficient R p q ρ‖ ≤ Mq := by
    rw [NativeHarmonicBeltrami.norm_coefficient]
    exact hbq (ρ : ℂ) ρ.im_pos
  have hm : Measurable (invariantFourTwoIntegrand (NativeHarmonicBeltrami.coefficient R p u)
      (NativeHarmonicBeltrami.coefficient R p q) e ζ z) := by
    have hμm := (NativeHarmonicBeltrami.coefficient_continuous R p hp u).measurable
    have hνm := (NativeHarmonicBeltrami.coefficient_continuous R p hp q).measurable
    exact four_twoIntegrand_measurable _ _ hμm hνm e ζ z
  apply ((four_threeCross_integrable ζ z).const_mul (Mu * Mq / e ^ 2)).mono'
    hm.aestronglyMeasurable
  exact Eventually.of_forall fun a => by
    simp only [invariantFourTwoIntegrand, invariantFourTwoValue, norm_mul, four_cross_norm]
    calc
      _ ≤ (Mu * squareCrossNorm a.1 ζ) *
          (Mq * squareCrossNorm a.2 z * (squareCrossNorm a.2 a.1 / e ^ 2)) := by
        have hc₁ : 0 ≤ squareCrossNorm a.1 ζ := norm_nonneg _
        have hc₂ : 0 ≤ squareCrossNorm a.2 z := norm_nonneg _
        have hleft := mul_le_mul_of_nonneg_right (hμ a.1) hc₁
        have hk : ‖invariantFourSameHalfKernel e a.2 a.1‖ ≤
            squareCrossNorm a.2 a.1 / e ^ 2 :=
          invariantFourSameHalfKernel_cross_bound e he a.2 a.1
        have hright := mul_le_mul (mul_le_mul_of_nonneg_right (hν a.2) hc₂) hk
          (norm_nonneg _) (mul_nonneg hMq hc₂)
        exact mul_le_mul hleft hright
          (mul_nonneg (mul_nonneg (norm_nonneg _) hc₂) (norm_nonneg _))
          (mul_nonneg hMu hc₁)
      _ = _ := by
        rw [squareCrossNorm_symm a.1 ζ, squareCrossNorm_symm a.2 a.1]
        ring

theorem four_inner_original_integral (ν : ℍ → ℂ) (e : ℝ) (he : 0 < e) (z η : ℍ) :
    (∫ ρ : ℂ in {ρ : ℂ | e * ‖ρ - conj (η : ℂ)‖ < ‖ρ - (η : ℂ)‖},
      innerInput ν z ρ / (ρ - η) ^ 2) =
    ∫ ρ : ℍ, ν ρ * cauchySquare ρ (conj (z : ℂ)) *
      invariantFourSameHalfKernel e ρ η ∂flatArea := by
  let S : Set ℂ := {ρ : ℂ | e * ‖ρ - conj (η : ℂ)‖ < ‖ρ - (η : ℂ)‖}
  let G : ℂ → ℂ := S.indicator (fun ρ => innerInput ν z ρ / (ρ - η) ^ 2)
  have hS : MeasurableSet S := measurableSet_lt (by fun_prop) (by fun_prop)
  have hzero : upperHalf.indicator G = G := by
    funext ρ
    by_cases hρ : ρ ∈ upperHalf
    · exact indicator_of_mem hρ G
    · rw [indicator_of_notMem hρ]
      by_cases hSρ : ρ ∈ S
      · simp only [G, indicator_of_mem hSρ, innerInput, upperExtension,
          dite_eq_right (show ¬0 < ρ.im from hρ), zero_div]
      · simp only [G, indicator_of_notMem hSρ]
  calc
    _ = ∫ ρ : ℂ, G ρ := (integral_indicator hS).symm
    _ = ∫ ρ : ℂ in upperHalf, G ρ := by rw [← integral_indicator isOpen_upperHalf.measurableSet, hzero]
    _ = ∫ ρ : ℍ, G ρ ∂flatArea := by
      rw [← map_flat_coe]
      exact UpperHalfPlane.measurableEmbedding_coe.integral_map (μ := flatArea) G
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun ρ => by
        change G (ρ : ℂ) = ν ρ * cauchySquare ρ (conj (z : ℂ)) *
          invariantFourSameHalfKernel e ρ η
        rw [invariantFourSameHalfKernel_original_exclusion e he]
        by_cases hρ : e * ‖(ρ : ℂ) - conj (η : ℂ)‖ < ‖(ρ : ℂ) - η‖
        · have hSρ : (ρ : ℂ) ∈ S := hρ
          change S.indicator (fun ρ : ℂ => innerInput ν z ρ / (ρ - η) ^ 2) (ρ : ℂ) = _
          rw [indicator_of_mem hSρ, ite_eq_left hρ]
          simp only [innerInput, upperExtension,
            dite_eq_left (show 0 < (ρ : ℂ).im from ρ.im_pos)]
          unfold cauchySquare
          ring
        · have hSρ : (ρ : ℂ) ∉ S := hρ
          change S.indicator (fun ρ : ℂ => innerInput ν z ρ / (ρ - η) ^ 2) (ρ : ℂ) = _
          rw [indicator_of_notMem hSρ, ite_eq_right hρ, mul_zero]

include hp in
/-- The ordinary two-variable integral equals the same invariant-cut A
pairing, with both original Hilbert normalizations accounted for. -/
theorem invariantFourTwoIntegrand_ofQuadratic_integral
    (u q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (e : ℝ) (he : 0 < e) (ζ z : ℍ) :
    (∫ a : ℍ × ℍ, invariantFourTwoIntegrand (NativeHarmonicBeltrami.coefficient R p u)
      (NativeHarmonicBeltrami.coefficient R p q) e ζ z a ∂(flatArea.prod flatArea)) =
      invariantBilinear (NativeHarmonicBeltrami.coefficient R p u)
        (NativeHarmonicBeltrami.coefficient R p q) e ζ z := by
  let μ := NativeHarmonicBeltrami.coefficient R p u
  let ν := NativeHarmonicBeltrami.coefficient R p q
  have hi := invariantFourTwoIntegrand_ofQuadratic_integrable R p hp u q e he ζ z
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [integral_prod _ hi]
  unfold invariantBilinear
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun η => by
    change (∫ ρ : ℍ, invariantFourTwoIntegrand μ ν e ζ z (η, ρ) ∂flatArea) =
      -(Real.pi : ℂ) * (μ η * cauchySquare η (conj (ζ : ℂ)) *
        (-(1 / (Real.pi : ℂ)) * ∫ ρ : ℂ in
          {ρ : ℂ | e * ‖ρ - conj (η : ℂ)‖ < ‖ρ - (η : ℂ)‖},
            innerInput ν z ρ / (ρ - η) ^ 2))
    rw [four_inner_original_integral ν e he z η]
    calc
      (∫ ρ : ℍ, invariantFourTwoIntegrand μ ν e ζ z (η, ρ) ∂flatArea) =
          (μ η * cauchySquare η (conj (ζ : ℂ))) *
            ∫ ρ : ℍ, ν ρ * cauchySquare ρ (conj (z : ℂ)) *
              invariantFourSameHalfKernel e ρ η ∂flatArea := by
        rw [← integral_const_mul]
        rfl
      _ = _ := by field_simp [hπ]

/-- The literal finite C2 or C3 density, in the original coordinate order
((eta,xi),(rho,sigma)). Only C3 reverses the lower A's two fixed points. -/
def invariantSameHalfFourDensity (reverse : Bool) (μ ν χ ψ : ℍ → ℂ)
    (e t : ℝ) (ζ z : ℍ) (a : (ℍ × ℍ) × (ℍ × ℍ)) : ℂ :=
  (if reverse then
    invariantFourSameHalfKernel e a.2.1 a.1.1 * cauchySquare (conj (z : ℂ)) a.2.1 *
      cauchySquare z (conj (a.1.2 : ℂ)) * cauchySquare ζ (conj (a.2.2 : ℂ)) *
      cauchySquare (conj (ζ : ℂ)) a.1.1 * conj (invariantFourSameHalfKernel t a.2.2 a.1.2)
   else
    invariantFourSameHalfKernel e a.2.1 a.1.1 * cauchySquare z (conj (a.2.2 : ℂ)) *
      cauchySquare (conj (z : ℂ)) a.2.1 * conj (invariantFourSameHalfKernel t a.2.2 a.1.2) *
      cauchySquare (conj (ζ : ℂ)) a.1.1 * cauchySquare ζ (conj (a.1.2 : ℂ))) *
    μ a.1.1 * conj (ν a.1.2) * χ a.2.1 * conj (ψ a.2.2)

/-- These are the two original six-factor kernels with precisely the two
positive exclusions, including their diagonal zero values. -/
theorem invariantSameHalfFourDensity_original_exclusions
    (reverse : Bool) (μ ν χ ψ : ℍ → ℂ) (e t : ℝ) (he : 0 < e) (ht : 0 < t)
    (ζ z : ℍ) (a : (ℍ × ℍ) × (ℍ × ℍ)) :
    invariantSameHalfFourDensity reverse μ ν χ ψ e t ζ z a =
      if (e * ‖(a.2.1 : ℂ) - conj (a.1.1 : ℂ)‖ < ‖(a.2.1 : ℂ) - a.1.1‖) ∧
          (t * ‖(a.2.2 : ℂ) - conj (a.1.2 : ℂ)‖ < ‖(a.2.2 : ℂ) - a.1.2‖) then
        (if reverse then sameHalfSixThird ζ z a.1.1 a.1.2 a.2.1 a.2.2
         else sameHalfSixSecond ζ z a.1.1 a.1.2 a.2.1 a.2.2) *
          μ a.1.1 * conj (ν a.1.2) * χ a.2.1 * conj (ψ a.2.2)
      else 0 := by
  unfold invariantSameHalfFourDensity
  rw [invariantFourSameHalfKernel_original_exclusion e he, invariantFourSameHalfKernel_original_exclusion t ht]
  cases reverse <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;>
    simp_all [sameHalfSixSecond, sameHalfSixThird, four_square_conj]

private abbrev InvariantFour := (ℍ × ℍ) × (ℍ × ℍ)
private def invariantFourArea : Measure InvariantFour :=
  (flatArea.prod flatArea).prod (flatArea.prod flatArea)

private def fourPairShuffle : InvariantFour ≃ᵐ InvariantFour :=
  MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl ℍ).prodCongr MeasurableEquiv.prodAssoc.symm).trans
      (((MeasurableEquiv.refl ℍ).prodCongr
        (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl ℍ))).trans
        (((MeasurableEquiv.refl ℍ).prodCongr MeasurableEquiv.prodAssoc).trans
          MeasurableEquiv.prodAssoc.symm)))

private theorem fourPairShuffle_apply (a : InvariantFour) :
    fourPairShuffle a = ((a.1.1, a.2.1), (a.1.2, a.2.2)) := rfl

private theorem fourPairShuffle_measurePreserving :
    MeasurePreserving fourPairShuffle invariantFourArea invariantFourArea := by
  have h₁ := measurePreserving_prodAssoc flatArea flatArea (flatArea.prod flatArea)
  have h₂ := (MeasurePreserving.id flatArea).prod
    (measurePreserving_prodAssoc flatArea flatArea flatArea).symm
  have h₃ := (MeasurePreserving.id flatArea).prod
    ((Measure.measurePreserving_swap (μ := flatArea) (ν := flatArea)).prod
      (MeasurePreserving.id flatArea))
  have h₄ := (MeasurePreserving.id flatArea).prod
    (measurePreserving_prodAssoc flatArea flatArea flatArea)
  have h₅ := (measurePreserving_prodAssoc flatArea flatArea (flatArea.prod flatArea)).symm
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

private theorem four_density_factor
    (reverse : Bool) (μ ν χ ψ : ℍ → ℂ) (e t : ℝ) (ζ z : ℍ) (a : InvariantFour) :
    invariantSameHalfFourDensity reverse μ ν χ ψ e t ζ z a =
      invariantFourTwoIntegrand μ χ e ζ z (fourPairShuffle a).1 *
        conj (invariantFourTwoIntegrand ν ψ t
          (if reverse then z else ζ) (if reverse then ζ else z) (fourPairShuffle a).2) := by
  cases reverse with
  | false =>
      simp only [invariantSameHalfFourDensity, invariantFourTwoIntegrand, invariantFourTwoValue,
        fourPairShuffle_apply, Bool.false_eq_true, ↓reduceIte, map_mul,
        four_square_conj, Complex.conj_conj]
      rw [four_square_swap (a.1.1 : ℂ) (conj (ζ : ℂ)),
        four_square_swap (a.2.1 : ℂ) (conj (z : ℂ)),
        four_square_swap (conj (a.1.2 : ℂ)) (ζ : ℂ),
        four_square_swap (conj (a.2.2 : ℂ)) (z : ℂ)]
      ring
  | true =>
      simp only [invariantSameHalfFourDensity, invariantFourTwoIntegrand, invariantFourTwoValue,
        fourPairShuffle_apply, ↓reduceIte, map_mul, four_square_conj, Complex.conj_conj]
      rw [four_square_swap (a.1.1 : ℂ) (conj (ζ : ℂ)),
        four_square_swap (a.2.1 : ℂ) (conj (z : ℂ)),
        four_square_swap (conj (a.1.2 : ℂ)) (z : ℂ),
        four_square_swap (conj (a.2.2 : ℂ)) (ζ : ℂ)]
      ring

include hp in
/-- The original four coefficient variables are absolutely integrable for
positive cuts and group into the two actual cut A pairings. C3 retains the
reversed lower points; no finite-cut transposition is asserted. -/
theorem invariantSameHalfFour_ofQuadratic_grouped
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (e t : ℝ) (he : 0 < e) (ht : 0 < t) (ζ z : ℍ) (reverse : Bool) :
    let μ := NativeHarmonicBeltrami.coefficient R p u
    let ν := NativeHarmonicBeltrami.coefficient R p v
    let χ := NativeHarmonicBeltrami.coefficient R p w
    let ψ := NativeHarmonicBeltrami.coefficient R p s
    Integrable (invariantSameHalfFourDensity reverse μ ν χ ψ e t ζ z)
      ((flatArea.prod flatArea).prod (flatArea.prod flatArea)) ∧
      (∫ a : (ℍ × ℍ) × (ℍ × ℍ), invariantSameHalfFourDensity reverse μ ν χ ψ e t ζ z a
        ∂((flatArea.prod flatArea).prod (flatArea.prod flatArea))) =
        invariantBilinear μ χ e ζ z *
          conj (invariantBilinear ν ψ t (if reverse then z else ζ) (if reverse then ζ else z)) := by
  let μ := NativeHarmonicBeltrami.coefficient R p u
  let ν := NativeHarmonicBeltrami.coefficient R p v
  let χ := NativeHarmonicBeltrami.coefficient R p w
  let ψ := NativeHarmonicBeltrami.coefficient R p s
  let f := invariantFourTwoIntegrand μ χ e ζ z
  let g := invariantFourTwoIntegrand ν ψ t (if reverse then z else ζ) (if reverse then ζ else z)
  let H : InvariantFour → ℂ := fun a => f a.1 * conj (g a.2)
  have hf := invariantFourTwoIntegrand_ofQuadratic_integrable R p hp u w e he ζ z
  have hg := invariantFourTwoIntegrand_ofQuadratic_integrable R p hp v s t ht
    (if reverse then z else ζ) (if reverse then ζ else z)
  have hH : Integrable H invariantFourArea :=
    hf.mul_prod (Complex.conjCLE.toContinuousLinearMap.integrable_comp hg)
  have heq (a : InvariantFour) :
      invariantSameHalfFourDensity reverse μ ν χ ψ e t ζ z a = H (fourPairShuffle a) :=
    four_density_factor reverse μ ν χ ψ e t ζ z a
  have hraw : Integrable (invariantSameHalfFourDensity reverse μ ν χ ψ e t ζ z)
      invariantFourArea :=
    (fourPairShuffle_measurePreserving.integrable_comp_of_integrable hH).congr
      (Eventually.of_forall fun a => (heq a).symm)
  refine ⟨hraw, ?_⟩
  calc
    _ = ∫ a : InvariantFour, H (fourPairShuffle a) ∂invariantFourArea :=
      integral_congr_ae (Eventually.of_forall heq)
    _ = ∫ a : InvariantFour, H a ∂invariantFourArea :=
      fourPairShuffle_measurePreserving.integral_comp fourPairShuffle.measurableEmbedding H
    _ = (∫ a : ℍ × ℍ, f a ∂(flatArea.prod flatArea)) *
        conj (∫ a : ℍ × ℍ, g a ∂(flatArea.prod flatArea)) := by
      change (∫ a : (ℍ × ℍ) × (ℍ × ℍ), f a.1 * conj (g a.2)
        ∂((flatArea.prod flatArea).prod (flatArea.prod flatArea))) = _
      rw [integral_prod_mul f (fun a : ℍ × ℍ => conj (g a)), integral_conj]
    _ = _ := by
      rw [invariantFourTwoIntegrand_ofQuadratic_integral R p hp u w e he ζ z,
        invariantFourTwoIntegrand_ofQuadratic_integral R p hp v s t ht]

end LowDimensionalTopology.Geometry.Teichmuller.WeilPetersson.SourceKernel
