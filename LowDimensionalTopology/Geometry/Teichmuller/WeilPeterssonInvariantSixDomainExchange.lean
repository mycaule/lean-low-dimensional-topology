module

public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonCrossCycleAbsolute
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonInvariantSameHalfCut
public import LowDimensionalTopology.Geometry.Teichmuller.SourceFundamentalIntegrability
public import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# Finite invariant C2 and C3 domain exchanges
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter
open scoped UpperHalfPlane ComplexConjugate Pointwise ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller.WeilPetersson.SourceKernel

open GammaMeasurableBeltrami LiZhongQC QuadraticBergman

/-- The literal second six-kernel value at its two invariant cuts. -/
def invariantSecondSix (e t : ℝ) (ζ z η ξ ρ σ : ℍ) : ℂ :=
  invariantFourSameHalfKernel e ρ η * cauchySquare z (conj (σ : ℂ)) * cauchySquare (conj (z : ℂ)) ρ *
    conj (invariantFourSameHalfKernel t σ ξ) * cauchySquare (conj (ζ : ℂ)) η *
      cauchySquare ζ (conj (ξ : ℂ))

/-- The literal third six-kernel value at its two invariant cuts. -/
def invariantThirdSix (e t : ℝ) (ζ z η ξ ρ σ : ℍ) : ℂ :=
  invariantFourSameHalfKernel e ρ η * cauchySquare (conj (z : ℂ)) ρ * cauchySquare z (conj (ξ : ℂ)) *
    cauchySquare ζ (conj (σ : ℂ)) * cauchySquare (conj (ζ : ℂ)) η *
      conj (invariantFourSameHalfKernel t σ ξ)

private theorem invariant_cauchySquare_comp_measurable {A : Type*} [MeasurableSpace A]
    (f g : A → ℂ) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a : A => cauchySquare (f a) (g a)) := by
  change Measurable (fun a : A => (1 : ℂ) / (f a - g a) ^ 2)
  exact measurable_const.div ((hf.sub hg).pow_const 2)

private theorem invariant_upper_coe_comp_measurable {A : Type*} [MeasurableSpace A]
    (f : A → ℍ) (hf : Measurable f) : Measurable (fun a : A => (f a : ℂ)) :=
  UpperHalfPlane.measurable_coe.comp hf

private theorem invariant_conj_comp_measurable {A : Type*} [MeasurableSpace A]
    (f : A → ℂ) (hf : Measurable f) : Measurable (fun a : A => conj (f a)) :=
  Complex.continuous_conj.measurable.comp hf

/-- The invariant cut kernel composed with two measurable upper-half-plane maps. -/
theorem invariantFourSameHalfKernel_comp_measurable {A : Type*} [MeasurableSpace A]
    (f g : A → ℍ) (hf : Measurable f) (hg : Measurable g) (e : ℝ) :
    Measurable (fun a : A => invariantFourSameHalfKernel e (f a) (g a)) := by
  have hfc := invariant_upper_coe_comp_measurable f hf
  have hgc := invariant_upper_coe_comp_measurable g hg
  have hsame : Measurable (fun a : A => cauchySquare (f a) (g a)) :=
    invariant_cauchySquare_comp_measurable (fun a : A => (f a : ℂ))
      (fun a : A => (g a : ℂ)) hfc hgc
  have hcross : Measurable (fun a : A => cauchySquare (f a) (conj (g a : ℂ))) :=
    invariant_cauchySquare_comp_measurable (fun a : A => (f a : ℂ))
      (fun a : A => conj (g a : ℂ)) hfc
      (invariant_conj_comp_measurable (fun a : A => (g a : ℂ)) hgc)
  change Measurable (fun a : A =>
    if e ^ 2 * ‖cauchySquare (f a) (g a)‖ < ‖cauchySquare (f a) (conj (g a : ℂ))‖
    then cauchySquare (f a) (g a) else 0)
  exact Measurable.ite
    (measurableSet_lt (measurable_const.mul hsame.norm) hcross.norm) hsame measurable_const

private theorem invariant_six_product_measurable {A : Type*} [MeasurableSpace A]
    (f₁ f₂ f₃ f₄ f₅ f₆ : A → ℂ)
    (h₁ : Measurable f₁) (h₂ : Measurable f₂) (h₃ : Measurable f₃)
    (h₄ : Measurable f₄) (h₅ : Measurable f₅) (h₆ : Measurable f₆) :
    Measurable (fun a : A => f₁ a * f₂ a * f₃ a * f₄ a * f₅ a * f₆ a) :=
  ((((h₁.mul h₂).mul h₃).mul h₄).mul h₅).mul h₆

private theorem invariant_five_product_measurable {A : Type*} [MeasurableSpace A]
    (f₁ f₂ f₃ f₄ f₅ : A → ℂ)
    (h₁ : Measurable f₁) (h₂ : Measurable f₂) (h₃ : Measurable f₃)
    (h₄ : Measurable f₄) (h₅ : Measurable f₅) :
    Measurable (fun a : A => f₁ a * f₂ a * f₃ a * f₄ a * f₅ a) :=
  (((h₁.mul h₂).mul h₃).mul h₄).mul h₅

/-- The second finite six-kernel density at its four coefficient points. -/
def invariantSecondSixCoefficients (μ ν χ ψ : ℍ → ℂ)
    (e t : ℝ) (ζ z η ξ ρ σ : ℍ) : ℂ :=
  invariantSecondSix e t ζ z η ξ ρ σ * μ η * conj (ν ξ) * χ ρ * conj (ψ σ)

/-- The third finite six-kernel density at its four coefficient points. -/
def invariantThirdSixCoefficients (μ ν χ ψ : ℍ → ℂ)
    (e t : ℝ) (ζ z η ξ ρ σ : ℍ) : ℂ :=
  invariantThirdSix e t ζ z η ξ ρ σ * μ η * conj (ν ξ) * χ ρ * conj (ψ σ)

private theorem invariantSecondSix_comp_measurable {A : Type*} [MeasurableSpace A]
    (e t : ℝ) (ζ z η ξ ρ σ : A → ℍ)
    (hζ : Measurable ζ) (hz : Measurable z) (hη : Measurable η)
    (hξ : Measurable ξ) (hρ : Measurable ρ) (hσ : Measurable σ) :
    Measurable (fun a : A => invariantSecondSix e t (ζ a) (z a) (η a) (ξ a) (ρ a) (σ a)) := by
  have hE := invariantFourSameHalfKernel_comp_measurable ρ η hρ hη e
  have hT := invariantFourSameHalfKernel_comp_measurable σ ξ hσ hξ t
  have hk1 : Measurable (fun a : A => cauchySquare ((z a : ℂ)) (conj (σ a : ℂ))) :=
    invariant_cauchySquare_comp_measurable (fun a : A => (z a : ℂ)) (fun a : A => conj (σ a : ℂ))
      (invariant_upper_coe_comp_measurable z hz)
      (invariant_conj_comp_measurable (fun a : A => (σ a : ℂ)) (invariant_upper_coe_comp_measurable σ hσ))
  have hk2 : Measurable (fun a : A => cauchySquare (conj (z a : ℂ)) ((ρ a : ℂ))) :=
    invariant_cauchySquare_comp_measurable (fun a : A => conj (z a : ℂ)) (fun a : A => (ρ a : ℂ))
      (invariant_conj_comp_measurable (fun a : A => (z a : ℂ)) (invariant_upper_coe_comp_measurable z hz))
      (invariant_upper_coe_comp_measurable ρ hρ)
  have hk3 : Measurable (fun a : A => cauchySquare (conj (ζ a : ℂ)) ((η a : ℂ))) :=
    invariant_cauchySquare_comp_measurable (fun a : A => conj (ζ a : ℂ)) (fun a : A => (η a : ℂ))
      (invariant_conj_comp_measurable (fun a : A => (ζ a : ℂ)) (invariant_upper_coe_comp_measurable ζ hζ))
      (invariant_upper_coe_comp_measurable η hη)
  have hk4 : Measurable (fun a : A => cauchySquare ((ζ a : ℂ)) (conj (ξ a : ℂ))) :=
    invariant_cauchySquare_comp_measurable (fun a : A => (ζ a : ℂ)) (fun a : A => conj (ξ a : ℂ))
      (invariant_upper_coe_comp_measurable ζ hζ)
      (invariant_conj_comp_measurable (fun a : A => (ξ a : ℂ)) (invariant_upper_coe_comp_measurable ξ hξ))
  exact invariant_six_product_measurable
    (fun a : A => invariantFourSameHalfKernel e (ρ a) (η a))
    (fun a : A => cauchySquare (z a) (conj (σ a : ℂ)))
    (fun a : A => cauchySquare (conj (z a : ℂ)) (ρ a))
    (fun a : A => conj (invariantFourSameHalfKernel t (σ a) (ξ a)))
    (fun a : A => cauchySquare (conj (ζ a : ℂ)) (η a))
    (fun a : A => cauchySquare (ζ a) (conj (ξ a : ℂ)))
    hE hk1 hk2 (invariant_conj_comp_measurable _ hT) hk3 hk4

private theorem invariantSecondSixCoefficients_comp_measurable {A : Type*} [MeasurableSpace A]
    (μ ν χ ψ : ℍ → ℂ) (hμ : Measurable μ) (hν : Measurable ν)
    (hχ : Measurable χ) (hψ : Measurable ψ) (e t : ℝ) (ζ z η ξ ρ σ : A → ℍ)
    (hζ : Measurable ζ) (hz : Measurable z) (hη : Measurable η)
    (hξ : Measurable ξ) (hρ : Measurable ρ) (hσ : Measurable σ) :
    Measurable (fun a : A =>
      invariantSecondSixCoefficients μ ν χ ψ e t (ζ a) (z a) (η a) (ξ a) (ρ a) (σ a)) :=
  invariant_five_product_measurable
    (fun a : A => invariantSecondSix e t (ζ a) (z a) (η a) (ξ a) (ρ a) (σ a))
    (fun a : A => μ (η a)) (fun a : A => conj (ν (ξ a)))
    (fun a : A => χ (ρ a)) (fun a : A => conj (ψ (σ a)))
    (invariantSecondSix_comp_measurable e t ζ z η ξ ρ σ hζ hz hη hξ hρ hσ)
    (hμ.comp hη) (invariant_conj_comp_measurable _ (hν.comp hξ))
    (hχ.comp hρ) (invariant_conj_comp_measurable _ (hψ.comp hσ))

private theorem invariantThirdSix_comp_measurable {A : Type*} [MeasurableSpace A]
    (e t : ℝ) (ζ z η ξ ρ σ : A → ℍ)
    (hζ : Measurable ζ) (hz : Measurable z) (hη : Measurable η)
    (hξ : Measurable ξ) (hρ : Measurable ρ) (hσ : Measurable σ) :
    Measurable (fun a : A => invariantThirdSix e t (ζ a) (z a) (η a) (ξ a) (ρ a) (σ a)) := by
  have hE := invariantFourSameHalfKernel_comp_measurable ρ η hρ hη e
  have hT := invariantFourSameHalfKernel_comp_measurable σ ξ hσ hξ t
  have hk1 : Measurable (fun a : A => cauchySquare (conj (z a : ℂ)) ((ρ a : ℂ))) :=
    invariant_cauchySquare_comp_measurable (fun a : A => conj (z a : ℂ)) (fun a : A => (ρ a : ℂ))
      (invariant_conj_comp_measurable (fun a : A => (z a : ℂ)) (invariant_upper_coe_comp_measurable z hz))
      (invariant_upper_coe_comp_measurable ρ hρ)
  have hk2 : Measurable (fun a : A => cauchySquare ((z a : ℂ)) (conj (ξ a : ℂ))) :=
    invariant_cauchySquare_comp_measurable (fun a : A => (z a : ℂ)) (fun a : A => conj (ξ a : ℂ))
      (invariant_upper_coe_comp_measurable z hz)
      (invariant_conj_comp_measurable (fun a : A => (ξ a : ℂ)) (invariant_upper_coe_comp_measurable ξ hξ))
  have hk3 : Measurable (fun a : A => cauchySquare ((ζ a : ℂ)) (conj (σ a : ℂ))) :=
    invariant_cauchySquare_comp_measurable (fun a : A => (ζ a : ℂ)) (fun a : A => conj (σ a : ℂ))
      (invariant_upper_coe_comp_measurable ζ hζ)
      (invariant_conj_comp_measurable (fun a : A => (σ a : ℂ)) (invariant_upper_coe_comp_measurable σ hσ))
  have hk4 : Measurable (fun a : A => cauchySquare (conj (ζ a : ℂ)) ((η a : ℂ))) :=
    invariant_cauchySquare_comp_measurable (fun a : A => conj (ζ a : ℂ)) (fun a : A => (η a : ℂ))
      (invariant_conj_comp_measurable (fun a : A => (ζ a : ℂ)) (invariant_upper_coe_comp_measurable ζ hζ))
      (invariant_upper_coe_comp_measurable η hη)
  exact invariant_six_product_measurable
    (fun a : A => invariantFourSameHalfKernel e (ρ a) (η a))
    (fun a : A => cauchySquare (conj (z a : ℂ)) (ρ a))
    (fun a : A => cauchySquare (z a) (conj (ξ a : ℂ)))
    (fun a : A => cauchySquare (ζ a) (conj (σ a : ℂ)))
    (fun a : A => cauchySquare (conj (ζ a : ℂ)) (η a))
    (fun a : A => conj (invariantFourSameHalfKernel t (σ a) (ξ a)))
    hE hk1 hk2 hk3 hk4 (invariant_conj_comp_measurable _ hT)

private theorem invariantThirdSixCoefficients_comp_measurable {A : Type*} [MeasurableSpace A]
    (μ ν χ ψ : ℍ → ℂ) (hμ : Measurable μ) (hν : Measurable ν)
    (hχ : Measurable χ) (hψ : Measurable ψ) (e t : ℝ) (ζ z η ξ ρ σ : A → ℍ)
    (hζ : Measurable ζ) (hz : Measurable z) (hη : Measurable η)
    (hξ : Measurable ξ) (hρ : Measurable ρ) (hσ : Measurable σ) :
    Measurable (fun a : A =>
      invariantThirdSixCoefficients μ ν χ ψ e t (ζ a) (z a) (η a) (ξ a) (ρ a) (σ a)) :=
  invariant_five_product_measurable
    (fun a : A => invariantThirdSix e t (ζ a) (z a) (η a) (ξ a) (ρ a) (σ a))
    (fun a : A => μ (η a)) (fun a : A => conj (ν (ξ a)))
    (fun a : A => χ (ρ a)) (fun a : A => conj (ψ (σ a)))
    (invariantThirdSix_comp_measurable e t ζ z η ξ ρ σ hζ hz hη hξ hρ hσ)
    (hμ.comp hη) (invariant_conj_comp_measurable _ (hν.comp hξ))
    (hχ.comp hρ) (invariant_conj_comp_measurable _ (hψ.comp hσ))

private theorem invariantSecondSix_cycle_bound (e t : ℝ) (he : 0 < e) (ht : 0 < t)
    (ζ z η ξ ρ σ : ℍ) :
    ‖invariantSecondSix e t ζ z η ξ ρ σ‖ ≤
      ((1 / e ^ 2) * (1 / t ^ 2)) * cycleSixNorm ξ (((ζ, η), ρ), (z, σ)) := by
  simp only [invariantSecondSix, norm_mul, Complex.norm_conj, cycle_lower_norm]
  change ‖invariantFourSameHalfKernel e ρ η‖ * cycleKernel z σ * cycleKernel z ρ *
    ‖invariantFourSameHalfKernel t σ ξ‖ * cycleKernel ζ η * cycleKernel ζ ξ ≤ _
  calc
    _ ≤ (cycleKernel ρ η / e ^ 2) * cycleKernel z σ * cycleKernel z ρ *
        (cycleKernel σ ξ / t ^ 2) * cycleKernel ζ η * cycleKernel ζ ξ := by
      gcongr
      all_goals
        first
        | exact invariantFourSameHalfKernel_cross_bound e he ρ η
        | exact invariantFourSameHalfKernel_cross_bound t ht σ ξ
        | (unfold cycleKernel; positivity)
    _ = _ := by
      unfold cycleSixNorm
      rw [cycleKernel_symm ρ η, cycleKernel_symm z ρ, cycleKernel_symm ζ ξ]
      simp only [div_eq_mul_inv]
      ring

private theorem invariantThirdSix_cycle_bound (e t : ℝ) (he : 0 < e) (ht : 0 < t)
    (ζ z η ξ ρ σ : ℍ) :
    ‖invariantThirdSix e t ζ z η ξ ρ σ‖ ≤
      ((1 / e ^ 2) * (1 / t ^ 2)) * cycleSixNorm ξ (((z, ρ), η), (ζ, σ)) := by
  simp only [invariantThirdSix, norm_mul, Complex.norm_conj, cycle_lower_norm]
  change ‖invariantFourSameHalfKernel e ρ η‖ * cycleKernel z ρ * cycleKernel z ξ *
    cycleKernel ζ σ * cycleKernel ζ η * ‖invariantFourSameHalfKernel t σ ξ‖ ≤ _
  calc
    _ ≤ (cycleKernel ρ η / e ^ 2) * cycleKernel z ρ * cycleKernel z ξ *
        cycleKernel ζ σ * cycleKernel ζ η * (cycleKernel σ ξ / t ^ 2) := by
      gcongr
      all_goals
        first
        | exact invariantFourSameHalfKernel_cross_bound e he ρ η
        | exact invariantFourSameHalfKernel_cross_bound t ht σ ξ
        | (unfold cycleKernel; positivity)
    _ = _ := by
      unfold cycleSixNorm
      rw [cycleKernel_symm z ξ, cycleKernel_symm ζ η]
      simp only [div_eq_mul_inv]
      ring

open Surfaces

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (p : ℍ → X) {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)

/-- The second actual six-factor source at its two positive invariant exclusions. -/
def harmonicInvariantSecondSix (e t : ℝ)
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (a : ℍ × (((ℍ × ℍ) × ℍ) × (ℍ × ℍ))) : ℂ :=
  invariantSecondSixCoefficients
    (NativeHarmonicBeltrami.coefficient R p u) (NativeHarmonicBeltrami.coefficient R p v)
    (NativeHarmonicBeltrami.coefficient R p w) (NativeHarmonicBeltrami.coefficient R p s)
    e t a.2.1.1.1 a.2.2.1 a.2.1.1.2 a.1 a.2.1.2 a.2.2.2

include hp in
private theorem harmonicInvariantSecondSix_measurable (e t : ℝ)
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    Measurable (harmonicInvariantSecondSix R p e t u v w s) :=
  invariantSecondSixCoefficients_comp_measurable
    (NativeHarmonicBeltrami.coefficient R p u) (NativeHarmonicBeltrami.coefficient R p v)
    (NativeHarmonicBeltrami.coefficient R p w) (NativeHarmonicBeltrami.coefficient R p s)
    (NativeHarmonicBeltrami.coefficient_continuous R p hp u).measurable
    (NativeHarmonicBeltrami.coefficient_continuous R p hp v).measurable
    (NativeHarmonicBeltrami.coefficient_continuous R p hp w).measurable
    (NativeHarmonicBeltrami.coefficient_continuous R p hp s).measurable e t
    (fun a : CrossCycleSix => a.2.1.1.1)
    (fun a : CrossCycleSix => a.2.2.1)
    (fun a : CrossCycleSix => a.2.1.1.2)
    (fun a : CrossCycleSix => a.1)
    (fun a : CrossCycleSix => a.2.1.2)
    (fun a : CrossCycleSix => a.2.2.2)
    measurable_snd.fst.fst.fst measurable_snd.snd.fst measurable_snd.fst.fst.snd
    measurable_fst measurable_snd.fst.snd measurable_snd.snd.snd

/-- The third actual six-factor source at its two positive invariant exclusions. -/
def harmonicInvariantThirdSix (e t : ℝ)
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (a : ℍ × (((ℍ × ℍ) × ℍ) × (ℍ × ℍ))) : ℂ :=
  invariantThirdSixCoefficients
    (NativeHarmonicBeltrami.coefficient R p u) (NativeHarmonicBeltrami.coefficient R p v)
    (NativeHarmonicBeltrami.coefficient R p w) (NativeHarmonicBeltrami.coefficient R p s)
    e t a.2.2.1 a.2.1.1.1 a.2.1.2 a.1 a.2.1.1.2 a.2.2.2

include hp in
private theorem harmonicInvariantThirdSix_measurable (e t : ℝ)
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    Measurable (harmonicInvariantThirdSix R p e t u v w s) :=
  invariantThirdSixCoefficients_comp_measurable
    (NativeHarmonicBeltrami.coefficient R p u) (NativeHarmonicBeltrami.coefficient R p v)
    (NativeHarmonicBeltrami.coefficient R p w) (NativeHarmonicBeltrami.coefficient R p s)
    (NativeHarmonicBeltrami.coefficient_continuous R p hp u).measurable
    (NativeHarmonicBeltrami.coefficient_continuous R p hp v).measurable
    (NativeHarmonicBeltrami.coefficient_continuous R p hp w).measurable
    (NativeHarmonicBeltrami.coefficient_continuous R p hp s).measurable e t
    (fun a : CrossCycleSix => a.2.2.1)
    (fun a : CrossCycleSix => a.2.1.1.1)
    (fun a : CrossCycleSix => a.2.1.2)
    (fun a : CrossCycleSix => a.1)
    (fun a : CrossCycleSix => a.2.1.1.2)
    (fun a : CrossCycleSix => a.2.2.2)
    measurable_snd.snd.fst measurable_snd.fst.fst.fst measurable_snd.fst.snd
    measurable_fst measurable_snd.fst.fst.snd measurable_snd.snd.snd

include hp in
/-- The four actual harmonic coefficients have a uniform product bound. -/
theorem invariantFour_coefficients_bound
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η ξ ρ σ : ℍ,
      ‖NativeHarmonicBeltrami.coefficient R p u η *
          conj (NativeHarmonicBeltrami.coefficient R p v ξ) *
        NativeHarmonicBeltrami.coefficient R p w ρ *
          conj (NativeHarmonicBeltrami.coefficient R p s σ)‖ ≤ C := by
  obtain ⟨Mu, hMu, hu⟩ := uniformizedQuadratic_weightedBound R p hp u
  obtain ⟨Mv, hMv, hv⟩ := uniformizedQuadratic_weightedBound R p hp v
  obtain ⟨Mw, hMw, hw⟩ := uniformizedQuadratic_weightedBound R p hp w
  obtain ⟨Ms, hMs, hs⟩ := uniformizedQuadratic_weightedBound R p hp s
  refine ⟨Mu * Mv * Mw * Ms, by positivity, fun η ξ ρ σ => ?_⟩
  simp only [norm_mul, Complex.norm_conj, NativeHarmonicBeltrami.norm_coefficient]
  exact mul_le_mul
    (mul_le_mul
      (mul_le_mul (hu (η : ℂ) η.im_pos) (hv (ξ : ℂ) ξ.im_pos)
        (by positivity) hMu)
      (hw (ρ : ℂ) ρ.im_pos) (by positivity) (by positivity))
    (hs (σ : ℂ) σ.im_pos) (by positivity) (by positivity)

/-- A measurable density dominated by the concrete six-cross cycle has its
absolute row integral bounded by the original inverse-square height. -/
theorem invariantCycle_root_bound (f : CrossCycleSix → ℂ) (hm : Measurable f)
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ x : ℍ, ∀ a : CrossCycleFive, ‖f (x, a)‖ ≤ C * cycleSixNorm x a) :
    ∀ x : ℍ, Integrable (fun a : CrossCycleFive => f (x, a)) cycleFiveArea ∧
      (∫ a : CrossCycleFive, ‖f (x, a)‖ ∂cycleFiveArea) ≤
        (C * cycleMass ^ 4 * Real.pi / 4) * (x.im ^ 2)⁻¹ := by
  intro x
  have hrowm : Measurable (fun a : CrossCycleFive => f (x, a)) :=
    hm.comp ((measurable_const : Measurable (fun _ : CrossCycleFive => x)).prodMk measurable_id)
  have hi : Integrable (fun a : CrossCycleFive => f (x, a)) cycleFiveArea :=
    ((cycleSixNorm_integrable x).1.const_mul C).mono' hrowm.aestronglyMeasurable
      (Eventually.of_forall (hb x))
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ a : CrossCycleFive, C * cycleSixNorm x a ∂cycleFiveArea :=
      integral_mono_ae hi.norm ((cycleSixNorm_integrable x).1.const_mul C)
        (Eventually.of_forall (hb x))
    _ = C * ∫ a : CrossCycleFive, cycleSixNorm x a ∂cycleFiveArea := integral_const_mul _ _
    _ ≤ C * (cycleMass ^ 4 * ∫ y : ℍ, cycleKernel x y ^ 2 ∂flatArea) :=
      mul_le_mul_of_nonneg_left (cycleSixNorm_integrable x).2 hC
    _ ≤ C * (cycleMass ^ 4 * (Real.pi / (4 * x.im ^ 2))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (cycleAnchor_mass_bound x) (by positivity)) hC
    _ = _ := by field_simp [pow_ne_zero 2 x.im_pos.ne']

include hp in
private theorem harmonicInvariantSecondSix_root_bound (e t : ℝ) (he : 0 < e) (ht : 0 < t)
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℍ,
      Integrable (fun a : CrossCycleFive => harmonicInvariantSecondSix R p e t u v w s (x, a))
        cycleFiveArea ∧
      (∫ a : CrossCycleFive, ‖harmonicInvariantSecondSix R p e t u v w s (x, a)‖
        ∂cycleFiveArea) ≤ M * (x.im ^ 2)⁻¹ := by
  obtain ⟨C, hC, hb⟩ := invariantFour_coefficients_bound R p hp u v w s
  let D : ℝ := C * ((1 / e ^ 2) * (1 / t ^ 2))
  refine ⟨D * cycleMass ^ 4 * Real.pi / 4, by dsimp only [D]; positivity, ?_⟩
  apply invariantCycle_root_bound _ (harmonicInvariantSecondSix_measurable R p hp e t u v w s)
    D (by dsimp only [D]; positivity)
  intro x a
  have hf : harmonicInvariantSecondSix R p e t u v w s (x, a) =
      invariantSecondSix e t a.1.1.1 a.2.1 a.1.1.2 x a.1.2 a.2.2 *
        (NativeHarmonicBeltrami.coefficient R p u a.1.1.2 *
            conj (NativeHarmonicBeltrami.coefficient R p v x) *
          NativeHarmonicBeltrami.coefficient R p w a.1.2 *
            conj (NativeHarmonicBeltrami.coefficient R p s a.2.2)) := by
    unfold harmonicInvariantSecondSix invariantSecondSixCoefficients
    ring
  rw [hf, norm_mul]
  have hK := invariantSecondSix_cycle_bound e t he ht a.1.1.1 a.2.1 a.1.1.2 x a.1.2 a.2.2
  have hnn : 0 ≤ ((1 / e ^ 2) * (1 / t ^ 2)) * cycleSixNorm x a := by
    unfold cycleSixNorm cycleKernel
    positivity
  exact (mul_le_mul hK (hb _ _ _ _) (norm_nonneg _) hnn).trans_eq (by dsimp only [D]; ring)

include hp in
private theorem harmonicInvariantThirdSix_root_bound (e t : ℝ) (he : 0 < e) (ht : 0 < t)
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℍ,
      Integrable (fun a : CrossCycleFive => harmonicInvariantThirdSix R p e t u v w s (x, a))
        cycleFiveArea ∧
      (∫ a : CrossCycleFive, ‖harmonicInvariantThirdSix R p e t u v w s (x, a)‖
        ∂cycleFiveArea) ≤ M * (x.im ^ 2)⁻¹ := by
  obtain ⟨C, hC, hb⟩ := invariantFour_coefficients_bound R p hp u v w s
  let D : ℝ := C * ((1 / e ^ 2) * (1 / t ^ 2))
  refine ⟨D * cycleMass ^ 4 * Real.pi / 4, by dsimp only [D]; positivity, ?_⟩
  apply invariantCycle_root_bound _ (harmonicInvariantThirdSix_measurable R p hp e t u v w s)
    D (by dsimp only [D]; positivity)
  intro x a
  have hf : harmonicInvariantThirdSix R p e t u v w s (x, a) =
      invariantThirdSix e t a.2.1 a.1.1.1 a.1.2 x a.1.1.2 a.2.2 *
        (NativeHarmonicBeltrami.coefficient R p u a.1.2 *
            conj (NativeHarmonicBeltrami.coefficient R p v x) *
          NativeHarmonicBeltrami.coefficient R p w a.1.1.2 *
            conj (NativeHarmonicBeltrami.coefficient R p s a.2.2)) := by
    unfold harmonicInvariantThirdSix invariantThirdSixCoefficients
    ring
  rw [hf, norm_mul]
  have hK := invariantThirdSix_cycle_bound e t he ht a.2.1 a.1.1.1 a.1.2 x a.1.1.2 a.2.2
  have hnn : 0 ≤ ((1 / e ^ 2) * (1 / t ^ 2)) * cycleSixNorm x a := by
    unfold cycleSixNorm cycleKernel
    positivity
  exact (mul_le_mul hK (hb _ _ _ _) (norm_nonneg _) hnn).trans_eq (by dsimp only [D]; ring)

variable (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)

include hp hF in
/-- The concrete cycle row bound gives absolute integration on the original
coefficient fundamental-region cylinder. -/
theorem invariantCycle_integrable_original_region (f : CrossCycleSix → ℂ)
    (hm : Measurable f) (M : ℝ)
    (hb : ∀ x : ℍ, Integrable (fun a : CrossCycleFive => f (x, a)) cycleFiveArea ∧
      (∫ a : CrossCycleFive, ‖f (x, a)‖ ∂cycleFiveArea) ≤ M * (x.im ^ 2)⁻¹) :
    IntegrableOn f {a : CrossCycleSix | a.1 ∈ F} cycleSixArea := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  let mass : ℍ → ℝ := fun x => ∫ a : CrossCycleFive, ‖f (x, a)‖ ∂cycleFiveArea
  let fc : ℍ → ℂ := fun x => (mass x : ℂ)
  have hmassm : StronglyMeasurable mass := hm.stronglyMeasurable.norm.integral_prod_right'
  have hfcm : Measurable fc := Complex.continuous_ofReal.measurable.comp hmassm.measurable
  have hweighted (x : ℍ) : ‖fc x‖ * x.im ^ 2 ≤ M := by
    have hnn : 0 ≤ mass x := integral_nonneg fun a => norm_nonneg _
    apply (le_div_iff₀ (sq_pos_of_pos x.im_pos)).mp
    simpa only [fc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn,
      div_eq_mul_inv] using (hb x).2
  let fp : ℂ → ℂ := fun z => if hz : 0 < z.im then fc ⟨z, hz⟩ else 0
  have hfp_eq : fp ∘ UpperHalfPlane.coe = fc := by
    funext x
    change (if hz : 0 < (x : ℂ).im then fc ⟨(x : ℂ), hz⟩ else 0) = fc x
    rw [dite_eq_left (show 0 < (x : ℂ).im from x.im_pos)]
  have hfp : AEStronglyMeasurable fp (volume.restrict upperHalf) := by
    rw [← map_flat_coe]
    apply (UpperHalfPlane.measurableEmbedding_coe.aestronglyMeasurable_map_iff).mpr
    rw [hfp_eq]
    exact hfcm.aestronglyMeasurable
  have hfpBound : ∃ M : ℝ, ∀ᵐ z ∂(volume.restrict upperHalf), ‖fp z‖ * z.im ^ 2 ≤ M := by
    refine ⟨M, ae_restrict_of_forall_mem isOpen_upperHalf.measurableSet fun z hz => ?_⟩
    simpa only [fp, show 0 < z.im from hz, dite_true, UpperHalfPlane.im] using
      hweighted ⟨z, hz⟩
  have hi := sourceFundamentalDomainH_integrable_of_weighted_bound R
    (LiZhongQC.utm_x_isFuchsian hp) hp (Fuchsian.closedPlanarRegion_isFundamentalDomainH P hF)
    hfp hfpBound
  have ho := (Fuchsian.integrableOn_openPlanarRegion_iff_closedPlanarRegion
    hF.1 hF.2.2.2 fp).mpr hi
  have hflat := (UpperHalfPlane.measurableEmbedding_coe.integrableOn_iff_comap
    (image_subset_range UpperHalfPlane.coe F)).mp ho
  have hfc : IntegrableOn fc F flatArea := by
    change IntegrableOn (fp ∘ UpperHalfPlane.coe)
      (UpperHalfPlane.coe ⁻¹' (UpperHalfPlane.coe '' F)) flatArea at hflat
    simpa only [hfp_eq, UpperHalfPlane.coe_injective.preimage_image] using hflat
  have hmass : Integrable mass (flatArea.restrict F) := by
    unfold IntegrableOn at hfc
    simpa only [fc, RCLike.re_eq_complex_re, Complex.ofReal_re] using hfc.re
  have hjoint : Integrable f ((flatArea.restrict F).prod cycleFiveArea) :=
    (integrable_prod_iff hm.aestronglyMeasurable).2
      ⟨Eventually.of_forall fun x => (hb x).1, hmass⟩
  unfold IntegrableOn cycleSixArea
  rw [show {a : CrossCycleSix | a.1 ∈ F} = F ×ˢ (univ : Set CrossCycleFive) by
    ext a; simp only [mem_ofPred_eq, mem_prod, mem_univ, and_true],
    ← Measure.prod_restrict, Measure.restrict_univ]
  exact hjoint

include hp hF in
private theorem harmonicInvariantSecondSix_integrable_original_region
    (e t : ℝ) (he : 0 < e) (ht : 0 < t)
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    IntegrableOn (harmonicInvariantSecondSix R p e t u v w s)
      {a : CrossCycleSix | a.1 ∈ F} cycleSixArea := by
  obtain ⟨M, _, hb⟩ := harmonicInvariantSecondSix_root_bound R p hp e t he ht u v w s
  exact invariantCycle_integrable_original_region R p hp P F hF _
    (harmonicInvariantSecondSix_measurable R p hp e t u v w s) M hb

include hp hF in
private theorem harmonicInvariantThirdSix_integrable_original_region
    (e t : ℝ) (he : 0 < e) (ht : 0 < t)
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    IntegrableOn (harmonicInvariantThirdSix R p e t u v w s)
      {a : CrossCycleSix | a.1 ∈ F} cycleSixArea := by
  obtain ⟨M, _, hb⟩ := harmonicInvariantThirdSix_root_bound R p hp e t he ht u v w s
  exact invariantCycle_integrable_original_region R p hp P F hF _
    (harmonicInvariantThirdSix_measurable R p hp e t u v w s) M hb

/-- The six actual height squares convert a flat cycle density to its
hyperbolic product-measure density. -/
def invariantCutSixDensity (f : CrossCycleSix → ℂ) (a : CrossCycleSix) : ℂ :=
  ((a.1.im : ℂ) ^ 2 *
    (((a.2.1.1.1.im : ℂ) ^ 2 * (a.2.1.1.2.im : ℂ) ^ 2) * (a.2.1.2.im : ℂ) ^ 2) *
      ((a.2.2.1.im : ℂ) ^ 2 * (a.2.2.2.im : ℂ) ^ 2)) * f a

private theorem invariantCutSixDensity_flat_cancel (f : CrossCycleSix → ℂ) (a : CrossCycleSix) :
    (cycleDensitySix a).toReal • invariantCutSixDensity f a = f a := by
  simp only [cycleDensitySix, cycleDensityFive, cycleDensityThree, cycleDensityTwo,
    ENNReal.toReal_mul, hyperbolicDensity, ENNReal.coe_toReal, NNReal.coe_pow,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_mk, invariantCutSixDensity, Complex.real_smul]
  push_cast
  field_simp [a.1.im_ne_zero, a.2.1.1.1.im_ne_zero, a.2.1.1.2.im_ne_zero,
    a.2.1.2.im_ne_zero, a.2.2.1.im_ne_zero, a.2.2.2.im_ne_zero]

private theorem invariantCutSixDensity_integrable_flat (f : CrossCycleSix → ℂ)
    (S : Set CrossCycleSix) (hS : MeasurableSet S) :
    IntegrableOn (invariantCutSixDensity f) S cycleSixHyperbolicArea ↔
      IntegrableOn f S cycleSixArea := by
  unfold IntegrableOn
  rw [cycleSix_hyperbolic_withDensity, MeasureTheory.restrict_withDensity hS cycleDensitySix,
    integrable_withDensity_iff_integrable_smul' cycleDensitySix_measurable
      (Eventually.of_forall cycleDensitySix_finite)]
  exact integrable_congr (Eventually.of_forall (invariantCutSixDensity_flat_cancel f))

private theorem invariantCutSixDensity_integral_flat (f : CrossCycleSix → ℂ)
    (S : Set CrossCycleSix) (hS : MeasurableSet S) :
    (∫ a in S, invariantCutSixDensity f a ∂cycleSixHyperbolicArea) =
      ∫ a in S, f a ∂cycleSixArea := by
  rw [cycleSix_hyperbolic_withDensity, MeasureTheory.restrict_withDensity hS cycleDensitySix,
    integral_withDensity_eq_integral_toReal_smul cycleDensitySix_measurable
      (Eventually.of_forall cycleDensitySix_finite)]
  exact integral_congr_ae (Eventually.of_forall (invariantCutSixDensity_flat_cancel f))

/-- The common automorphy factor of the six original kernels, with the four
coefficient slots and two inserted anchors retained. -/
def invariantSixDeckFactor (dζ dz dη dξ dρ dσ : ℂ) : ℂ :=
  (dη ^ 4 * dρ ^ 4 * conj dξ ^ 4 * conj dσ ^ 4) *
    (dζ ^ 2 * conj dζ ^ 2) * (dz ^ 2 * conj dz ^ 2)

/-- The six original height squares in either of the two concrete cycle
coordinate orders. -/
def invariantSixHeight (third : Bool) (yζ yz yη yξ yρ yσ : ℂ) : ℂ :=
  if third then yξ ^ 2 * ((yz ^ 2 * yρ ^ 2) * yη ^ 2) * (yζ ^ 2 * yσ ^ 2)
  else yξ ^ 2 * ((yζ ^ 2 * yη ^ 2) * yρ ^ 2) * (yz ^ 2 * yσ ^ 2)

private theorem invariantSecondSix_kernel_scalar
    (dζ dz dη dξ dρ dσ k1 k2 k3 k4 k5 k6 : ℂ) :
    (dρ ^ 2 * dη ^ 2 * k1) * (dz ^ 2 * conj dσ ^ 2 * k2) *
      (conj dz ^ 2 * dρ ^ 2 * k3) * conj (dσ ^ 2 * dξ ^ 2 * k4) *
      (conj dζ ^ 2 * dη ^ 2 * k5) * (dζ ^ 2 * conj dξ ^ 2 * k6) =
    invariantSixDeckFactor dζ dz dη dξ dρ dσ * (k1 * k2 * k3 * conj k4 * k5 * k6) := by
  simp only [invariantSixDeckFactor, map_mul, map_pow]
  ring

private theorem invariantThirdSix_kernel_scalar
    (dζ dz dη dξ dρ dσ k1 k2 k3 k4 k5 k6 : ℂ) :
    (dρ ^ 2 * dη ^ 2 * k1) * (conj dz ^ 2 * dρ ^ 2 * k2) *
      (dz ^ 2 * conj dξ ^ 2 * k3) * (dζ ^ 2 * conj dσ ^ 2 * k4) *
      (conj dζ ^ 2 * dη ^ 2 * k5) * conj (dσ ^ 2 * dξ ^ 2 * k6) =
    invariantSixDeckFactor dζ dz dη dξ dρ dσ * (k1 * k2 * k3 * k4 * k5 * conj k6) := by
  simp only [invariantSixDeckFactor, map_mul, map_pow]
  ring

private theorem invariant_anchor_scalar_cancel (y d c : ℂ) (hd : d ≠ 0) (hc : c ≠ 0) :
    (y / (d * c)) ^ 2 * (d ^ 2 * c ^ 2) = y ^ 2 := by
  rw [div_pow, mul_pow]
  exact div_mul_cancel₀ (y ^ 2) (mul_ne_zero (pow_ne_zero 2 hd) (pow_ne_zero 2 hc))

private theorem invariant_upper_phase_scalar_cancel (d c : ℂ) (hd : d ≠ 0) :
    d ^ 4 * (c ^ 2 / d ^ 2) = d ^ 2 * c ^ 2 := by
  calc
    _ = (d ^ 2 * c ^ 2) * (d ^ 2 / d ^ 2) := by
      rw [show d ^ 4 = d ^ 2 * d ^ 2 from pow_add d 2 2]
      simp only [div_eq_mul_inv]
      ac_rfl
    _ = _ := by rw [div_self (pow_ne_zero 2 hd), mul_one]

private theorem invariant_lower_phase_scalar_cancel (d c : ℂ) (hc : c ≠ 0) :
    c ^ 4 * (d ^ 2 / c ^ 2) = d ^ 2 * c ^ 2 :=
  (invariant_upper_phase_scalar_cancel c d hc).trans (mul_comm _ _)

/-- The common six-kernel automorphy factor cancels against the original
height squares and the four harmonic coefficient phases. -/
theorem invariantSix_density_scalar (third : Bool)
    (yζ yz yη yξ yρ yσ dζ dz dη dξ dρ dσ k μ ν χ ψ : ℂ)
    (hdζ : dζ ≠ 0) (hdz : dz ≠ 0) (hdη : dη ≠ 0) (hdξ : dξ ≠ 0)
    (hdρ : dρ ≠ 0) (hdσ : dσ ≠ 0)
    (hcζ : conj dζ ≠ 0) (hcz : conj dz ≠ 0) (hcη : conj dη ≠ 0) (hcξ : conj dξ ≠ 0)
    (hcρ : conj dρ ≠ 0) (hcσ : conj dσ ≠ 0) :
    invariantSixHeight third
      (yζ / (dζ * conj dζ)) (yz / (dz * conj dz))
      (yη / (dη * conj dη)) (yξ / (dξ * conj dξ))
      (yρ / (dρ * conj dρ)) (yσ / (dσ * conj dσ)) *
      ((invariantSixDeckFactor dζ dz dη dξ dρ dσ * k) *
        (μ * conj dη ^ 2 / dη ^ 2) * conj (ν * conj dξ ^ 2 / dξ ^ 2) *
        (χ * conj dρ ^ 2 / dρ ^ 2) * conj (ψ * conj dσ ^ 2 / dσ ^ 2)) =
    invariantSixHeight third yζ yz yη yξ yρ yσ * (k * μ * conj ν * χ * conj ψ) := by
  calc
    _ = ((yζ / (dζ * conj dζ)) ^ 2 * (dζ ^ 2 * conj dζ ^ 2)) *
        ((yz / (dz * conj dz)) ^ 2 * (dz ^ 2 * conj dz ^ 2)) *
        ((yη / (dη * conj dη)) ^ 2 * (dη ^ 4 * (conj dη ^ 2 / dη ^ 2))) *
        ((yξ / (dξ * conj dξ)) ^ 2 * (conj dξ ^ 4 * (dξ ^ 2 / conj dξ ^ 2))) *
        ((yρ / (dρ * conj dρ)) ^ 2 * (dρ ^ 4 * (conj dρ ^ 2 / dρ ^ 2))) *
        ((yσ / (dσ * conj dσ)) ^ 2 * (conj dσ ^ 4 * (dσ ^ 2 / conj dσ ^ 2))) *
        (k * μ * conj ν * χ * conj ψ) := by
      cases third <;>
        simp only [invariantSixHeight, Bool.false_eq_true, ↓reduceIte,
          invariantSixDeckFactor, map_mul, map_div₀, map_pow, Complex.conj_conj,
          mul_div_assoc] <;> ring
    _ = (yζ ^ 2 * yz ^ 2 * yη ^ 2 * yξ ^ 2 * yρ ^ 2 * yσ ^ 2) *
        (k * μ * conj ν * χ * conj ψ) := by
      rw [invariant_upper_phase_scalar_cancel dη (conj dη) hdη,
        invariant_lower_phase_scalar_cancel dξ (conj dξ) hcξ,
        invariant_upper_phase_scalar_cancel dρ (conj dρ) hdρ,
        invariant_lower_phase_scalar_cancel dσ (conj dσ) hcσ,
        invariant_anchor_scalar_cancel yζ dζ (conj dζ) hdζ hcζ,
        invariant_anchor_scalar_cancel yz dz (conj dz) hdz hcz,
        invariant_anchor_scalar_cancel yη dη (conj dη) hdη hcη,
        invariant_anchor_scalar_cancel yξ dξ (conj dξ) hdξ hcξ,
        invariant_anchor_scalar_cancel yρ dρ (conj dρ) hdρ hcρ,
        invariant_anchor_scalar_cancel yσ dσ (conj dσ) hdσ hcσ]
    _ = _ := by
      cases third <;> simp only [invariantSixHeight, Bool.false_eq_true, ↓reduceIte] <;> ac_rfl

private theorem invariantSecondSix_kernel_deck (e t : ℝ) (γ : Deck) (ζ z η ξ ρ σ : ℍ) :
    invariantSecondSix e t (γ • ζ) (γ • z) (γ • η) (γ • ξ) (γ • ρ) (γ • σ) =
      invariantSixDeckFactor (denominator γ ζ) (denominator γ z) (denominator γ η)
        (denominator γ ξ) (denominator γ ρ) (denominator γ σ) * invariantSecondSix e t ζ z η ξ ρ σ := by
  unfold invariantSecondSix
  rw [invariantFourSameHalfKernel_deck, cauchySquare_lower_smul, cauchySquare_cross_smul,
    invariantFourSameHalfKernel_deck, cauchySquare_cross_smul, cauchySquare_lower_smul]
  exact invariantSecondSix_kernel_scalar
    (denominator γ ζ) (denominator γ z) (denominator γ η)
    (denominator γ ξ) (denominator γ ρ) (denominator γ σ)
    (invariantFourSameHalfKernel e ρ η)
    (cauchySquare z (conj (σ : ℂ)))
    (cauchySquare (conj (z : ℂ)) ρ)
    (invariantFourSameHalfKernel t σ ξ)
    (cauchySquare (conj (ζ : ℂ)) η)
    (cauchySquare ζ (conj (ξ : ℂ)))

private theorem invariantSecondSixCoefficients_deck
    (μ ν χ ψ : ℍ → ℂ) (e t : ℝ) (γ : Deck)
    (hμ : ∀ x : ℍ, μ (γ • x) = μ x * conj (denominator γ x) ^ 2 / denominator γ x ^ 2)
    (hν : ∀ x : ℍ, ν (γ • x) = ν x * conj (denominator γ x) ^ 2 / denominator γ x ^ 2)
    (hχ : ∀ x : ℍ, χ (γ • x) = χ x * conj (denominator γ x) ^ 2 / denominator γ x ^ 2)
    (hψ : ∀ x : ℍ, ψ (γ • x) = ψ x * conj (denominator γ x) ^ 2 / denominator γ x ^ 2)
    (ζ z η ξ ρ σ : ℍ) :
    invariantSixHeight false ((γ • ζ : ℍ).im : ℂ) ((γ • z : ℍ).im : ℂ)
        ((γ • η : ℍ).im : ℂ) ((γ • ξ : ℍ).im : ℂ)
        ((γ • ρ : ℍ).im : ℂ) ((γ • σ : ℍ).im : ℂ) *
      invariantSecondSixCoefficients μ ν χ ψ e t (γ • ζ) (γ • z) (γ • η) (γ • ξ) (γ • ρ) (γ • σ) =
    invariantSixHeight false (ζ.im : ℂ) (z.im : ℂ) (η.im : ℂ) (ξ.im : ℂ) (ρ.im : ℂ) (σ.im : ℂ) *
      invariantSecondSixCoefficients μ ν χ ψ e t ζ z η ξ ρ σ := by
  unfold invariantSecondSixCoefficients
  rw [invariantSecondSix_kernel_deck,
    cycle_height_deck, cycle_height_deck, cycle_height_deck,
    cycle_height_deck, cycle_height_deck, cycle_height_deck,
    hμ η, hν ξ, hχ ρ, hψ σ]
  exact invariantSix_density_scalar false
    (ζ.im : ℂ) (z.im : ℂ) (η.im : ℂ) (ξ.im : ℂ) (ρ.im : ℂ) (σ.im : ℂ)
    (denominator γ ζ) (denominator γ z) (denominator γ η)
    (denominator γ ξ) (denominator γ ρ) (denominator γ σ)
    (invariantSecondSix e t ζ z η ξ ρ σ) (μ η) (ν ξ) (χ ρ) (ψ σ)
    (denominator_ne_zero γ ζ) (denominator_ne_zero γ z) (denominator_ne_zero γ η)
    (denominator_ne_zero γ ξ) (denominator_ne_zero γ ρ) (denominator_ne_zero γ σ)
    (cycle_denominator_conj_ne_zero γ ζ) (cycle_denominator_conj_ne_zero γ z)
    (cycle_denominator_conj_ne_zero γ η) (cycle_denominator_conj_ne_zero γ ξ)
    (cycle_denominator_conj_ne_zero γ ρ) (cycle_denominator_conj_ne_zero γ σ)

private theorem invariantThirdSix_kernel_deck (e t : ℝ) (γ : Deck) (ζ z η ξ ρ σ : ℍ) :
    invariantThirdSix e t (γ • ζ) (γ • z) (γ • η) (γ • ξ) (γ • ρ) (γ • σ) =
      invariantSixDeckFactor (denominator γ ζ) (denominator γ z) (denominator γ η)
        (denominator γ ξ) (denominator γ ρ) (denominator γ σ) * invariantThirdSix e t ζ z η ξ ρ σ := by
  unfold invariantThirdSix
  rw [invariantFourSameHalfKernel_deck, cauchySquare_cross_smul, cauchySquare_lower_smul,
    cauchySquare_lower_smul, cauchySquare_cross_smul, invariantFourSameHalfKernel_deck]
  exact invariantThirdSix_kernel_scalar
    (denominator γ ζ) (denominator γ z) (denominator γ η)
    (denominator γ ξ) (denominator γ ρ) (denominator γ σ)
    (invariantFourSameHalfKernel e ρ η)
    (cauchySquare (conj (z : ℂ)) ρ)
    (cauchySquare z (conj (ξ : ℂ)))
    (cauchySquare ζ (conj (σ : ℂ)))
    (cauchySquare (conj (ζ : ℂ)) η)
    (invariantFourSameHalfKernel t σ ξ)

private theorem invariantThirdSixCoefficients_deck
    (μ ν χ ψ : ℍ → ℂ) (e t : ℝ) (γ : Deck)
    (hμ : ∀ x : ℍ, μ (γ • x) = μ x * conj (denominator γ x) ^ 2 / denominator γ x ^ 2)
    (hν : ∀ x : ℍ, ν (γ • x) = ν x * conj (denominator γ x) ^ 2 / denominator γ x ^ 2)
    (hχ : ∀ x : ℍ, χ (γ • x) = χ x * conj (denominator γ x) ^ 2 / denominator γ x ^ 2)
    (hψ : ∀ x : ℍ, ψ (γ • x) = ψ x * conj (denominator γ x) ^ 2 / denominator γ x ^ 2)
    (ζ z η ξ ρ σ : ℍ) :
    invariantSixHeight true ((γ • ζ : ℍ).im : ℂ) ((γ • z : ℍ).im : ℂ)
        ((γ • η : ℍ).im : ℂ) ((γ • ξ : ℍ).im : ℂ)
        ((γ • ρ : ℍ).im : ℂ) ((γ • σ : ℍ).im : ℂ) *
      invariantThirdSixCoefficients μ ν χ ψ e t (γ • ζ) (γ • z) (γ • η) (γ • ξ) (γ • ρ) (γ • σ) =
    invariantSixHeight true (ζ.im : ℂ) (z.im : ℂ) (η.im : ℂ) (ξ.im : ℂ) (ρ.im : ℂ) (σ.im : ℂ) *
      invariantThirdSixCoefficients μ ν χ ψ e t ζ z η ξ ρ σ := by
  unfold invariantThirdSixCoefficients
  rw [invariantThirdSix_kernel_deck,
    cycle_height_deck, cycle_height_deck, cycle_height_deck,
    cycle_height_deck, cycle_height_deck, cycle_height_deck,
    hμ η, hν ξ, hχ ρ, hψ σ]
  exact invariantSix_density_scalar true
    (ζ.im : ℂ) (z.im : ℂ) (η.im : ℂ) (ξ.im : ℂ) (ρ.im : ℂ) (σ.im : ℂ)
    (denominator γ ζ) (denominator γ z) (denominator γ η)
    (denominator γ ξ) (denominator γ ρ) (denominator γ σ)
    (invariantThirdSix e t ζ z η ξ ρ σ) (μ η) (ν ξ) (χ ρ) (ψ σ)
    (denominator_ne_zero γ ζ) (denominator_ne_zero γ z) (denominator_ne_zero γ η)
    (denominator_ne_zero γ ξ) (denominator_ne_zero γ ρ) (denominator_ne_zero γ σ)
    (cycle_denominator_conj_ne_zero γ ζ) (cycle_denominator_conj_ne_zero γ z)
    (cycle_denominator_conj_ne_zero γ η) (cycle_denominator_conj_ne_zero γ ξ)
    (cycle_denominator_conj_ne_zero γ ρ) (cycle_denominator_conj_ne_zero γ σ)

include hp in
private theorem harmonicInvariantSecondSixDensity_deck (e t : ℝ)
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (γ : Deck) (hγ : γ ∈ Γ) (a : CrossCycleSix) :
    invariantCutSixDensity (harmonicInvariantSecondSix R p e t u v w s) (γ • a) =
      invariantCutSixDensity (harmonicInvariantSecondSix R p e t u v w s) a := by
  rcases a with ⟨ξ, ⟨⟨⟨ζ, η⟩, ρ⟩, ⟨z, σ⟩⟩⟩
  exact invariantSecondSixCoefficients_deck
    (NativeHarmonicBeltrami.coefficient R p u) (NativeHarmonicBeltrami.coefficient R p v)
    (NativeHarmonicBeltrami.coefficient R p w) (NativeHarmonicBeltrami.coefficient R p s) e t γ
    (cycle_harmonic_coefficient_deck R p hp u γ hγ)
    (cycle_harmonic_coefficient_deck R p hp v γ hγ)
    (cycle_harmonic_coefficient_deck R p hp w γ hγ)
    (cycle_harmonic_coefficient_deck R p hp s γ hγ) ζ z η ξ ρ σ

include hp in
private theorem harmonicInvariantThirdSixDensity_deck (e t : ℝ)
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (γ : Deck) (hγ : γ ∈ Γ) (a : CrossCycleSix) :
    invariantCutSixDensity (harmonicInvariantThirdSix R p e t u v w s) (γ • a) =
      invariantCutSixDensity (harmonicInvariantThirdSix R p e t u v w s) a := by
  rcases a with ⟨ξ, ⟨⟨⟨z, ρ⟩, η⟩, ⟨ζ, σ⟩⟩⟩
  exact invariantThirdSixCoefficients_deck
    (NativeHarmonicBeltrami.coefficient R p u) (NativeHarmonicBeltrami.coefficient R p v)
    (NativeHarmonicBeltrami.coefficient R p w) (NativeHarmonicBeltrami.coefficient R p s) e t γ
    (cycle_harmonic_coefficient_deck R p hp u γ hγ)
    (cycle_harmonic_coefficient_deck R p hp v γ hγ)
    (cycle_harmonic_coefficient_deck R p hp w γ hγ)
    (cycle_harmonic_coefficient_deck R p hp s γ hγ) ζ z η ξ ρ σ

/-- The two inserted coordinates used by the concrete six-cycle domain
transfer, in the respective source coordinate orders. -/
def invariantInsertedPoint (third : Bool) (a : CrossCycleSix) : ℍ :=
  if third then a.2.2.1 else a.2.1.1.1

include hF in
/-- An invariant weighted six-cycle density has equal absolute integrals
on the original coefficient cylinder and its specified inserted cylinder. -/
theorem invariantCycle_domain_exchange (third : Bool) (f : CrossCycleSix → ℂ)
    (hdeck : ∀ γ : Deck, γ ∈ Γ → ∀ a : CrossCycleSix,
      invariantCutSixDensity f (γ • a) = invariantCutSixDensity f a)
    (hf₁ : IntegrableOn f {a : CrossCycleSix | a.1 ∈ F} cycleSixArea) :
    IntegrableOn f {a : CrossCycleSix | a.1 ∈ F} cycleSixArea ∧
      IntegrableOn f {a : CrossCycleSix | invariantInsertedPoint third a ∈ F} cycleSixArea ∧
      ((∫ a in {a : CrossCycleSix | a.1 ∈ F}, f a ∂cycleSixArea) =
        ∫ a in {a : CrossCycleSix | invariantInsertedPoint third a ∈ F}, f a ∂cycleSixArea) := by
  let G := Γ.map Hyperbolic.realSLMobius
  let := P.nativeAction
  let : Countable G := Mobius.discreteMobius_countable G P.discrete
  have hmp (g : G) : MeasurePreserving (fun a : CrossCycleSix => g • a)
      cycleSixHyperbolicArea cycleSixHyperbolicArea := by
    have h := Hyperbolic.nativeIsometry_measurePreserving (P.nativeHom g)
    exact h.prod (((h.prod h).prod h).prod (h.prod h))
  let : MeasurableConstSMul G CrossCycleSix := ⟨fun g => (hmp g).measurable⟩
  let : SMulInvariantMeasure G CrossCycleSix cycleSixHyperbolicArea :=
    ⟨fun g S hS => (hmp g).measure_preimage hS.nullMeasurableSet⟩
  have hfund := hF.measureFundamentalDomain P
  have hfirst : MeasureTheory.IsFundamentalDomain G {a : CrossCycleSix | a.1 ∈ F}
      cycleSixHyperbolicArea :=
    hfund.preimage_of_equiv
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℍ)))
      Function.bijective_id (fun _ _ => rfl)
  have hsecond : MeasureTheory.IsFundamentalDomain G
      {a : CrossCycleSix | invariantInsertedPoint third a ∈ F} cycleSixHyperbolicArea := by
    have hq : QuasiMeasurePreserving (fun a : CrossCycleSix => a)
        cycleSixHyperbolicArea cycleSixHyperbolicArea := QuasiMeasurePreserving.id _
    cases third with
    | false =>
      exact hfund.preimage_of_equiv hq.snd.fst.fst.fst Function.bijective_id (fun _ _ => rfl)
    | true =>
      exact hfund.preimage_of_equiv hq.snd.snd.fst Function.bijective_id (fun _ _ => rfl)
  have hinv (g : G) (a : CrossCycleSix) :
      invariantCutSixDensity f (g • a) = invariantCutSixDensity f a := by
    obtain ⟨A, hA, hAg⟩ := Subgroup.mem_map.mp g.property
    change invariantCutSixDensity f
      (g • a.1, (((g • a.2.1.1.1, g • a.2.1.1.2), g • a.2.1.2),
        (g • a.2.2.1, g • a.2.2.2))) = _
    rw [P.nativeAction_realSL g A hAg a.1, P.nativeAction_realSL g A hAg a.2.1.1.1,
      P.nativeAction_realSL g A hAg a.2.1.1.2, P.nativeAction_realSL g A hAg a.2.1.2,
      P.nativeAction_realSL g A hAg a.2.2.1, P.nativeAction_realSL g A hAg a.2.2.2]
    exact hdeck A hA a
  have hS₁ : MeasurableSet {a : CrossCycleSix | a.1 ∈ F} :=
    hF.1.measurableSet.preimage measurable_fst
  have hpointm : Measurable (invariantInsertedPoint third) := by
    cases third with
    | false =>
      exact measurable_fst.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))
    | true => exact measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hS₂ : MeasurableSet {a : CrossCycleSix | invariantInsertedPoint third a ∈ F} :=
    hF.1.measurableSet.preimage hpointm
  have hd₁ := (invariantCutSixDensity_integrable_flat f _ hS₁).mpr hf₁
  have hd₂ := (hfirst.integrableOn_iff hsecond hinv).mp hd₁
  have hf₂ := (invariantCutSixDensity_integrable_flat f _ hS₂).mp hd₂
  refine ⟨hf₁, hf₂, ?_⟩
  have heq := hfirst.setIntegral_eq hsecond hinv
  rw [invariantCutSixDensity_integral_flat f _ hS₁,
    invariantCutSixDensity_integral_flat f _ hS₂] at heq
  exact heq

include hp hF in
/-- At both positive invariant exclusions, the second literal source term
is absolutely integrable on its original coefficient cylinder and the
inserted upper cylinder. The two genuine integrals are equal. -/
theorem harmonicInvariantSecondSix_domain_exchange
    (e t : ℝ) (he : 0 < e) (ht : 0 < t)
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    IntegrableOn (harmonicInvariantSecondSix R p e t u v w s)
        {a : ℍ × (((ℍ × ℍ) × ℍ) × (ℍ × ℍ)) | a.1 ∈ F}
        (flatArea.prod (((flatArea.prod flatArea).prod flatArea).prod
          (flatArea.prod flatArea))) ∧
      IntegrableOn (harmonicInvariantSecondSix R p e t u v w s)
        {a : ℍ × (((ℍ × ℍ) × ℍ) × (ℍ × ℍ)) | a.2.1.1.1 ∈ F}
        (flatArea.prod (((flatArea.prod flatArea).prod flatArea).prod
          (flatArea.prod flatArea))) ∧
      ((∫ a : ℍ × (((ℍ × ℍ) × ℍ) × (ℍ × ℍ)) in {a | a.1 ∈ F},
          harmonicInvariantSecondSix R p e t u v w s a
          ∂(flatArea.prod (((flatArea.prod flatArea).prod flatArea).prod
            (flatArea.prod flatArea)))) =
        ∫ a : ℍ × (((ℍ × ℍ) × ℍ) × (ℍ × ℍ)) in {a | a.2.1.1.1 ∈ F},
          harmonicInvariantSecondSix R p e t u v w s a
          ∂(flatArea.prod (((flatArea.prod flatArea).prod flatArea).prod
            (flatArea.prod flatArea)))) := by
  exact invariantCycle_domain_exchange P F hF false _
    (harmonicInvariantSecondSixDensity_deck R p hp e t u v w s)
    (harmonicInvariantSecondSix_integrable_original_region R p hp P F hF e t he ht u v w s)

include hp hF in
/-- The third literal source term has the same positive exclusions and
absolute domain exchange. In its cycle order the inserted upper point is
the fourth interior coordinate, with all four coefficient roles retained. -/
theorem harmonicInvariantThirdSix_domain_exchange
    (e t : ℝ) (he : 0 < e) (ht : 0 < t)
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    IntegrableOn (harmonicInvariantThirdSix R p e t u v w s)
        {a : ℍ × (((ℍ × ℍ) × ℍ) × (ℍ × ℍ)) | a.1 ∈ F}
        (flatArea.prod (((flatArea.prod flatArea).prod flatArea).prod
          (flatArea.prod flatArea))) ∧
      IntegrableOn (harmonicInvariantThirdSix R p e t u v w s)
        {a : ℍ × (((ℍ × ℍ) × ℍ) × (ℍ × ℍ)) | a.2.2.1 ∈ F}
        (flatArea.prod (((flatArea.prod flatArea).prod flatArea).prod
          (flatArea.prod flatArea))) ∧
      ((∫ a : ℍ × (((ℍ × ℍ) × ℍ) × (ℍ × ℍ)) in {a | a.1 ∈ F},
          harmonicInvariantThirdSix R p e t u v w s a
          ∂(flatArea.prod (((flatArea.prod flatArea).prod flatArea).prod
            (flatArea.prod flatArea)))) =
        ∫ a : ℍ × (((ℍ × ℍ) × ℍ) × (ℍ × ℍ)) in {a | a.2.2.1 ∈ F},
          harmonicInvariantThirdSix R p e t u v w s a
          ∂(flatArea.prod (((flatArea.prod flatArea).prod flatArea).prod
            (flatArea.prod flatArea)))) := by
  exact invariantCycle_domain_exchange P F hF true _
    (harmonicInvariantThirdSixDensity_deck R p hp e t u v w s)
    (harmonicInvariantThirdSix_integrable_original_region R p hp P F hF e t he ht u v w s)

end LowDimensionalTopology.Geometry.Teichmuller.WeilPetersson.SourceKernel
