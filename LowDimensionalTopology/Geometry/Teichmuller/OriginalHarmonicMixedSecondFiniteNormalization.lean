module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicPassiveInputZero
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonInvariantSameHalfCut
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# The actual second mixed term with both exclusions retained

The two normalized Hilbert factors recover the literal four-kernel term.
Conjugation retains the original coefficient pairing and the original
nesting of the two finite integrals. No principal-value limit is taken.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter Topology
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation

open Surfaces LiZhongQC GammaMeasurableBeltrami WeilPetersson
open WeilPetersson.SourceKernel (cauchySquare)

private theorem mixed_finite_square_conj (a b : ℂ) :
    conj (cauchySquare a b) = cauchySquare (conj a) (conj b) := by
  simp only [cauchySquare, map_div₀, map_one, map_pow, map_sub]

private theorem mixed_finite_square_swap (a b : ℂ) :
    cauchySquare a b = cauchySquare b a := by
  unfold cauchySquare
  congr 1
  ring

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) (p : ℍ → X)

/-- The original pi-squared factor cancels the two normalized finite
Hilbert factors. The same-half kernels retain their independent exclusions. -/
theorem canonicalMixedSecondInput_finite_hilbert_normalization
    (φ : HolomorphicQuadraticDifferential R.toRiemannAtlas) (e t : ℝ) (ξ η : ℍ) :
    let μ := NativeHarmonicBeltrami.coefficient R p φ
    let Ht : ℍ → ℍ → ℂ := fun ρ z => -(1 / (Real.pi : ℂ)) *
      ∫ σ : ℍ, μ σ * cauchySquare σ (conj (ρ : ℂ)) *
        SourceKernel.invariantFourSameHalfKernel t σ z ∂flatArea
    (Real.pi : ℂ) ^ 2 * cauchySquare ξ (conj (η : ℂ)) *
        (-(1 / (Real.pi : ℂ)) * ∫ ρ : ℍ,
          μ ρ * conj (Ht ρ η) * SourceKernel.invariantFourSameHalfKernel e ρ ξ ∂flatArea) =
      cauchySquare ξ (conj (η : ℂ)) * ∫ ρ : ℍ,
        μ ρ * SourceKernel.invariantFourSameHalfKernel e ρ ξ *
          (∫ σ : ℍ, conj (μ σ) * cauchySquare (conj (σ : ℂ)) ρ *
            conj (SourceKernel.invariantFourSameHalfKernel t σ η) ∂flatArea) ∂flatArea := by
  let μ := NativeHarmonicBeltrami.coefficient R p φ
  let Ht : ℍ → ℍ → ℂ := fun ρ z => -(1 / (Real.pi : ℂ)) *
    ∫ σ : ℍ, μ σ * cauchySquare σ (conj (ρ : ℂ)) *
      SourceKernel.invariantFourSameHalfKernel t σ z ∂flatArea
  let I : ℍ → ℂ := fun ρ => ∫ σ : ℍ,
    conj (μ σ) * cauchySquare (conj (σ : ℂ)) ρ *
      conj (SourceKernel.invariantFourSameHalfKernel t σ η) ∂flatArea
  have hInner (ρ : ℍ) : conj (Ht ρ η) = -(1 / (Real.pi : ℂ)) * I ρ := by
    simp only [Ht, I, map_mul, map_neg, map_div₀, map_one, Complex.conj_ofReal,
      ← integral_conj, mixed_finite_square_conj, Complex.conj_conj]
  have hOuter :
      (∫ ρ : ℍ, μ ρ * conj (Ht ρ η) *
        SourceKernel.invariantFourSameHalfKernel e ρ ξ ∂flatArea) =
      -(1 / (Real.pi : ℂ)) * ∫ ρ : ℍ,
        μ ρ * SourceKernel.invariantFourSameHalfKernel e ρ ξ * I ρ ∂flatArea := by
    calc
      _ = ∫ ρ : ℍ, -(1 / (Real.pi : ℂ)) *
          (μ ρ * SourceKernel.invariantFourSameHalfKernel e ρ ξ * I ρ) ∂flatArea := by
        exact integral_congr_ae (Eventually.of_forall fun ρ => by
          change μ ρ * conj (Ht ρ η) * SourceKernel.invariantFourSameHalfKernel e ρ ξ = _
          rw [hInner ρ]
          ring)
      _ = _ := integral_const_mul _ _
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  change (Real.pi : ℂ) ^ 2 * cauchySquare ξ (conj (η : ℂ)) *
      (-(1 / (Real.pi : ℂ)) * _) = _
  rw [hOuter]
  dsimp only [I]
  field_simp [hπ]
  ring

/-- Conjugating the finite second mixed term retains the original test
coefficients. The first integral is still the original outer Hilbert
integral, now named sigma. Rewriting it in the opposite nesting requires
the separate positive-exclusion integrability argument. -/
theorem canonicalMixedSecondInput_finite_conjugate_pairing_eq
    (φ qj qk : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (e t : ℝ) (ξ η : ℍ) :
    let μ := NativeHarmonicBeltrami.coefficient R p φ
    let Ht : ℍ → ℍ → ℂ := fun ρ z => -(1 / (Real.pi : ℂ)) *
      ∫ σ : ℍ, μ σ * cauchySquare σ (conj (ρ : ℂ)) *
        SourceKernel.invariantFourSameHalfKernel t σ z ∂flatArea
    conj (harmonicPlane R p qk ξ) * harmonicPlane R p qj η *
        conj ((Real.pi : ℂ) ^ 2 * cauchySquare ξ (conj (η : ℂ)) *
          (-(1 / (Real.pi : ℂ)) * ∫ ρ : ℍ,
            μ ρ * conj (Ht ρ η) * SourceKernel.invariantFourSameHalfKernel e ρ ξ ∂flatArea)) =
      harmonicPlane R p qj η * conj (harmonicPlane R p qk ξ) *
        cauchySquare η (conj (ξ : ℂ)) *
          ∫ σ : ℍ, conj (μ σ) * conj (SourceKernel.invariantFourSameHalfKernel e σ ξ) *
            (∫ ρ : ℍ, μ ρ * cauchySquare (conj (σ : ℂ)) ρ *
              SourceKernel.invariantFourSameHalfKernel t ρ η ∂flatArea) ∂flatArea := by
  dsimp only
  have hcross : conj (cauchySquare ξ (conj (η : ℂ))) =
      cauchySquare η (conj (ξ : ℂ)) := by
    rw [mixed_finite_square_conj, Complex.conj_conj, mixed_finite_square_swap]
  have hinner (σ ρ : ℍ) : conj (cauchySquare (conj (ρ : ℂ)) σ) =
      cauchySquare (conj (σ : ℂ)) ρ := by
    rw [mixed_finite_square_conj, Complex.conj_conj, mixed_finite_square_swap]
  rw [canonicalMixedSecondInput_finite_hilbert_normalization R p φ e t ξ η]
  simp only [map_mul, ← integral_conj, hcross, hinner, Complex.conj_conj]
  ring

end LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation
