module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicMixedKernelSource
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicPassiveInputZero

/-!
# The source inputs in the actual three-term producer

The passive input at zero is the original literal harmonic input. Rewriting
this equality retains both spatial variables, both radial orders, and every
ordinary integral in the actual three-term expression.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation

open Surfaces GammaMeasurableBeltrami LiZhongQC WeilPetersson

universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X) (p : ℍ → X)

/-- The actual raw producer expressed with the literal source inner inputs.
The lower inner Hilbert value remains inside the upper outer Hilbert value
in the second term. The third term remains a product of two radial values. -/
theorem canonicalMixedKernelThreeTerms_source_inputs
    (φ : HolomorphicQuadraticDifferential R.toRiemannAtlas) (η ξ : ℍ) :
    let μ := NativeHarmonicBeltrami.coefficient R p φ
    let k : ℂ := 1 / ((η : ℂ) - conj (ξ : ℂ)) ^ 2
    let H : ℍ → ℍ → ℂ := fun a b => hilbertHSmooth (SourceKernel.innerInput μ a) b
    let J := SourceKernel.upperExtension (fun ρ : ℍ => μ ρ * conj (H ρ ξ))
    let D := ∫ ρ : ℍ, μ ρ / ((ρ : ℂ) - conj (ξ : ℂ)) ^ 2 *
      ∫ σ : ℍ, conj (μ σ) /
        ((conj (σ : ℂ) - η) ^ 2 * (conj (σ : ℂ) - ρ) ^ 2) ∂flatArea ∂flatArea
    canonicalMixedKernelThreeTerms R p φ η ξ =
      k * D + (Real.pi : ℂ) ^ 2 * k * hilbertHSmooth J η +
        (-(Real.pi : ℂ) * H ξ η) * (-(Real.pi : ℂ) * conj (H η ξ)) := by
  simp only [canonicalMixedKernelThreeTerms, canonicalPassiveWeightedKernelInput_zero,
    harmonicPlane_eq_coefficient]

end LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation
