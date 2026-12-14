module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicMixedFirstGrouping
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicMixedSecondOrderedPairing
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicMixedThirdOrderedPairing

/-!
# Splitting the original three completed paired densities

The three literal source terms have their original coefficients and radial
values. Separate integrability of these paired densities permits addition
of their original ordered integrals on the same coefficient cylinder.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter Topology
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation

open Surfaces LiZhongQC GammaMeasurableBeltrami WeilPetersson
open WeilPetersson.SourceKernel (cauchySquare)

private instance mixedThreePairingFlat_sigmaFinite : SigmaFinite flatArea := by
  apply SigmaFinite.of_map flatArea UpperHalfPlane.measurableEmbedding_coe.measurable.aemeasurable
  rw [map_flat_coe]
  infer_instance

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) (p : ℍ → X)

/-- The actual conjugated producer is the sum of the three completed
paired densities, retaining both principal-value positions in its second
term and both independent radial values in its third term. -/
theorem canonicalMixedKernelThreeTerms_original_conjugate_pairing_eq_add
    (φ qj qk : HolomorphicQuadraticDifferential R.toRiemannAtlas) (ξ η : ℍ) :
    conj (harmonicPlane R p qk ξ) * harmonicPlane R p qj η *
        conj (canonicalMixedKernelThreeTerms R p φ ξ η) =
      (conj (harmonicPlane R p qk ξ) *
        (harmonicPlane R p qj η * conj (canonicalMixedFirstKernelTerm R p φ ξ η)) +
          canonicalMixedSecondCompletedPairingDensity R p φ qj qk (ξ, η)) +
        canonicalMixedThirdCompletedPairingDensity R p φ qj qk (ξ, η) := by
  rw [canonicalMixedFirstKernelTerm_eq_ordinary_integral,
    canonicalMixedThirdCompletedPairingDensity_eq_original_product]
  simp only [canonicalMixedKernelThreeTerms, canonicalMixedSecondCompletedPairingDensity,
    canonicalMixedSecondOuterInput, canonicalMixedSecondInnerValue,
    harmonicPlane_eq_coefficient, cauchySquare, map_add, map_mul]
  ring

/-- Separate L1 proofs for the three original paired densities give true
total L1 and the exact sum of their original outer-then-inner integrals. -/
theorem canonicalMixedKernelThreeTerms_original_conjugate_pairing_integral_add
    (φ qj qk : HolomorphicQuadraticDifferential R.toRiemannAtlas) (F : Set ℍ)
    (hB₁ : Integrable (fun v : ℍ × ℍ => conj (harmonicPlane R p qk v.1) *
      (harmonicPlane R p qj v.2 * conj (canonicalMixedFirstKernelTerm R p φ v.1 v.2)))
        ((flatArea.restrict F).prod flatArea))
    (hB₂ : Integrable (canonicalMixedSecondCompletedPairingDensity R p φ qj qk)
      ((flatArea.restrict F).prod flatArea))
    (hB₃ : Integrable (canonicalMixedThirdCompletedPairingDensity R p φ qj qk)
      ((flatArea.restrict F).prod flatArea)) :
    Integrable (fun v : ℍ × ℍ => conj (harmonicPlane R p qk v.1) *
      harmonicPlane R p qj v.2 * conj (canonicalMixedKernelThreeTerms R p φ v.1 v.2))
        ((flatArea.restrict F).prod flatArea) ∧
      (∫ ξ : ℍ in F, ∫ η : ℍ, conj (harmonicPlane R p qk ξ) * harmonicPlane R p qj η *
        conj (canonicalMixedKernelThreeTerms R p φ ξ η) ∂flatArea ∂flatArea) =
      ((∫ ξ : ℍ in F, ∫ η : ℍ, conj (harmonicPlane R p qk ξ) *
        (harmonicPlane R p qj η * conj (canonicalMixedFirstKernelTerm R p φ ξ η))
          ∂flatArea ∂flatArea) +
        ∫ ξ : ℍ in F, ∫ η : ℍ,
          canonicalMixedSecondCompletedPairingDensity R p φ qj qk (ξ, η)
            ∂flatArea ∂flatArea) +
        ∫ ξ : ℍ in F, ∫ η : ℍ,
          canonicalMixedThirdCompletedPairingDensity R p φ qj qk (ξ, η)
            ∂flatArea ∂flatArea := by
  let ν : Measure (ℍ × ℍ) := (flatArea.restrict F).prod flatArea
  let B₀ : ℍ × ℍ → ℂ := fun v => conj (harmonicPlane R p qk v.1) *
    harmonicPlane R p qj v.2 * conj (canonicalMixedKernelThreeTerms R p φ v.1 v.2)
  let B₁ : ℍ × ℍ → ℂ := fun v => conj (harmonicPlane R p qk v.1) *
    (harmonicPlane R p qj v.2 * conj (canonicalMixedFirstKernelTerm R p φ v.1 v.2))
  let B₂ := canonicalMixedSecondCompletedPairingDensity R p φ qj qk
  let B₃ := canonicalMixedThirdCompletedPairingDensity R p φ qj qk
  have hEq (v : ℍ × ℍ) : B₀ v = (B₁ v + B₂ v) + B₃ v :=
    canonicalMixedKernelThreeTerms_original_conjugate_pairing_eq_add R p φ qj qk v.1 v.2
  have hTotal : Integrable B₀ ν :=
    ((hB₁.add hB₂).add hB₃).congr (Eventually.of_forall fun v => (hEq v).symm)
  refine ⟨hTotal, ?_⟩
  calc
    _ = ∫ v : ℍ × ℍ, B₀ v ∂ν := (integral_prod B₀ hTotal).symm
    _ = ∫ v : ℍ × ℍ, (B₁ v + B₂ v) + B₃ v ∂ν :=
      integral_congr_ae (Eventually.of_forall hEq)
    _ = (∫ v : ℍ × ℍ, B₁ v + B₂ v ∂ν) + ∫ v : ℍ × ℍ, B₃ v ∂ν :=
      integral_add (hB₁.add hB₂) hB₃
    _ = ((∫ v : ℍ × ℍ, B₁ v ∂ν) + ∫ v : ℍ × ℍ, B₂ v ∂ν) +
        ∫ v : ℍ × ℍ, B₃ v ∂ν :=
      congrArg (fun z : ℂ => z + ∫ v : ℍ × ℍ, B₃ v ∂ν) (integral_add hB₁ hB₂)
    _ = _ := congrArg₂ (fun a b : ℂ => a + b)
      (congrArg₂ (fun a b : ℂ => a + b) (integral_prod B₁ hB₁) (integral_prod B₂ hB₂))
      (integral_prod B₃ hB₃)

end LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation
