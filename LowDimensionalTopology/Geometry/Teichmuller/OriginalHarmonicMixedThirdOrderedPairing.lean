module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicMixedThirdRawPairing

/-!
# The original third pairing with its fixed-order raw limit

The completed density is the actual third term in the coefficient producer.
Its genuine product integrability permits the original iterated integral.
The finite C3 raw integrals converge first in the inner cutoff, then in the
outer cutoff, to that same completed density.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set Filter MeasureTheory Topology
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation

open Surfaces GammaMeasurableBeltrami LiZhongQC WeilPetersson
open WeilPetersson.SourceKernel

private instance thirdOrderedFlat_sigmaFinite : SigmaFinite flatArea := by
  apply SigmaFinite.of_map flatArea UpperHalfPlane.measurableEmbedding_coe.measurable.aemeasurable
  rw [map_flat_coe]
  infer_instance

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) (p : ℍ → X)

/-- The completed density is exactly the conjugated product of the two
independent radial values in the original coefficient producer. -/
theorem canonicalMixedThirdCompletedPairingDensity_eq_original_product
    (φ qj qk : HolomorphicQuadraticDifferential R.toRiemannAtlas) (ξ η : ℍ) :
    canonicalMixedThirdCompletedPairingDensity R p φ qj qk (ξ, η) =
      conj (harmonicPlane R p qk ξ) * harmonicPlane R p qj η *
        conj ((-(Real.pi : ℂ) * hilbertHSmooth
          (canonicalPassiveWeightedKernelInput R p φ η 0) ξ) *
            (-(Real.pi : ℂ) * conj (hilbertHSmooth
              (canonicalPassiveWeightedKernelInput R p φ ξ 0) η))) := by
  simp only [canonicalMixedThirdCompletedPairingDensity, canonicalMixedThirdHilbert,
    canonicalPassiveWeightedKernelInput_zero, map_mul, map_neg, Complex.conj_ofReal,
    Complex.conj_conj]
  ring

/-- The actual original independent-Hilbert third pairing is integrable.
The inner-cut C3 raw integral converges at each fixed positive outer cut;
the resulting outer-cut integral then converges to the completed original
pairing on the same fundamental region. -/
theorem canonicalMixedThird_original_conjugate_pairing_ordered_integral
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (φ qj qk : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F) :
    Integrable (canonicalMixedThirdCompletedPairingDensity R p φ qj qk)
        ((flatArea.restrict F).prod flatArea) ∧
      (∀ e : ℝ, 0 < e →
        Integrable (canonicalMixedThirdOuterPairingDensity R p φ qj qk e)
          ((flatArea.restrict F).prod flatArea) ∧
        Tendsto (fun t : ℝ =>
          ∫ a : (ℍ × ℍ) × (ℍ × ℍ) in {a | a.1.2 ∈ F},
            harmonicInvariantRawBFour R p t e qj qk φ φ true a
              ∂((flatArea.prod flatArea).prod (flatArea.prod flatArea)))
          (𝓝[>] 0) (𝓝 (∫ ξ : ℍ in F, ∫ η : ℍ,
            canonicalMixedThirdOuterPairingDensity R p φ qj qk e (ξ, η)
              ∂flatArea ∂flatArea))) ∧
      Tendsto (fun e : ℝ => ∫ ξ : ℍ in F, ∫ η : ℍ,
        canonicalMixedThirdOuterPairingDensity R p φ qj qk e (ξ, η) ∂flatArea ∂flatArea)
        (𝓝[>] 0) (𝓝 (∫ ξ : ℍ in F, ∫ η : ℍ,
          canonicalMixedThirdCompletedPairingDensity R p φ qj qk (ξ, η) ∂flatArea ∂flatArea)) := by
  obtain ⟨hcompleted, hfirst, hsecond⟩ := canonicalMixedThirdPairing_ordered_integral
    R p hp φ qj qk P F hF
  refine ⟨hcompleted, ?_, ?_⟩
  · intro e he
    refine ⟨(hfirst e he).1, ?_⟩
    have hEq : (fun t : ℝ =>
        ∫ a : (ℍ × ℍ) × (ℍ × ℍ) in {a | a.1.2 ∈ F},
          harmonicInvariantRawBFour R p t e qj qk φ φ true a
            ∂((flatArea.prod flatArea).prod (flatArea.prod flatArea))) =ᶠ[𝓝[>] 0]
        (fun t : ℝ => ∫ v : ℍ × ℍ,
          canonicalMixedThirdFinitePairingDensity R p φ qj qk e t v
            ∂((flatArea.restrict F).prod flatArea)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hraw := canonicalMixedThirdPairing_finite_raw_integral R p hp φ qj qk P F hF e t he ht
      exact hraw.2.symm.trans (integral_prod _ hraw.1).symm
    rw [← integral_prod _ (hfirst e he).1]
    exact (tendsto_congr' hEq).2 (hfirst e he).2.2
  · have hEq : (fun e : ℝ => ∫ ξ : ℍ in F, ∫ η : ℍ,
        canonicalMixedThirdOuterPairingDensity R p φ qj qk e (ξ, η) ∂flatArea ∂flatArea)
        =ᶠ[𝓝[>] 0] (fun e : ℝ => ∫ v : ℍ × ℍ,
          canonicalMixedThirdOuterPairingDensity R p φ qj qk e v
            ∂((flatArea.restrict F).prod flatArea)) := by
      filter_upwards [self_mem_nhdsWithin] with e he
      exact (integral_prod _ (hfirst e he).1).symm
    rw [← integral_prod _ hcompleted]
    exact (tendsto_congr' hEq).2 hsecond

end LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation
