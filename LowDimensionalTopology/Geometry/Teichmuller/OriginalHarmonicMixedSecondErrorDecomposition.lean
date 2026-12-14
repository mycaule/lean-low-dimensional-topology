module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicMixedSecondInnerCut
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicMixedSecondOriginalPairing

/-!
# Recombining the two actual second mixed cutoff errors

The finite second mixed density differs from the completed density by its
fixed-outer inner error plus its outer error. Only these differences are
asserted to be integrable.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter Topology
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation

open Surfaces LiZhongQC GammaMeasurableBeltrami WeilPetersson
open WeilPetersson.SourceKernel (cauchySquare)

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) (p : ℍ → X)

/-- The actual reflected inner value with its original radial convention. -/
def canonicalMixedSecondInnerValue
    (φ : HolomorphicQuadraticDifferential R.toRiemannAtlas) (ρ η : ℍ) : ℂ :=
  hilbertHSmooth (canonicalPassiveWeightedKernelInput R p φ ρ 0) η

/-- The actual reflected inner value with a positive invariant exclusion. -/
def canonicalMixedSecondInnerCutValue
    (φ : HolomorphicQuadraticDifferential R.toRiemannAtlas) (t : ℝ) (ρ η : ℍ) : ℂ :=
  -(1 / (Real.pi : ℂ)) * ∫ σ : ℍ,
    NativeHarmonicBeltrami.coefficient R p φ σ * cauchySquare σ (conj (ρ : ℂ)) *
      SourceKernel.invariantFourSameHalfKernel t σ η ∂flatArea

/-- The actual outer input retaining the reflected inner radial value. -/
def canonicalMixedSecondOuterInput
    (φ : HolomorphicQuadraticDifferential R.toRiemannAtlas) (η : ℍ) : ℂ → ℂ :=
  SourceKernel.upperExtension (fun ρ : ℍ => NativeHarmonicBeltrami.coefficient R p φ ρ *
    conj (canonicalMixedSecondInnerValue R p φ ρ η))

/-- The reflected inner error under its fixed outer exclusion. -/
def canonicalMixedSecondCutInnerDifference
    (φ : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (e t : ℝ) (v : ℍ × ℍ) (ρ : ℍ) : ℂ :=
  NativeHarmonicBeltrami.coefficient R p φ ρ *
    conj (canonicalMixedSecondInnerCutValue R p φ t ρ v.2 -
      canonicalMixedSecondInnerValue R p φ ρ v.2) *
        SourceKernel.invariantFourSameHalfKernel e ρ v.1

/-- The original coefficient pairing of the reflected inner difference. -/
def canonicalMixedSecondPairingInnerError
    (φ qj qk : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (e t : ℝ) (v : ℍ × ℍ) : ℂ :=
  conj (harmonicPlane R p qk v.1) * harmonicPlane R p qj v.2 *
    conj (-(Real.pi : ℂ) * cauchySquare v.1 (conj (v.2 : ℂ)) *
      ∫ ρ : ℍ, canonicalMixedSecondCutInnerDifference R p φ e t v ρ ∂flatArea)

/-- The original coefficient pairing of the outer invariant-to-radial error. -/
def canonicalMixedSecondPairingOuterError
    (φ qj qk : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (e : ℝ) (v : ℍ × ℍ) : ℂ :=
  conj (harmonicPlane R p qk v.1) * harmonicPlane R p qj v.2 *
    conj ((Real.pi : ℂ) ^ 2 * cauchySquare v.1 (conj (v.2 : ℂ)) *
      ((-(1 / (Real.pi : ℂ)) * ∫ ρ : ℂ in SourceKernel.actualInvariantExterior v.1 e,
        canonicalMixedSecondOuterInput R p φ v.2 ρ / (ρ - v.1) ^ 2) -
        hilbertHSmooth (canonicalMixedSecondOuterInput R p φ v.2) v.1))

/-- The finite actual second mixed pairing minus its completed value. -/
def canonicalMixedSecondPairingDifference
    (φ qj qk : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (e t : ℝ) (v : ℍ × ℍ) : ℂ :=
  conj (harmonicPlane R p qk v.1) * harmonicPlane R p qj v.2 *
    conj ((Real.pi : ℂ) ^ 2 * cauchySquare v.1 (conj (v.2 : ℂ)) *
      ((-(1 / (Real.pi : ℂ)) * ∫ ρ : ℍ,
        NativeHarmonicBeltrami.coefficient R p φ ρ *
          conj (canonicalMixedSecondInnerCutValue R p φ t ρ v.2) *
            SourceKernel.invariantFourSameHalfKernel e ρ v.1 ∂flatArea) -
        hilbertHSmooth (canonicalMixedSecondOuterInput R p φ v.2) v.1))

private theorem mixed_second_outer_integral_upper
    (φ : HolomorphicQuadraticDifferential R.toRiemannAtlas) (e : ℝ) (he : 0 < e) (ξ η : ℍ) :
    let J := canonicalMixedSecondOuterInput R p φ η
    let B : ℍ → ℂ := fun ρ => NativeHarmonicBeltrami.coefficient R p φ ρ *
      conj (canonicalMixedSecondInnerValue R p φ ρ η) *
        SourceKernel.invariantFourSameHalfKernel e ρ ξ
    (∫ ρ : ℂ in SourceKernel.actualInvariantExterior ξ e, J ρ / (ρ - ξ) ^ 2) =
        (∫ ρ : ℍ, B ρ ∂flatArea) ∧
      (IntegrableOn (fun ρ : ℂ => J ρ / (ρ - ξ) ^ 2)
        (SourceKernel.actualInvariantExterior ξ e) → Integrable B flatArea) := by
  let J := canonicalMixedSecondOuterInput R p φ η
  let B : ℍ → ℂ := fun ρ => NativeHarmonicBeltrami.coefficient R p φ ρ *
    conj (canonicalMixedSecondInnerValue R p φ ρ η) *
      SourceKernel.invariantFourSameHalfKernel e ρ ξ
  let D := SourceKernel.actualInvariantExterior ξ e
  let G : ℂ → ℂ := D.indicator (fun ρ => J ρ / (ρ - ξ) ^ 2)
  have hD : MeasurableSet D := measurableSet_lt (by fun_prop) (by fun_prop)
  have hzero : upperHalf.indicator G = G := by
    funext ρ
    by_cases hρ : ρ ∈ upperHalf
    · exact indicator_of_mem hρ G
    · rw [indicator_of_notMem hρ]
      by_cases hρD : ρ ∈ D
      · simp only [G, indicator_of_mem hρD, J, canonicalMixedSecondOuterInput,
          SourceKernel.upperExtension, dite_eq_right (show ¬0 < ρ.im from hρ), zero_div]
      · simp only [G, indicator_of_notMem hρD]
  have hflat (ρ : ℍ) : G ρ = B ρ := by
    dsimp only [G, B]
    rw [SourceKernel.invariantFourSameHalfKernel_original_exclusion e he]
    by_cases hρ : e * ‖(ρ : ℂ) - conj (ξ : ℂ)‖ < ‖(ρ : ℂ) - ξ‖
    · have hρD : (ρ : ℂ) ∈ D := hρ
      rw [indicator_of_mem hρD, ite_eq_left hρ]
      simp only [J, canonicalMixedSecondOuterInput,
        SourceKernel.upperExtension, dite_eq_left (show 0 < (ρ : ℂ).im from ρ.im_pos),
        cauchySquare, div_eq_mul_inv, one_mul]
    · have hρD : (ρ : ℂ) ∉ D := hρ
      rw [indicator_of_notMem hρD, ite_eq_right hρ, mul_zero]
  refine ⟨?_, ?_⟩
  · calc
      _ = ∫ ρ : ℂ, G ρ := (integral_indicator hD).symm
      _ = ∫ ρ : ℂ in upperHalf, G ρ := by
        rw [← integral_indicator isOpen_upperHalf.measurableSet, hzero]
      _ = ∫ ρ : ℍ, G ρ ∂flatArea := by
        rw [← map_flat_coe]
        exact UpperHalfPlane.measurableEmbedding_coe.integral_map (μ := flatArea) G
      _ = _ := integral_congr_ae (Eventually.of_forall hflat)
  · intro hi
    have hGi : Integrable G volume := (integrable_indicator_iff hD).2 hi
    have hmp : MeasurePreserving UpperHalfPlane.coe flatArea
        ((volume : Measure ℂ).restrict upperHalf) :=
      ⟨UpperHalfPlane.measurableEmbedding_coe.measurable, map_flat_coe⟩
    have hGr : Integrable G ((volume : Measure ℂ).restrict upperHalf) :=
      hGi.mono_measure Measure.restrict_le_self
    exact (hmp.integrable_comp_of_integrable hGr).congr
      (Eventually.of_forall hflat)

variable {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)

include hp in
/-- Splitting the actual finite-to-completed difference into its two
integrable errors keeps the original inner value inside the outer input. -/
theorem canonicalMixedSecondPairingDifference_eq_errors
    (hcomm : LowDimensionalTopology.Unproved.Quasiconformal.ConformalCauchyCommutatorDifferentiation)
    (φ qj qk : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (e t : ℝ) (he : 0 < e) (he16 : e < 1 / 16) (v : ℍ × ℍ)
    (hi : Integrable (canonicalMixedSecondCutInnerDifference R p φ e t v) flatArea) :
    canonicalMixedSecondPairingDifference R p φ qj qk e t v =
      canonicalMixedSecondPairingInnerError R p φ qj qk e t v +
        canonicalMixedSecondPairingOuterError R p φ qj qk e v := by
  let μ := NativeHarmonicBeltrami.coefficient R p φ
  let J := canonicalMixedSecondOuterInput R p φ v.2
  let B : ℍ → ℂ := fun ρ => μ ρ * conj (canonicalMixedSecondInnerValue R p φ ρ v.2) *
    SourceKernel.invariantFourSameHalfKernel e ρ v.1
  let F : ℍ → ℂ := fun ρ => μ ρ * conj (canonicalMixedSecondInnerCutValue R p φ t ρ v.2) *
    SourceKernel.invariantFourSameHalfKernel e ρ v.1
  have hpv : SourceKernel.PrincipalValueExists J v.1 := by
    simpa only [J, canonicalMixedSecondOuterInput, canonicalMixedSecondInnerValue,
      harmonicPlane_eq_coefficient] using
      (canonicalBiparameterKernel_mixed_ordered_principal_values_of_commutator
        R p hcomm hp φ v.2).2.2.1 v.1
  let rm : ℝ := 2 * e * v.1.im / (1 + e)
  have hrm : 0 < rm := by dsimp only [rm]; positivity
  have hPlane : IntegrableOn (fun ρ : ℂ => J ρ / (ρ - v.1) ^ 2)
      (SourceKernel.actualInvariantExterior v.1 e) :=
    (hpv.1 rm hrm).mono_set
      (SourceKernel.actualInvariantExterior_between v.1 he (he16.trans (by norm_num))).2
  have hupper := mixed_second_outer_integral_upper R p φ e he v.1 v.2
  have hB : Integrable B flatArea := hupper.2 hPlane
  have hSum : (∫ ρ : ℍ, F ρ ∂flatArea) =
      (∫ ρ : ℍ, canonicalMixedSecondCutInnerDifference R p φ e t v ρ ∂flatArea) +
        (∫ ρ : ℍ, B ρ ∂flatArea) := by
    calc
      _ = ∫ ρ : ℍ, canonicalMixedSecondCutInnerDifference R p φ e t v ρ + B ρ ∂flatArea := by
        exact integral_congr_ae (Eventually.of_forall fun ρ => by
          dsimp only [μ, F, B, canonicalMixedSecondCutInnerDifference]
          simp only [map_sub]
          ring)
      _ = _ := integral_add hi hB
  change _ = _ + _
  dsimp only [canonicalMixedSecondPairingDifference, canonicalMixedSecondPairingInnerError,
    canonicalMixedSecondPairingOuterError]
  rw [hupper.1, hSum]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [map_add, map_sub, map_mul, map_neg, map_div₀, map_pow, map_one, Complex.conj_ofReal]
  field_simp [hπ]
  ring

include hp in
/-- The L1 mass of the actual finite second mixed error is bounded by the
inner exclusion divided by the square of the fixed outer exclusion, plus
the outer exclusion. The completed summand is not assumed integrable. -/
theorem canonicalMixedSecondPairingDifference_l1_bound
    (hcomm : LowDimensionalTopology.Unproved.Quasiconformal.ConformalCauchyCommutatorDifferentiation)
    (φ qj qk : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F) :
    ∃ Ci Co : ℝ, 0 ≤ Ci ∧ 0 ≤ Co ∧
      ∀ e : ℝ, 0 < e → e < 1 / 16 → ∀ t : ℝ, 0 < t → t < 1 / 16 →
        Integrable (canonicalMixedSecondPairingDifference R p φ qj qk e t)
          ((flatArea.restrict F).prod flatArea) ∧
        (∫ v : ℍ × ℍ, ‖canonicalMixedSecondPairingDifference R p φ qj qk e t v‖
          ∂((flatArea.restrict F).prod flatArea)) ≤ Ci / e ^ 2 * t + Co * e := by
  obtain ⟨Ci, hCi, hInner⟩ :=
    canonicalMixedSecondInput_fixed_outer_inner_cut_error_tendsto R p hp φ qj qk P F hF
  obtain ⟨Co, hCo, hOuter⟩ :=
    canonicalMixedSecondInput_original_conjugate_pairing_error_l1_bound R p hp hcomm φ qj qk P F hF
  refine ⟨Ci, Co, hCi, hCo, ?_⟩
  intro e he he16 t ht ht16
  obtain ⟨hSections, hI, _, hImass⟩ := (hInner e he).1 t ht ht16
  have hO : Integrable (canonicalMixedSecondPairingOuterError R p φ qj qk e)
      ((flatArea.restrict F).prod flatArea) := by
    unfold canonicalMixedSecondPairingOuterError canonicalMixedSecondOuterInput
      canonicalMixedSecondInnerValue
    simpa only [harmonicPlane_eq_coefficient] using (hOuter e he he16).1
  have hOmass : (∫ v : ℍ × ℍ, ‖canonicalMixedSecondPairingOuterError R p φ qj qk e v‖
      ∂((flatArea.restrict F).prod flatArea)) ≤ Co * e := by
    simpa only [canonicalMixedSecondPairingOuterError, canonicalMixedSecondOuterInput,
      canonicalMixedSecondInnerValue, harmonicPlane_eq_coefficient] using (hOuter e he he16).2
  have hEq (v : ℍ × ℍ) :=
    canonicalMixedSecondPairingDifference_eq_errors R p hp hcomm φ qj qk e t he he16 v (hSections v)
  have hD : Integrable (canonicalMixedSecondPairingDifference R p φ qj qk e t)
      ((flatArea.restrict F).prod flatArea) :=
    (hI.add hO).congr (Eventually.of_forall fun v => (hEq v).symm)
  refine ⟨hD, ?_⟩
  calc
    _ ≤ ∫ v : ℍ × ℍ,
        ‖canonicalMixedSecondPairingInnerError R p φ qj qk e t v‖ +
          ‖canonicalMixedSecondPairingOuterError R p φ qj qk e v‖
            ∂((flatArea.restrict F).prod flatArea) := by
      apply integral_mono_ae hD.norm (hI.norm.add hO.norm)
      exact Eventually.of_forall fun v => by
        change ‖canonicalMixedSecondPairingDifference R p φ qj qk e t v‖ ≤
          ‖canonicalMixedSecondPairingInnerError R p φ qj qk e t v‖ +
            ‖canonicalMixedSecondPairingOuterError R p φ qj qk e v‖
        rw [hEq v]
        exact norm_add_le _ _
    _ = (∫ v : ℍ × ℍ, ‖canonicalMixedSecondPairingInnerError R p φ qj qk e t v‖
          ∂((flatArea.restrict F).prod flatArea)) +
        (∫ v : ℍ × ℍ, ‖canonicalMixedSecondPairingOuterError R p φ qj qk e v‖
          ∂((flatArea.restrict F).prod flatArea)) := integral_add hI.norm hO.norm
    _ ≤ _ := add_le_add hImass hOmass

end LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation
