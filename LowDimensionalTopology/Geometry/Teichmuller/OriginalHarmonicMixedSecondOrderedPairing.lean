module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicMixedSecondFiniteRawPairing
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicMixedSecondErrorDecomposition

/-!
# The original ordered second mixed pairing

The finite pairing is absolute. Subtracting its integrable error at one
fixed positive pair of exclusions establishes integrability of the completed
pairing. The two error limits then recover it in the original inner-before-
outer order.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter Topology
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation

open Surfaces LiZhongQC GammaMeasurableBeltrami WeilPetersson
open WeilPetersson.SourceKernel (cauchySquare)

private instance mixedOrderedFlat_sigmaFinite : SigmaFinite flatArea := by
  apply SigmaFinite.of_map flatArea UpperHalfPlane.measurableEmbedding_coe.measurable.aemeasurable
  rw [map_flat_coe]
  infer_instance

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) (p : ℍ → X)

/-- The completed second mixed density with the original coefficient pairing. -/
def canonicalMixedSecondCompletedPairingDensity
    (φ qj qk : HolomorphicQuadraticDifferential R.toRiemannAtlas) (v : ℍ × ℍ) : ℂ :=
  conj (harmonicPlane R p qk v.1) * harmonicPlane R p qj v.2 *
    conj ((Real.pi : ℂ) ^ 2 * cauchySquare v.1 (conj (v.2 : ℂ)) *
      hilbertHSmooth (canonicalMixedSecondOuterInput R p φ v.2) v.1)

/-- The second mixed density with its outer invariant exclusion retained. -/
def canonicalMixedSecondInvariantPairingDensity
    (φ qj qk : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (e : ℝ) (v : ℍ × ℍ) : ℂ :=
  conj (harmonicPlane R p qk v.1) * harmonicPlane R p qj v.2 *
    conj ((Real.pi : ℂ) ^ 2 * cauchySquare v.1 (conj (v.2 : ℂ)) *
      (-(1 / (Real.pi : ℂ)) * ∫ ρ : ℂ in SourceKernel.actualInvariantExterior v.1 e,
        canonicalMixedSecondOuterInput R p φ v.2 ρ / (ρ - v.1) ^ 2))

/-- The original finite second mixed density at its two independent cuts. -/
def canonicalMixedSecondFinitePairingDensity
    (φ qj qk : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (e t : ℝ) (v : ℍ × ℍ) : ℂ :=
  conj (harmonicPlane R p qk v.1) * harmonicPlane R p qj v.2 *
    conj ((Real.pi : ℂ) ^ 2 * cauchySquare v.1 (conj (v.2 : ℂ)) *
      (-(1 / (Real.pi : ℂ)) * ∫ ρ : ℍ,
        NativeHarmonicBeltrami.coefficient R p φ ρ *
          conj (canonicalMixedSecondInnerCutValue R p φ t ρ v.2) *
            SourceKernel.invariantFourSameHalfKernel e ρ v.1 ∂flatArea))

private theorem mixed_second_finite_sub_completed
    (φ qj qk : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (e t : ℝ) (v : ℍ × ℍ) :
    canonicalMixedSecondFinitePairingDensity R p φ qj qk e t v -
        canonicalMixedSecondCompletedPairingDensity R p φ qj qk v =
      canonicalMixedSecondPairingDifference R p φ qj qk e t v := by
  simp only [canonicalMixedSecondFinitePairingDensity, canonicalMixedSecondCompletedPairingDensity,
    canonicalMixedSecondPairingDifference, map_sub, map_mul]
  ring

private theorem mixed_second_invariant_sub_completed
    (φ qj qk : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (e : ℝ) (v : ℍ × ℍ) :
    canonicalMixedSecondInvariantPairingDensity R p φ qj qk e v -
        canonicalMixedSecondCompletedPairingDensity R p φ qj qk v =
      canonicalMixedSecondPairingOuterError R p φ qj qk e v := by
  simp only [canonicalMixedSecondInvariantPairingDensity, canonicalMixedSecondCompletedPairingDensity,
    canonicalMixedSecondPairingOuterError, map_sub, map_mul]
  ring

variable {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)

include hp in
/-- The completed original B2 pairing is integrable. The original positive-
cut raw integral first converges as its inner upper cut is removed at fixed
outer lower cut, then converges to this completed pairing as the outer cut
is removed. Its integrability follows from a finite integral and a proved
integrable difference, independently of the three-term sum. -/
theorem canonicalMixedSecondInput_original_conjugate_pairing_ordered_integral
    (hcomm : LowDimensionalTopology.Unproved.Quasiconformal.ConformalCauchyCommutatorDifferentiation)
    (φ qj qk : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F) :
    let paired := canonicalMixedSecondCompletedPairingDensity R p φ qj qk
    let invariant := canonicalMixedSecondInvariantPairingDensity R p φ qj qk
    let raw : ℝ → ℝ → ℂ := fun e t =>
      ∫ a : (ℍ × ℍ) × (ℍ × ℍ) in {a | a.1.2 ∈ F},
        SourceKernel.harmonicInvariantRawBFour R p t e qj qk φ φ false a
          ∂((flatArea.prod flatArea).prod (flatArea.prod flatArea))
    Integrable paired ((flatArea.restrict F).prod flatArea) ∧
      (∀ e : ℝ, 0 < e → e < 1 / 16 →
        Integrable (invariant e) ((flatArea.restrict F).prod flatArea) ∧
          Tendsto (raw e) (𝓝[>] (0 : ℝ))
            (𝓝 (∫ ξ : ℍ in F, ∫ η : ℍ, invariant e (ξ, η) ∂flatArea ∂flatArea))) ∧
      Tendsto (fun e : ℝ => ∫ ξ : ℍ in F,
        ∫ η : ℍ, invariant e (ξ, η) ∂flatArea ∂flatArea)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ ξ : ℍ in F, ∫ η : ℍ, paired (ξ, η) ∂flatArea ∂flatArea)) := by
  let ν : Measure (ℍ × ℍ) := (flatArea.restrict F).prod flatArea
  let paired := canonicalMixedSecondCompletedPairingDensity R p φ qj qk
  let invariant := canonicalMixedSecondInvariantPairingDensity R p φ qj qk
  let finite := canonicalMixedSecondFinitePairingDensity R p φ qj qk
  let inner := canonicalMixedSecondPairingInnerError R p φ qj qk
  let outer := canonicalMixedSecondPairingOuterError R p φ qj qk
  let raw : ℝ → ℝ → ℂ := fun e t =>
    ∫ a : (ℍ × ℍ) × (ℍ × ℍ) in {a | a.1.2 ∈ F},
      SourceKernel.harmonicInvariantRawBFour R p t e qj qk φ φ false a
        ∂((flatArea.prod flatArea).prod (flatArea.prod flatArea))
  have hFinite (e t : ℝ) (he : 0 < e) (ht : 0 < t) :
      Integrable (finite e t) ν ∧
        (∫ ξ : ℍ in F, ∫ η : ℍ, finite e t (ξ, η) ∂flatArea ∂flatArea) = raw e t := by
    dsimp only [finite, ν, raw]
    unfold canonicalMixedSecondFinitePairingDensity canonicalMixedSecondInnerCutValue
    exact canonicalMixedSecondInput_finite_original_raw_pairing R p hp φ qj qk P F hF e t he ht
  obtain ⟨_, _, _, _, hDifference⟩ :=
    canonicalMixedSecondPairingDifference_l1_bound R p hp hcomm φ qj qk P F hF
  have hRef : (0 : ℝ) < 1 / 32 := by norm_num
  have hRef16 : (1 / 32 : ℝ) < 1 / 16 := by norm_num
  have hCompleted : Integrable paired ν := by
    have hf := (hFinite (1 / 32) (1 / 32) hRef hRef).1
    have hd := (hDifference (1 / 32) hRef hRef16 (1 / 32) hRef hRef16).1
    refine (hf.sub hd).congr (Eventually.of_forall fun v => ?_)
    change finite (1 / 32) (1 / 32) v -
      canonicalMixedSecondPairingDifference R p φ qj qk (1 / 32) (1 / 32) v = paired v
    rw [← mixed_second_finite_sub_completed R p φ qj qk (1 / 32) (1 / 32) v]
    ring
  obtain ⟨_, _, hInner⟩ :=
    canonicalMixedSecondInput_fixed_outer_inner_cut_error_tendsto R p hp φ qj qk P F hF
  obtain ⟨_, _, hOuter, hOuterLimit⟩ :=
    canonicalMixedSecondInput_original_conjugate_pairing_error_tendsto R p hp hcomm φ qj qk P F hF
  have hOuterI (e : ℝ) (he : 0 < e) (he16 : e < 1 / 16) : Integrable (outer e) ν := by
    dsimp only [outer]
    unfold canonicalMixedSecondPairingOuterError canonicalMixedSecondOuterInput
      canonicalMixedSecondInnerValue
    simpa only [harmonicPlane_eq_coefficient] using (hOuter e he he16).1
  have hOuterL : Tendsto (fun e : ℝ => ∫ ξ : ℍ in F,
      ∫ η : ℍ, outer e (ξ, η) ∂flatArea ∂flatArea)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa only [outer, canonicalMixedSecondPairingOuterError, canonicalMixedSecondOuterInput,
      canonicalMixedSecondInnerValue, harmonicPlane_eq_coefficient] using hOuterLimit
  have hInvariant (e : ℝ) (he : 0 < e) (he16 : e < 1 / 16) : Integrable (invariant e) ν := by
    refine ((hOuterI e he he16).add hCompleted).congr (Eventually.of_forall fun v => ?_)
    change outer e v + paired v = invariant e v
    dsimp only [outer, paired, invariant]
    rw [← mixed_second_invariant_sub_completed R p φ qj qk e v]
    ring
  have hRawEq (e t : ℝ) (he : 0 < e) (he16 : e < 1 / 16)
      (ht : 0 < t) (ht16 : t < 1 / 16) :
      raw e t = (∫ ξ : ℍ in F, ∫ η : ℍ, inner e t (ξ, η) ∂flatArea ∂flatArea) +
        (∫ ξ : ℍ in F, ∫ η : ℍ, invariant e (ξ, η) ∂flatArea ∂flatArea) := by
    obtain ⟨hSections, hi, _, _⟩ := (hInner e he).1 t ht ht16
    have hv := hInvariant e he he16
    have hPoint (v : ℍ × ℍ) : finite e t v = inner e t v + invariant e v := by
      have h := canonicalMixedSecondPairingDifference_eq_errors
        R p hp hcomm φ qj qk e t he he16 v (hSections v)
      rw [← mixed_second_finite_sub_completed R p φ qj qk e t v,
        ← mixed_second_invariant_sub_completed R p φ qj qk e v] at h
      linear_combination h
    calc
      _ = ∫ v : ℍ × ℍ, finite e t v ∂ν :=
        (hFinite e t he ht).2.symm.trans (integral_prod _ (hFinite e t he ht).1).symm
      _ = ∫ v : ℍ × ℍ, inner e t v + invariant e v ∂ν :=
        integral_congr_ae (Eventually.of_forall hPoint)
      _ = (∫ v : ℍ × ℍ, inner e t v ∂ν) + ∫ v : ℍ × ℍ, invariant e v ∂ν :=
        integral_add hi hv
      _ = _ := congrArg₂ (fun a b : ℂ => a + b)
        (integral_prod (inner e t) hi) (integral_prod (invariant e) hv)
  refine ⟨hCompleted, ?_, ?_⟩
  · intro e he he16
    refine ⟨hInvariant e he he16, ?_⟩
    have hInnerL : Tendsto (fun t : ℝ => ∫ ξ : ℍ in F,
        ∫ η : ℍ, inner e t (ξ, η) ∂flatArea ∂flatArea)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
      simpa only [inner, canonicalMixedSecondPairingInnerError,
        canonicalMixedSecondCutInnerDifference, canonicalMixedSecondInnerCutValue,
        canonicalMixedSecondInnerValue] using (hInner e he).2
    have hs := hInnerL.add_const
      (∫ ξ : ℍ in F, ∫ η : ℍ, invariant e (ξ, η) ∂flatArea ∂flatArea)
    simp only [zero_add] at hs
    apply hs.congr'
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16)] with t ht
    exact (hRawEq e t he he16 ht.1 ht.2).symm
  · have hs := hOuterL.add_const
      (∫ ξ : ℍ in F, ∫ η : ℍ, paired (ξ, η) ∂flatArea ∂flatArea)
    simp only [zero_add] at hs
    apply hs.congr'
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16)] with e he
    have hi := hInvariant e he.1 he.2
    have ho := hOuterI e he.1 he.2
    calc
      _ = ∫ v : ℍ × ℍ, outer e v + paired v ∂ν := by
        rw [← integral_prod _ ho, ← integral_prod _ hCompleted, ← integral_add ho hCompleted]
      _ = ∫ v : ℍ × ℍ, invariant e v ∂ν := by
        apply integral_congr_ae
        exact Eventually.of_forall fun v => by
          change outer e v + paired v = invariant e v
          dsimp only [outer, paired, invariant]
          rw [← mixed_second_invariant_sub_completed R p φ qj qk e v]
          ring
      _ = _ := integral_prod _ hi

end LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation
