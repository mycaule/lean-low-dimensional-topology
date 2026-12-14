module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicMixedThirdPairing

/-!
# The original finite third pairing and its raw kernel

The two normalized finite Hilbert factors contribute a positive inverse
pi squared. Their product is the original C3 density on the same coefficient
cylinder, with the inner exclusion first and the outer exclusion second.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set Filter MeasureTheory Topology
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation

open Surfaces GammaMeasurableBeltrami LiZhongQC WeilPetersson
open WeilPetersson.SourceKernel

private instance thirdRawFlat_sigmaFinite : SigmaFinite flatArea := by
  apply SigmaFinite.of_map flatArea UpperHalfPlane.measurableEmbedding_coe.measurable.aemeasurable
  rw [map_flat_coe]
  infer_instance

private theorem third_raw_square_conj (a b : ℂ) :
    conj (cauchySquare a b) = cauchySquare (conj a) (conj b) := by
  simp only [cauchySquare, map_div₀, map_one, map_pow, map_sub]

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) (p : ℍ → X)

/-- At two positive cutoffs the actual independent-Hilbert product is
integrable and equals the original C3 raw integral with its unchanged
second coefficient point in the fundamental region. -/
theorem canonicalMixedThirdPairing_finite_raw_integral {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (φ qj qk : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    (e t : ℝ) (he : 0 < e) (ht : 0 < t) :
    Integrable (canonicalMixedThirdFinitePairingDensity R p φ qj qk e t)
        ((flatArea.restrict F).prod flatArea) ∧
      (∫ ξ : ℍ in F, ∫ η : ℍ,
        canonicalMixedThirdFinitePairingDensity R p φ qj qk e t (ξ, η) ∂flatArea ∂flatArea) =
        ∫ a : (ℍ × ℍ) × (ℍ × ℍ) in {a | a.1.2 ∈ F},
          harmonicInvariantRawBFour R p t e qj qk φ φ true a
            ∂((flatArea.prod flatArea).prod (flatArea.prod flatArea)) := by
  let μ := NativeHarmonicBeltrami.coefficient R p φ
  let raw := harmonicInvariantRawBFour R p t e qj qk φ φ true
  let S : Set ((ℍ × ℍ) × (ℍ × ℍ)) := {a | a.1.2 ∈ F}
  let ν : Measure (ℍ × ℍ) := (flatArea.restrict F).prod flatArea
  let τ : Measure (ℍ × ℍ) := flatArea.prod (flatArea.restrict F)
  let κ : Measure (ℍ × ℍ) := flatArea.prod flatArea
  have hS : S = ((univ : Set ℍ) ×ˢ F) ×ˢ (univ : Set (ℍ × ℍ)) := by
    ext a
    simp only [S, mem_ofPred_eq, mem_prod, mem_univ, true_and, and_true]
  have hMeasure : ((flatArea.prod flatArea).prod κ).restrict S = τ.prod κ := by
    rw [hS, ← Measure.prod_restrict, Measure.restrict_univ,
      ← Measure.prod_restrict, Measure.restrict_univ]
  have hRaw : Integrable raw (τ.prod κ) := by
    have h := (harmonicInvariantRawBFour_integrable_and_composition
      R p hp P F hF t e ht he qj qk φ φ true).1
    change Integrable raw (((flatArea.prod flatArea).prod κ).restrict S) at h
    rwa [hMeasure] at h
  have hNested (ξ η : ℍ) : canonicalMixedThirdFinitePairingDensity R p φ qj qk e t (ξ, η) =
      ∫ ρ : ℍ, ∫ σ : ℍ, raw ((η, ξ), (ρ, σ)) ∂flatArea ∂flatArea := by
    let b : ℂ := conj (harmonicPlane R p qk ξ) * harmonicPlane R p qj η
    let f : ℍ → ℂ := fun ρ => μ ρ * cauchySquare ρ (conj (ξ : ℂ)) *
      invariantFourSameHalfKernel t ρ η
    let g : ℍ → ℂ := fun σ => conj (μ σ) * cauchySquare (conj (σ : ℂ)) η *
      conj (invariantFourSameHalfKernel e σ ξ)
    have hConj : conj (canonicalMixedThirdFiniteHilbert R p φ e η ξ) =
        -(1 / (Real.pi : ℂ)) * ∫ σ : ℍ, g σ ∂flatArea := by
      dsimp only [canonicalMixedThirdFiniteHilbert]
      rw [map_mul, map_neg, map_div₀, map_one, Complex.conj_ofReal, ← integral_conj]
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun σ => by
        simp only [g, μ, map_mul, third_raw_square_conj, Complex.conj_conj]
    have hValue (ρ σ : ℍ) : raw ((η, ξ), (ρ, σ)) = b * f ρ * g σ := by
      simp only [raw, harmonicInvariantRawBFour, ↓reduceIte,
        b, f, g, μ, harmonicPlane_eq_coefficient]
      ring
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    calc
      _ = b * (∫ ρ : ℍ, f ρ ∂flatArea) * ∫ σ : ℍ, g σ ∂flatArea := by
        change (Real.pi : ℂ) ^ 2 * b *
          (-(1 / (Real.pi : ℂ)) * ∫ ρ : ℍ, f ρ ∂flatArea) *
            conj (canonicalMixedThirdFiniteHilbert R p φ e η ξ) = _
        rw [hConj]
        field_simp [hπ]
      _ = ∫ ρ : ℍ, ∫ σ : ℍ, b * f ρ * g σ ∂flatArea ∂flatArea := by
        simp only [integral_const_mul, integral_mul_const]
      _ = _ := integral_congr_ae (Eventually.of_forall fun ρ =>
        integral_congr_ae (Eventually.of_forall fun σ => (hValue ρ σ).symm))
  let marginal : ℍ × ℍ → ℂ := fun v => ∫ a : ℍ × ℍ, raw (v, a) ∂κ
  have hm : Integrable marginal τ := hRaw.integral_prod_left
  have hms : Integrable (fun v : ℍ × ℍ => marginal (v.2, v.1)) ν := hm.swap
  have hSlices : ∀ᵐ v : ℍ × ℍ ∂ν,
      Integrable (fun a : ℍ × ℍ => raw ((v.2, v.1), a)) κ :=
    (Measure.measurePreserving_swap (μ := flatArea.restrict F) (ν := flatArea)).quasiMeasurePreserving.ae
      hRaw.prod_right_ae
  have hEq : canonicalMixedThirdFinitePairingDensity R p φ qj qk e t =ᵐ[ν]
      fun v : ℍ × ℍ => marginal (v.2, v.1) := by
    filter_upwards [hSlices] with v hv
    exact (hNested v.1 v.2).trans (integral_prod _ hv).symm
  have hDensity : Integrable (canonicalMixedThirdFinitePairingDensity R p φ qj qk e t) ν :=
    hms.congr hEq.symm
  refine ⟨hDensity, ?_⟩
  calc
    _ = ∫ v : ℍ × ℍ, canonicalMixedThirdFinitePairingDensity R p φ qj qk e t v ∂ν :=
      (integral_prod _ hDensity).symm
    _ = ∫ v : ℍ × ℍ, marginal (v.2, v.1) ∂ν := integral_congr_ae hEq
    _ = ∫ v : ℍ × ℍ, marginal v ∂τ := integral_prod_swap marginal
    _ = ∫ a : (ℍ × ℍ) × (ℍ × ℍ), raw a ∂(τ.prod κ) := (integral_prod _ hRaw).symm
    _ = ∫ a : (ℍ × ℍ) × (ℍ × ℍ) in S, raw a
        ∂((flatArea.prod flatArea).prod κ) := by rw [hMeasure]

end LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation
