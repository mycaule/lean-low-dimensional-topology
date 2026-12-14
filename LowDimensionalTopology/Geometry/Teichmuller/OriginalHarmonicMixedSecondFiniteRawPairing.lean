module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicMixedSecondFiniteNormalization
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonInvariantRawB

/-!
# The finite second mixed pairing on the original region

The positive-cut raw B density is absolute before either pair of ordinary
integrations is grouped. Its coefficient point in the given fundamental
region is retained when the finite conjugated Hilbert expression is recovered.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter Topology
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation

open Surfaces LiZhongQC GammaMeasurableBeltrami WeilPetersson
open WeilPetersson.SourceKernel (cauchySquare)

private instance mixedFiniteRawFlat_sigmaFinite : SigmaFinite flatArea := by
  apply SigmaFinite.of_map flatArea UpperHalfPlane.measurableEmbedding_coe.measurable.aemeasurable
  rw [map_flat_coe]
  infer_instance

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} (p : ℍ → X)
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)

include hp in
/-- With both exclusions positive, the original conjugated second mixed
pairing is integrable and equals the actual raw B integral on its original
coefficient cylinder. The inner cut is the first raw cut and the outer cut
is the second raw cut. Only ordinary absolute integrals are exchanged. -/
theorem canonicalMixedSecondInput_finite_original_raw_pairing
    (φ qj qk : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    (e t : ℝ) (he : 0 < e) (ht : 0 < t) :
    let μ := NativeHarmonicBeltrami.coefficient R p φ
    let Ht : ℍ → ℍ → ℂ := fun ρ z => -(1 / (Real.pi : ℂ)) *
      ∫ σ : ℍ, μ σ * cauchySquare σ (conj (ρ : ℂ)) *
        SourceKernel.invariantFourSameHalfKernel t σ z ∂flatArea
    let density : ℍ × ℍ → ℂ := fun v =>
      conj (harmonicPlane R p qk v.1) * harmonicPlane R p qj v.2 *
        conj ((Real.pi : ℂ) ^ 2 * cauchySquare v.1 (conj (v.2 : ℂ)) *
          (-(1 / (Real.pi : ℂ)) * ∫ ρ : ℍ,
            μ ρ * conj (Ht ρ v.2) *
              SourceKernel.invariantFourSameHalfKernel e ρ v.1 ∂flatArea))
    Integrable density ((flatArea.restrict F).prod flatArea) ∧
      (∫ ξ : ℍ in F, ∫ η : ℍ, density (ξ, η) ∂flatArea ∂flatArea) =
        ∫ a : (ℍ × ℍ) × (ℍ × ℍ) in {a | a.1.2 ∈ F},
          SourceKernel.harmonicInvariantRawBFour R p t e qj qk φ φ false a
            ∂((flatArea.prod flatArea).prod (flatArea.prod flatArea)) := by
  let μ := NativeHarmonicBeltrami.coefficient R p φ
  let Ht : ℍ → ℍ → ℂ := fun ρ z => -(1 / (Real.pi : ℂ)) *
    ∫ σ : ℍ, μ σ * cauchySquare σ (conj (ρ : ℂ)) *
      SourceKernel.invariantFourSameHalfKernel t σ z ∂flatArea
  let density : ℍ × ℍ → ℂ := fun v =>
    conj (harmonicPlane R p qk v.1) * harmonicPlane R p qj v.2 *
      conj ((Real.pi : ℂ) ^ 2 * cauchySquare v.1 (conj (v.2 : ℂ)) *
        (-(1 / (Real.pi : ℂ)) * ∫ ρ : ℍ,
          μ ρ * conj (Ht ρ v.2) *
            SourceKernel.invariantFourSameHalfKernel e ρ v.1 ∂flatArea))
  let raw := SourceKernel.harmonicInvariantRawBFour R p t e qj qk φ φ false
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
    have h := (SourceKernel.harmonicInvariantRawBFour_integrable_and_composition
      R p hp P F hF t e ht he qj qk φ φ false).1
    change Integrable raw (((flatArea.prod flatArea).prod κ).restrict S) at h
    rwa [hMeasure] at h
  have hNested (ξ η : ℍ) : density (ξ, η) =
      ∫ σ : ℍ, ∫ ρ : ℍ, raw ((η, ξ), (ρ, σ)) ∂flatArea ∂flatArea := by
    dsimp only [density]
    rw [canonicalMixedSecondInput_finite_conjugate_pairing_eq R p φ qj qk e t ξ η]
    simp_rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun σ => integral_congr_ae
      (Eventually.of_forall fun ρ => by
        dsimp only [μ, raw, SourceKernel.harmonicInvariantRawBFour]
        simp only [harmonicPlane_eq_coefficient, Bool.false_eq_true, ite_false]
        ring)
  let marginal : ℍ × ℍ → ℂ := fun v => ∫ a : ℍ × ℍ, raw (v, a) ∂κ
  have hm : Integrable marginal τ := hRaw.integral_prod_left
  have hms : Integrable (fun v : ℍ × ℍ => marginal (v.2, v.1)) ν := hm.swap
  have hSlices : ∀ᵐ v : ℍ × ℍ ∂ν,
      Integrable (fun a : ℍ × ℍ => raw ((v.2, v.1), a)) κ :=
    (Measure.measurePreserving_swap (μ := flatArea.restrict F) (ν := flatArea)).quasiMeasurePreserving.ae
      hRaw.prod_right_ae
  have hEq : density =ᵐ[ν] fun v : ℍ × ℍ => marginal (v.2, v.1) := by
    filter_upwards [hSlices] with v hv
    exact (hNested v.1 v.2).trans (integral_prod_symm _ hv).symm
  have hDensity : Integrable density ν := hms.congr hEq.symm
  refine ⟨hDensity, ?_⟩
  calc
    _ = ∫ v : ℍ × ℍ, density v ∂ν := (integral_prod _ hDensity).symm
    _ = ∫ v : ℍ × ℍ, marginal (v.2, v.1) ∂ν := integral_congr_ae hEq
    _ = ∫ v : ℍ × ℍ, marginal v ∂τ := integral_prod_swap marginal
    _ = ∫ a : (ℍ × ℍ) × (ℍ × ℍ), raw a ∂(τ.prod κ) := (integral_prod _ hRaw).symm
    _ = ∫ a : (ℍ × ℍ) × (ℍ × ℍ) in S, raw a
        ∂((flatArea.prod flatArea).prod κ) := by rw [hMeasure]

end LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation
