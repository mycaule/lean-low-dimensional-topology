module

public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonInvariantSixExchange
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# The original positive-cut four-kernel B terms

The original coefficient point remains in its given fundamental region.
The two inserted cross-kernel integrations are ordinary absolute integrals;
their actual compositions give precisely pi squared times the raw B term.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology
open scoped UpperHalfPlane ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.WeilPetersson.SourceKernel

open Surfaces LiZhongQC GammaMeasurableBeltrami

private instance sourceRawFlat_sigmaFinite : SigmaFinite flatArea := by
  apply SigmaFinite.of_map flatArea UpperHalfPlane.measurableEmbedding_coe.measurable.aemeasurable
  rw [map_flat_coe]
  infer_instance

private abbrev RawFour := (ℍ × ℍ) × (ℍ × ℍ)
private abbrev RawSix := (ℍ × ℍ) × RawFour
private def rawFourArea : Measure RawFour :=
  (flatArea.prod flatArea).prod (flatArea.prod flatArea)
private def rawInsertedArea : Measure (ℍ × ℍ) := flatArea.prod flatArea
private instance rawFourArea_sigmaFinite : SigmaFinite rawFourArea := by
  unfold rawFourArea
  infer_instance

private instance rawInsertedArea_sigmaFinite : SigmaFinite rawInsertedArea := by
  unfold rawInsertedArea
  infer_instance

private def rawSixArea : Measure RawSix := rawInsertedArea.prod rawFourArea

private theorem raw_square_swap (a b : ℂ) : cauchySquare a b = cauchySquare b a := by
  unfold cauchySquare
  congr 1
  ring

private theorem raw_cross_composition (a b : ℍ) :
    Integrable (fun z : ℍ => cauchySquare (conj (z : ℂ)) a *
      cauchySquare z (conj (b : ℂ))) flatArea ∧
    (∫ z : ℍ, cauchySquare (conj (z : ℂ)) a * cauchySquare z (conj (b : ℂ)) ∂flatArea) =
      -(Real.pi : ℂ) * cauchySquare a (conj (b : ℂ)) := by
  have hp := cauchySquare_composition a b
  have hi := hp.1
  change Integrable _ ((volume : Measure ℂ).restrict upperHalf) at hi
  rw [← map_flat_coe] at hi
  refine ⟨UpperHalfPlane.measurableEmbedding_coe.integrable_map_iff.mp hi, ?_⟩
  calc
    _ = ∫ z : ℂ in upperHalf, cauchySquare (conj z) a * cauchySquare z (conj (b : ℂ)) := by
      rw [← map_flat_coe]
      exact (UpperHalfPlane.measurableEmbedding_coe.integral_map (μ := flatArea)
        (fun z : ℂ => cauchySquare (conj z) a * cauchySquare z (conj (b : ℂ)))).symm
    _ = _ := hp.2

/-- The original four-kernel second or third term at its two finite cuts,
in coefficient order ((eta,xi),(rho,sigma)). -/
private def rawOriginalFourValue (reverse : Bool) (μ ν χ ψ : ℍ → ℂ)
    (e t : ℝ) (η ξ ρ σ : ℍ) : ℂ :=
  (if reverse then
    invariantFourSameHalfKernel e ρ η * cauchySquare ρ (conj (ξ : ℂ)) *
      cauchySquare (conj (σ : ℂ)) η * conj (invariantFourSameHalfKernel t σ ξ)
   else
    invariantFourSameHalfKernel e ρ η * cauchySquare (conj (σ : ℂ)) ρ *
      conj (invariantFourSameHalfKernel t σ ξ) * cauchySquare η (conj (ξ : ℂ))) *
    μ η * conj (ν ξ) * χ ρ * conj (ψ σ)

/-- Each inserted cross-kernel pair has an ordinary absolute integral.
Integrating both inserted points restores exactly the original two-cut
four-kernel density and contributes the two source minus-pi factors. -/
private theorem raw_inserted_pair_composition_generic
    (reverse : Bool) (μ ν χ ψ : ℍ → ℂ) (e t : ℝ) (η ξ ρ σ : ℍ) :
    Integrable (fun q : ℍ × ℍ => invariantSameHalfFourDensity reverse μ ν χ ψ e t q.1 q.2 ((η, ξ), (ρ, σ)))
      (flatArea.prod flatArea) ∧
    (∫ q : ℍ × ℍ, invariantSameHalfFourDensity reverse μ ν χ ψ e t q.1 q.2 ((η, ξ), (ρ, σ))
      ∂(flatArea.prod flatArea)) =
      (Real.pi : ℂ) ^ 2 * rawOriginalFourValue reverse μ ν χ ψ e t η ξ ρ σ := by
  let v₁ : ℍ := if reverse then σ else ξ
  let v₂ : ℍ := if reverse then ξ else σ
  let f : ℍ → ℂ := fun ζ => cauchySquare (conj (ζ : ℂ)) η *
    cauchySquare ζ (conj (v₁ : ℂ))
  let g : ℍ → ℂ := fun z => cauchySquare (conj (z : ℂ)) ρ *
    cauchySquare z (conj (v₂ : ℂ))
  let C : ℂ := invariantFourSameHalfKernel e ρ η *
    conj (invariantFourSameHalfKernel t σ ξ) *
    μ η * conj (ν ξ) * χ ρ * conj (ψ σ)
  let H : ℍ × ℍ → ℂ := fun q => C * (f q.1 * g q.2)
  have hf := raw_cross_composition η v₁
  have hg := raw_cross_composition ρ v₂
  have hH : Integrable H (flatArea.prod flatArea) := (hf.1.mul_prod hg.1).const_mul C
  have heq (q : ℍ × ℍ) :
      invariantSameHalfFourDensity reverse μ ν χ ψ e t q.1 q.2 ((η, ξ), (ρ, σ)) = H q := by
    rcases q with ⟨ζ, z⟩
    cases reverse <;> simp only [invariantSameHalfFourDensity, H, C, f, g, v₁, v₂,
      Bool.false_eq_true, ↓reduceIte] <;> ring
  refine ⟨hH.congr (Eventually.of_forall fun q => (heq q).symm), ?_⟩
  calc
    _ = ∫ q : ℍ × ℍ, H q ∂(flatArea.prod flatArea) :=
      integral_congr_ae (Eventually.of_forall heq)
    _ = C * ((∫ ζ : ℍ, f ζ ∂flatArea) * ∫ z : ℍ, g z ∂flatArea) := by
      rw [show H = fun q : ℍ × ℍ => C * (f q.1 * g q.2) from rfl,
        integral_const_mul, integral_prod_mul f g]
    _ = C * ((-(Real.pi : ℂ) * cauchySquare η (conj (v₁ : ℂ))) *
        (-(Real.pi : ℂ) * cauchySquare ρ (conj (v₂ : ℂ)))) := by rw [hf.2, hg.2]
    _ = _ := by
      cases reverse <;> simp only [rawOriginalFourValue, C, v₁, v₂,
        Bool.false_eq_true, ↓reduceIte]
      · rw [raw_square_swap (conj (σ : ℂ)) (ρ : ℂ)]
        ring
      · rw [raw_square_swap (conj (σ : ℂ)) (η : ℂ)]
        ring

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (p : ℍ → X) {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)

/-- The original C2/C3 four-kernel B density in order
((eta,xi),(rho,sigma)), with the same two positive invariant exclusions. -/
def harmonicInvariantRawBFour (e t : ℝ)
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas) (reverse : Bool)
    (a : (ℍ × ℍ) × (ℍ × ℍ)) : ℂ :=
  (if reverse then
    invariantFourSameHalfKernel e a.2.1 a.1.1 * cauchySquare a.2.1 (conj (a.1.2 : ℂ)) *
      cauchySquare (conj (a.2.2 : ℂ)) a.1.1 * conj (invariantFourSameHalfKernel t a.2.2 a.1.2)
   else
    invariantFourSameHalfKernel e a.2.1 a.1.1 * cauchySquare (conj (a.2.2 : ℂ)) a.2.1 *
      conj (invariantFourSameHalfKernel t a.2.2 a.1.2) * cauchySquare a.1.1 (conj (a.1.2 : ℂ))) *
    NativeHarmonicBeltrami.coefficient R p u a.1.1 *
    conj (NativeHarmonicBeltrami.coefficient R p v a.1.2) *
    NativeHarmonicBeltrami.coefficient R p w a.2.1 *
    conj (NativeHarmonicBeltrami.coefficient R p s a.2.2)

private theorem raw_inserted_pair_composition
    (e t : ℝ) (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (reverse : Bool) (a : RawFour) :
    Integrable (fun q : ℍ × ℍ => harmonicInvariantSixCylinder R p e t u v w s reverse (q, a))
        rawInsertedArea ∧
      (∫ q : ℍ × ℍ, harmonicInvariantSixCylinder R p e t u v w s reverse (q, a)
        ∂rawInsertedArea) = (Real.pi : ℂ) ^ 2 * harmonicInvariantRawBFour R p e t u v w s reverse a := by
  rcases a with ⟨⟨η, ξ⟩, ⟨ρ, σ⟩⟩
  exact raw_inserted_pair_composition_generic reverse
    (NativeHarmonicBeltrami.coefficient R p u) (NativeHarmonicBeltrami.coefficient R p v)
    (NativeHarmonicBeltrami.coefficient R p w) (NativeHarmonicBeltrami.coefficient R p s) e t η ξ ρ σ

variable (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)

include hp hF in
/-- The raw positive-cut B integral is genuinely absolute on the original
coefficient cylinder. Ordinary integration of the two inserted variables
gives exactly pi squared times that same raw integral. -/
theorem harmonicInvariantRawBFour_integrable_and_composition
    (e t : ℝ) (he : 0 < e) (ht : 0 < t)
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas) (reverse : Bool) :
    IntegrableOn (harmonicInvariantRawBFour R p e t u v w s reverse)
        {a : ((ℍ × ℍ) × (ℍ × ℍ)) | a.1.2 ∈ F} ((flatArea.prod flatArea).prod (flatArea.prod flatArea)) ∧
      (Real.pi : ℂ) ^ 2 *
        (∫ a in {a : ((ℍ × ℍ) × (ℍ × ℍ)) | a.1.2 ∈ F}, harmonicInvariantRawBFour R p e t u v w s reverse a
          ∂((flatArea.prod flatArea).prod (flatArea.prod flatArea))) =
      ∫ b in {b : ((ℍ × ℍ) × ((ℍ × ℍ) × (ℍ × ℍ))) | b.2.1.2 ∈ F},
        harmonicInvariantSixCylinder R p e t u v w s reverse b
          ∂((flatArea.prod flatArea).prod ((flatArea.prod flatArea).prod (flatArea.prod flatArea))) := by
  let f := harmonicInvariantSixCylinder R p e t u v w s reverse
  let raw := harmonicInvariantRawBFour R p e t u v w s reverse
  let S : Set RawFour := {a | a.1.2 ∈ F}
  have hd := harmonicInvariantSixCylinder_domain_exchange R p hp P F hF e t he ht u v w s reverse
  have hswap := Measure.measurePreserving_swap (μ := rawFourArea) (ν := rawInsertedArea)
  have hpre : Prod.swap ⁻¹' {b : RawSix | b.2.1.2 ∈ F} = S ×ˢ (univ : Set (ℍ × ℍ)) := by
    ext c
    simp only [S, mem_preimage, mem_ofPred_eq, mem_prod, mem_univ, and_true]
    rfl
  have hi := (hswap.integrableOn_comp_preimage MeasurableEquiv.prodComm.measurableEmbedding).mpr hd.1
  rw [hpre] at hi
  have hjoint : Integrable (fun c : RawFour × (ℍ × ℍ) => f (c.2, c.1))
      ((rawFourArea.restrict S).prod rawInsertedArea) := by
    change IntegrableOn (fun c : RawFour × (ℍ × ℍ) => f (c.2, c.1))
      (S ×ˢ univ) (rawFourArea.prod rawInsertedArea) at hi
    unfold IntegrableOn at hi
    rw [← Measure.prod_restrict, Measure.restrict_univ] at hi
    exact hi
  have hmarg : Integrable (fun a : RawFour => (Real.pi : ℂ) ^ 2 * raw a) (rawFourArea.restrict S) :=
    hjoint.integral_prod_left.congr
      (Eventually.of_forall fun a => (raw_inserted_pair_composition R p e t u v w s reverse a).2)
  have hπ : (Real.pi : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast Real.pi_ne_zero)
  have hraw : IntegrableOn raw S rawFourArea := by
    refine (hmarg.const_mul (((Real.pi : ℂ) ^ 2)⁻¹)).congr (Eventually.of_forall fun a => ?_)
    exact inv_mul_cancel_left₀ hπ (raw a)
  refine ⟨hraw, ?_⟩
  have he := hswap.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding f
    {b : RawSix | b.2.1.2 ∈ F}
  rw [hpre] at he
  calc
    _ = ∫ a in S, (Real.pi : ℂ) ^ 2 * raw a ∂rawFourArea := (integral_const_mul _ _).symm
    _ = ∫ a in S, ∫ q : ℍ × ℍ, f (q, a) ∂rawInsertedArea ∂rawFourArea := by
      apply integral_congr_ae
      exact Eventually.of_forall fun a => (raw_inserted_pair_composition R p e t u v w s reverse a).2.symm
    _ = ∫ c : RawFour × (ℍ × ℍ), f (c.2, c.1)
        ∂((rawFourArea.restrict S).prod rawInsertedArea) := (integral_prod _ hjoint).symm
    _ = ∫ c in S ×ˢ (univ : Set (ℍ × ℍ)), f (c.2, c.1)
        ∂(rawFourArea.prod rawInsertedArea) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    _ = _ := he

include hp hF in
/-- At each positive pair of exclusions the original raw B integral equals
the transferred cut A product with its exact pi squared coefficient.
The reflected lower C3 pairing still has the reversed two points. -/
theorem harmonicInvariantRawBFour_integral_eq_cut_product
    (e t : ℝ) (he : 0 < e) (ht : 0 < t)
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas) (reverse : Bool) :
    let μ := NativeHarmonicBeltrami.coefficient R p u
    let ν := NativeHarmonicBeltrami.coefficient R p v
    let χ := NativeHarmonicBeltrami.coefficient R p w
    let ψ := NativeHarmonicBeltrami.coefficient R p s
    IntegrableOn (harmonicInvariantRawBFour R p e t u v w s reverse)
        {a : ((ℍ × ℍ) × (ℍ × ℍ)) | a.1.2 ∈ F} ((flatArea.prod flatArea).prod (flatArea.prod flatArea)) ∧
      (Real.pi : ℂ) ^ 2 *
        (∫ a in {a : ((ℍ × ℍ) × (ℍ × ℍ)) | a.1.2 ∈ F}, harmonicInvariantRawBFour R p e t u v w s reverse a
          ∂((flatArea.prod flatArea).prod (flatArea.prod flatArea))) =
      ∫ ζ in F, ∫ z : ℍ, invariantBilinear μ χ e ζ z *
        conj (invariantBilinear ν ψ t (if reverse then z else ζ) (if reverse then ζ else z))
        ∂flatArea ∂flatArea := by
  have hraw := harmonicInvariantRawBFour_integrable_and_composition R p hp P F hF e t he ht u v w s reverse
  have hprod := harmonicInvariantSixCylinder_integral_eq_cut_product R p hp P F hF e t he ht u v w s reverse
  exact ⟨hraw.1, hraw.2.trans hprod.2⟩

end LowDimensionalTopology.Geometry.Teichmuller.WeilPetersson.SourceKernel
