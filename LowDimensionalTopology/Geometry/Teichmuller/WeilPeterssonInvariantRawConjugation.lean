module

public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonInvariantRawB

/-!
# Conjugation of the two actual finite raw densities

Swapping the two coefficient points and the two direction points conjugates
the same finite density when the two positive exclusions are swapped too.
Both genuine integrals retain their original fundamental-region restriction.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.WeilPetersson.SourceKernel

open Surfaces LiZhongQC GammaMeasurableBeltrami

private instance rawRoleFlat_sigmaFinite : SigmaFinite flatArea := by
  apply SigmaFinite.of_map flatArea UpperHalfPlane.measurableEmbedding_coe.measurable.aemeasurable
  rw [map_flat_coe]
  infer_instance

private abbrev RoleFour := (ℍ × ℍ) × (ℍ × ℍ)
private def roleFourArea : Measure RoleFour :=
  (flatArea.prod flatArea).prod (flatArea.prod flatArea)

private def rawRoleSwap : RoleFour ≃ᵐ RoleFour :=
  MeasurableEquiv.prodComm.prodCongr MeasurableEquiv.prodComm

private theorem rawRoleSwap_measurePreserving :
    MeasurePreserving rawRoleSwap roleFourArea roleFourArea :=
  (Measure.measurePreserving_swap (μ := flatArea) (ν := flatArea)).prod
    (Measure.measurePreserving_swap (μ := flatArea) (ν := flatArea))

private theorem role_square_swap (a b : ℂ) : cauchySquare a b = cauchySquare b a := by
  unfold cauchySquare
  congr 1
  ring

private theorem role_square_conj (a b : ℂ) :
    conj (cauchySquare a b) = cauchySquare (conj a) (conj b) := by
  simp only [cauchySquare, map_div₀, map_one, map_pow, map_sub]

private def rawRoleValue (e t : ℝ) (μ ν χ ψ : ℍ → ℂ)
    (reverse : Bool) (η ξ ρ σ : ℍ) : ℂ :=
  (if reverse then
    invariantFourSameHalfKernel e ρ η * cauchySquare ρ (conj (ξ : ℂ)) *
      cauchySquare (conj (σ : ℂ)) η * conj (invariantFourSameHalfKernel t σ ξ)
   else
    invariantFourSameHalfKernel e ρ η * cauchySquare (conj (σ : ℂ)) ρ *
      conj (invariantFourSameHalfKernel t σ ξ) * cauchySquare η (conj (ξ : ℂ))) *
    μ η * conj (ν ξ) * χ ρ * conj (ψ σ)

private theorem rawRoleValue_conj (e t : ℝ) (μ ν χ ψ : ℍ → ℂ)
    (reverse : Bool) (η ξ ρ σ : ℍ) :
    conj (rawRoleValue t e ν μ ψ χ reverse ξ η σ ρ) =
      rawRoleValue e t μ ν χ ψ reverse η ξ ρ σ := by
  cases reverse <;>
    simp only [rawRoleValue, Bool.false_eq_true, ↓reduceIte,
      map_mul, Complex.conj_conj, role_square_conj]
  · rw [role_square_swap (ρ : ℂ) (conj (σ : ℂ)),
      role_square_swap (conj (ξ : ℂ)) (η : ℂ)]
    ring
  · ring

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (p : ℍ → X) {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)

private theorem rawRoleSwap_conj_value (e t : ℝ)
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (reverse : Bool) (a : RoleFour) :
    conj (harmonicInvariantRawBFour R p t e v u s w reverse (rawRoleSwap a)) =
      harmonicInvariantRawBFour R p e t u v w s reverse a := by
  change conj (harmonicInvariantRawBFour R p t e v u s w reverse
    ((a.1.2, a.1.1), (a.2.2, a.2.1))) =
      harmonicInvariantRawBFour R p e t u v w s reverse a
  simpa only [harmonicInvariantRawBFour, rawRoleValue] using
    rawRoleValue_conj e t (NativeHarmonicBeltrami.coefficient R p u)
      (NativeHarmonicBeltrami.coefficient R p v)
      (NativeHarmonicBeltrami.coefficient R p w)
      (NativeHarmonicBeltrami.coefficient R p s) reverse a.1.1 a.1.2 a.2.1 a.2.2

variable (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)

include hp hF in
/-- The finite raw density is absolute when the first coefficient point
lies in the fundamental region. Its integral is the conjugate of the
second-point integral with both coefficient roles and exclusions swapped.
No singular limit or parameter derivative is exchanged. -/
theorem harmonicInvariantRawBFour_first_region_conjugate
    (e t : ℝ) (he : 0 < e) (ht : 0 < t)
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas) (reverse : Bool) :
    IntegrableOn (harmonicInvariantRawBFour R p e t u v w s reverse)
        {a : (ℍ × ℍ) × (ℍ × ℍ) | a.1.1 ∈ F}
        ((flatArea.prod flatArea).prod (flatArea.prod flatArea)) ∧
      (∫ a in {a : (ℍ × ℍ) × (ℍ × ℍ) | a.1.1 ∈ F},
          harmonicInvariantRawBFour R p e t u v w s reverse a
            ∂((flatArea.prod flatArea).prod (flatArea.prod flatArea))) =
        conj (∫ a in {a : (ℍ × ℍ) × (ℍ × ℍ) | a.1.2 ∈ F},
          harmonicInvariantRawBFour R p t e v u s w reverse a
            ∂((flatArea.prod flatArea).prod (flatArea.prod flatArea))) := by
  let f := harmonicInvariantRawBFour R p e t u v w s reverse
  let g := harmonicInvariantRawBFour R p t e v u s w reverse
  have hpre : rawRoleSwap ⁻¹' {a : RoleFour | a.1.2 ∈ F} =
      {a : RoleFour | a.1.1 ∈ F} := by
    ext a
    rfl
  have hg := (harmonicInvariantRawBFour_integrable_and_composition
    R p hp P F hF t e ht he v u s w reverse).1
  have hi := (rawRoleSwap_measurePreserving.integrableOn_comp_preimage
    rawRoleSwap.measurableEmbedding).mpr hg
  rw [hpre] at hi
  have hvalue (a : RoleFour) : conj (g (rawRoleSwap a)) = f a :=
    rawRoleSwap_conj_value R p e t u v w s reverse a
  have hf : IntegrableOn f {a : RoleFour | a.1.1 ∈ F} roleFourArea :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp hi).congr
      (Eventually.of_forall hvalue)
  refine ⟨hf, ?_⟩
  have hmap := rawRoleSwap_measurePreserving.setIntegral_preimage_emb
    rawRoleSwap.measurableEmbedding g {a : RoleFour | a.1.2 ∈ F}
  rw [hpre] at hmap
  calc
    _ = ∫ a in {a : RoleFour | a.1.1 ∈ F}, conj (g (rawRoleSwap a)) ∂roleFourArea :=
      integral_congr_ae (Eventually.of_forall fun a => (hvalue a).symm)
    _ = conj (∫ a in {a : RoleFour | a.1.1 ∈ F}, g (rawRoleSwap a) ∂roleFourArea) :=
      integral_conj
    _ = _ := congrArg conj hmap

end LowDimensionalTopology.Geometry.Teichmuller.WeilPetersson.SourceKernel
