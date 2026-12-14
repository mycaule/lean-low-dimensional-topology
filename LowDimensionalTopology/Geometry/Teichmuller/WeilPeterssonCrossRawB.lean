module

public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonInvariantSixDomainExchange
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonHarmonicDiagonalTrace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# The ordinary first mixed kernel on its original coefficient cylinder

Both inserted cross-kernel integrations are ordinary absolute integrals.
Their composition gives the positive squared-pi factor. The same original
coefficient region is then transferred to the inserted anchor before the
four coefficient variables group into the two actual mixed kernels.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology
open scoped UpperHalfPlane ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.WeilPetersson.SourceKernel

open Surfaces LiZhongQC GammaMeasurableBeltrami

private instance crossRawFlat_sigmaFinite : SigmaFinite flatArea := by
  apply SigmaFinite.of_map flatArea UpperHalfPlane.measurableEmbedding_coe.measurable.aemeasurable
  rw [map_flat_coe]
  infer_instance

private abbrev CrossRawFour := (ℍ × ℍ) × (ℍ × ℍ)
private abbrev CrossRawCylinder := (ℍ × ℍ) × CrossRawFour
private def crossRawFourArea : Measure CrossRawFour :=
  (flatArea.prod flatArea).prod (flatArea.prod flatArea)
private def crossRawInsertedArea : Measure (ℍ × ℍ) := flatArea.prod flatArea
private def crossRawCylinderArea : Measure CrossRawCylinder :=
  crossRawInsertedArea.prod crossRawFourArea

private instance crossRawFourArea_sigmaFinite : SigmaFinite crossRawFourArea := by
  unfold crossRawFourArea
  infer_instance

private instance crossRawInsertedArea_sigmaFinite : SigmaFinite crossRawInsertedArea := by
  unfold crossRawInsertedArea
  infer_instance

private theorem crossRaw_square_swap (a b : ℂ) : cauchySquare a b = cauchySquare b a := by
  unfold cauchySquare
  congr 1
  ring

private theorem crossRaw_square_conj (a b : ℂ) :
    conj (cauchySquare a b) = cauchySquare (conj a) (conj b) := by
  simp only [cauchySquare, map_div₀, map_one, map_pow, map_sub]

private theorem crossRaw_upper_composition (a b : ℍ) :
    Integrable (fun z : ℍ => cauchySquare (conj (z : ℂ)) a *
      cauchySquare z (conj (b : ℂ))) flatArea ∧
    (∫ z : ℍ, cauchySquare (conj (z : ℂ)) a * cauchySquare z (conj (b : ℂ)) ∂flatArea) =
      -(Real.pi : ℂ) * cauchySquare a (conj (b : ℂ)) := by
  have h := cauchySquare_composition a b
  have hi := h.1
  change Integrable _ ((volume : Measure ℂ).restrict upperHalf) at hi
  rw [← map_flat_coe] at hi
  refine ⟨UpperHalfPlane.measurableEmbedding_coe.integrable_map_iff.mp hi, ?_⟩
  calc
    _ = ∫ z : ℂ in upperHalf, cauchySquare (conj z) a * cauchySquare z (conj (b : ℂ)) := by
      rw [← map_flat_coe]
      exact (UpperHalfPlane.measurableEmbedding_coe.integral_map (μ := flatArea)
        (fun z : ℂ => cauchySquare (conj z) a * cauchySquare z (conj (b : ℂ)))).symm
    _ = _ := h.2

private def crossRawSixMap : CrossRawCylinder ≃ᵐ CrossCycleSix :=
  MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl ℍ).prodCongr MeasurableEquiv.prodAssoc.symm).trans
    (((MeasurableEquiv.refl ℍ).prodCongr MeasurableEquiv.prodComm).trans
    (MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodAssoc.symm.prodCongr
      (MeasurableEquiv.refl (ℍ × (ℍ × ℍ)))).trans
    (((MeasurableEquiv.refl ((ℍ × ℍ) × ℍ)).prodCongr
      MeasurableEquiv.prodAssoc.symm).trans
    (MeasurableEquiv.prodAssoc.symm.trans MeasurableEquiv.prodComm))))))

private theorem crossRawSixMap_apply (b : CrossRawCylinder) :
    crossRawSixMap b = (b.2.1.2, (((b.1.1, b.2.2.1), b.2.2.2), (b.1.2, b.2.1.1))) := rfl

private theorem crossRawSixMap_measurePreserving :
    MeasurePreserving crossRawSixMap crossRawCylinderArea cycleSixArea := by
  have h₁ := measurePreserving_prodAssoc flatArea flatArea
    ((flatArea.prod flatArea).prod (flatArea.prod flatArea))
  have h₂ := (MeasurePreserving.id flatArea).prod
    (measurePreserving_prodAssoc flatArea (flatArea.prod flatArea) (flatArea.prod flatArea)).symm
  have h₃ := (MeasurePreserving.id flatArea).prod
    (Measure.measurePreserving_swap (μ := flatArea.prod (flatArea.prod flatArea))
      (ν := flatArea.prod flatArea))
  have h₄ := (measurePreserving_prodAssoc flatArea (flatArea.prod flatArea)
    (flatArea.prod (flatArea.prod flatArea))).symm
  have h₅ := ((measurePreserving_prodAssoc flatArea flatArea flatArea).symm).prod
    (MeasurePreserving.id (flatArea.prod (flatArea.prod flatArea)))
  have h₆ := (MeasurePreserving.id ((flatArea.prod flatArea).prod flatArea)).prod
    (measurePreserving_prodAssoc flatArea flatArea flatArea).symm
  have h₇ := (measurePreserving_prodAssoc ((flatArea.prod flatArea).prod flatArea)
    (flatArea.prod flatArea) flatArea).symm
  have h₈ := Measure.measurePreserving_swap
    (μ := ((flatArea.prod flatArea).prod flatArea).prod (flatArea.prod flatArea)) (ν := flatArea)
  exact h₈.comp (h₇.comp (h₆.comp (h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁))))))

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (p : ℍ → X) {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)

/-- The original ordinary four-cross-kernel term, with coefficient variables
in order `((eta,xi),(rho,sigma))`. Its original region is `xi ∈ F`. -/
def harmonicCrossRawBFour
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (a : (ℍ × ℍ) × (ℍ × ℍ)) : ℂ :=
  (cauchySquare (conj (a.2.2 : ℂ)) a.2.1 *
    cauchySquare (conj (a.2.2 : ℂ)) a.1.1 *
    cauchySquare a.2.1 (conj (a.1.2 : ℂ)) *
    cauchySquare a.1.1 (conj (a.1.2 : ℂ))) *
      NativeHarmonicBeltrami.coefficient R p u a.1.1 *
      conj (NativeHarmonicBeltrami.coefficient R p v a.1.2) *
      NativeHarmonicBeltrami.coefficient R p w a.2.1 *
      conj (NativeHarmonicBeltrami.coefficient R p s a.2.2)

/-- The first six-cross density with its two inserted anchors first and
the same four actual coefficient variables afterward. -/
def harmonicCrossSixCylinder
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (b : (ℍ × ℍ) × ((ℍ × ℍ) × (ℍ × ℍ))) : ℂ :=
  sesquilinearIntegrand (NativeHarmonicBeltrami.coefficient R p u)
    (NativeHarmonicBeltrami.coefficient R p v) b.1.1 b.1.2 b.2.1.2 b.2.1.1 *
      conj (sesquilinearIntegrand (NativeHarmonicBeltrami.coefficient R p s)
        (NativeHarmonicBeltrami.coefficient R p w) b.1.1 b.1.2 b.2.2.1 b.2.2.2)

private def harmonicCrossSixCycle
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas) (a : CrossCycleSix) : ℂ :=
  harmonicCrossSixCylinder R p u v w s
    ((a.2.1.1.1, a.2.2.1), ((a.2.2.2, a.1), (a.2.1.1.2, a.2.1.2)))

private theorem harmonicCrossSixCycle_pullback
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    harmonicCrossSixCycle R p u v w s ∘ crossRawSixMap = harmonicCrossSixCylinder R p u v w s := by
  funext b
  rfl

include hp in
private theorem harmonicCrossSixCycle_measurable
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    Measurable (harmonicCrossSixCycle R p u v w s) := by
  have hu := (NativeHarmonicBeltrami.coefficient_continuous R p hp u).measurable
  have hv := (NativeHarmonicBeltrami.coefficient_continuous R p hp v).measurable
  have hw := (NativeHarmonicBeltrami.coefficient_continuous R p hp w).measurable
  have hs := (NativeHarmonicBeltrami.coefficient_continuous R p hp s).measurable
  unfold harmonicCrossSixCycle harmonicCrossSixCylinder sesquilinearIntegrand cauchySquare
  fun_prop

include hp in
private theorem harmonicCrossSixCycle_root_bound
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℍ,
      Integrable (fun a : CrossCycleFive => harmonicCrossSixCycle R p u v w s (x, a))
        cycleFiveArea ∧
      (∫ a : CrossCycleFive, ‖harmonicCrossSixCycle R p u v w s (x, a)‖ ∂cycleFiveArea) ≤
        M * (x.im ^ 2)⁻¹ := by
  obtain ⟨C, hC, hb⟩ := invariantFour_coefficients_bound R p hp u v w s
  refine ⟨C * cycleMass ^ 4 * Real.pi / 4, by positivity, ?_⟩
  apply invariantCycle_root_bound _ (harmonicCrossSixCycle_measurable R p hp u v w s) C hC
  intro x a
  let K : ℂ := cauchySquare (conj (x : ℂ)) a.1.1.1 *
    cauchySquare (conj (x : ℂ)) a.2.2 *
    cauchySquare a.2.2 (conj (a.2.1 : ℂ)) *
    conj (cauchySquare (conj (a.1.1.2 : ℂ)) a.1.1.1 *
      cauchySquare (conj (a.1.1.2 : ℂ)) a.1.2 *
      cauchySquare a.1.2 (conj (a.2.1 : ℂ)))
  have hK : ‖K‖ = cycleSixNorm x a := by
    simp only [K, norm_mul, Complex.norm_conj, cycle_lower_norm]
    change cycleKernel x a.1.1.1 * cycleKernel x a.2.2 * cycleKernel a.2.2 a.2.1 *
      (cycleKernel a.1.1.2 a.1.1.1 * cycleKernel a.1.1.2 a.1.2 *
        cycleKernel a.1.2 a.2.1) = _
    rw [cycleKernel_symm x a.2.2, cycleKernel_symm a.2.2 a.2.1,
      cycleKernel_symm a.1.1.2 a.1.1.1]
    unfold cycleSixNorm
    ring
  have heq : harmonicCrossSixCycle R p u v w s (x, a) = K *
      (NativeHarmonicBeltrami.coefficient R p u a.2.2 *
        conj (NativeHarmonicBeltrami.coefficient R p v x) *
        NativeHarmonicBeltrami.coefficient R p w a.1.1.2 *
        conj (NativeHarmonicBeltrami.coefficient R p s a.1.2)) := by
    simp only [harmonicCrossSixCycle, harmonicCrossSixCylinder, sesquilinearIntegrand,
      map_mul, Complex.conj_conj, K]
    ring
  rw [heq, norm_mul, hK]
  exact (mul_le_mul_of_nonneg_left (hb _ _ _ _)
    (by unfold cycleSixNorm cycleKernel; positivity)).trans_eq (mul_comm _ _)

private def crossRawSixKernel (ζ z η ξ ρ σ : ℍ) : ℂ :=
  cauchySquare (conj (ξ : ℂ)) ζ * cauchySquare (conj (ξ : ℂ)) η *
    cauchySquare η (conj (z : ℂ)) *
      conj (cauchySquare (conj (ρ : ℂ)) ζ * cauchySquare (conj (ρ : ℂ)) σ *
        cauchySquare σ (conj (z : ℂ)))

private theorem crossRawSix_kernel_scalar
    (dζ dz dη dξ dρ dσ k₁ k₂ k₃ k₄ k₅ k₆ : ℂ) :
    (conj dξ ^ 2 * dζ ^ 2 * k₁) * (conj dξ ^ 2 * dη ^ 2 * k₂) *
      (dη ^ 2 * conj dz ^ 2 * k₃) *
      conj ((conj dρ ^ 2 * dζ ^ 2 * k₄) * (conj dρ ^ 2 * dσ ^ 2 * k₅) *
        (dσ ^ 2 * conj dz ^ 2 * k₆)) =
      invariantSixDeckFactor dζ dz dη dξ dρ dσ * (k₁ * k₂ * k₃ * conj (k₄ * k₅ * k₆)) := by
  simp only [invariantSixDeckFactor, map_mul, map_pow, Complex.conj_conj]
  ring

private theorem crossRawSixKernel_deck (γ : Deck) (ζ z η ξ ρ σ : ℍ) :
    crossRawSixKernel (γ • ζ) (γ • z) (γ • η) (γ • ξ) (γ • ρ) (γ • σ) =
      invariantSixDeckFactor (denominator γ ζ) (denominator γ z) (denominator γ η)
        (denominator γ ξ) (denominator γ ρ) (denominator γ σ) * crossRawSixKernel ζ z η ξ ρ σ := by
  unfold crossRawSixKernel
  rw [cauchySquare_cross_smul γ ξ ζ, cauchySquare_cross_smul γ ξ η,
    cauchySquare_lower_smul γ η z, cauchySquare_cross_smul γ ρ ζ,
    cauchySquare_cross_smul γ ρ σ, cauchySquare_lower_smul γ σ z]
  exact crossRawSix_kernel_scalar
    (denominator γ ζ) (denominator γ z) (denominator γ η)
    (denominator γ ξ) (denominator γ ρ) (denominator γ σ)
    (cauchySquare (conj (ξ : ℂ)) ζ) (cauchySquare (conj (ξ : ℂ)) η)
    (cauchySquare η (conj (z : ℂ))) (cauchySquare (conj (ρ : ℂ)) ζ)
    (cauchySquare (conj (ρ : ℂ)) σ) (cauchySquare σ (conj (z : ℂ)))

include hp in
private theorem harmonicCrossSixCoefficients_deck
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (γ : Deck) (hγ : γ ∈ Γ) (ζ z η ξ ρ σ : ℍ) :
    invariantSixHeight false ((γ • ζ : ℍ).im : ℂ) ((γ • z : ℍ).im : ℂ)
        ((γ • η : ℍ).im : ℂ) ((γ • ξ : ℍ).im : ℂ)
        ((γ • ρ : ℍ).im : ℂ) ((γ • σ : ℍ).im : ℂ) *
      (crossRawSixKernel (γ • ζ) (γ • z) (γ • η) (γ • ξ) (γ • ρ) (γ • σ) *
        NativeHarmonicBeltrami.coefficient R p u (γ • η) *
        conj (NativeHarmonicBeltrami.coefficient R p v (γ • ξ)) *
        NativeHarmonicBeltrami.coefficient R p w (γ • ρ) *
        conj (NativeHarmonicBeltrami.coefficient R p s (γ • σ))) =
    invariantSixHeight false (ζ.im : ℂ) (z.im : ℂ) (η.im : ℂ) (ξ.im : ℂ) (ρ.im : ℂ) (σ.im : ℂ) *
      (crossRawSixKernel ζ z η ξ ρ σ * NativeHarmonicBeltrami.coefficient R p u η *
        conj (NativeHarmonicBeltrami.coefficient R p v ξ) *
        NativeHarmonicBeltrami.coefficient R p w ρ *
        conj (NativeHarmonicBeltrami.coefficient R p s σ)) := by
  rw [crossRawSixKernel_deck, cycle_height_deck, cycle_height_deck, cycle_height_deck,
    cycle_height_deck, cycle_height_deck, cycle_height_deck,
    cycle_harmonic_coefficient_deck R p hp u γ hγ η,
    cycle_harmonic_coefficient_deck R p hp v γ hγ ξ,
    cycle_harmonic_coefficient_deck R p hp w γ hγ ρ,
    cycle_harmonic_coefficient_deck R p hp s γ hγ σ]
  exact invariantSix_density_scalar false
    (ζ.im : ℂ) (z.im : ℂ) (η.im : ℂ) (ξ.im : ℂ) (ρ.im : ℂ) (σ.im : ℂ)
    (denominator γ ζ) (denominator γ z) (denominator γ η)
    (denominator γ ξ) (denominator γ ρ) (denominator γ σ)
    (crossRawSixKernel ζ z η ξ ρ σ) (NativeHarmonicBeltrami.coefficient R p u η)
    (NativeHarmonicBeltrami.coefficient R p v ξ) (NativeHarmonicBeltrami.coefficient R p w ρ)
    (NativeHarmonicBeltrami.coefficient R p s σ)
    (denominator_ne_zero γ ζ) (denominator_ne_zero γ z) (denominator_ne_zero γ η)
    (denominator_ne_zero γ ξ) (denominator_ne_zero γ ρ) (denominator_ne_zero γ σ)
    (cycle_denominator_conj_ne_zero γ ζ) (cycle_denominator_conj_ne_zero γ z)
    (cycle_denominator_conj_ne_zero γ η) (cycle_denominator_conj_ne_zero γ ξ)
    (cycle_denominator_conj_ne_zero γ ρ) (cycle_denominator_conj_ne_zero γ σ)

include hp in
private theorem harmonicCrossSixCycle_density_deck
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (γ : Deck) (hγ : γ ∈ Γ) (a : CrossCycleSix) :
    invariantCutSixDensity (harmonicCrossSixCycle R p u v w s) (γ • a) =
      invariantCutSixDensity (harmonicCrossSixCycle R p u v w s) a := by
  rcases a with ⟨ξ, ⟨⟨⟨ζ, ρ⟩, σ⟩, ⟨z, η⟩⟩⟩
  change invariantCutSixDensity (harmonicCrossSixCycle R p u v w s)
    ((γ • ξ, (((γ • ζ, γ • ρ), γ • σ), (γ • z, γ • η))) : CrossCycleSix) = _
  have h := harmonicCrossSixCoefficients_deck R p hp u v w s γ hγ ζ z η ξ ρ σ
  convert h using 1 <;>
    dsimp only [invariantCutSixDensity, harmonicCrossSixCycle, harmonicCrossSixCylinder,
      sesquilinearIntegrand, invariantSixHeight, crossRawSixKernel] <;>
    simp only [Bool.false_eq_true, ↓reduceIte, map_mul, Complex.conj_conj] <;> ring

private theorem harmonicCrossSixCylinder_inserted_composition
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas) (a : CrossRawFour) :
    Integrable (fun q : ℍ × ℍ => harmonicCrossSixCylinder R p u v w s (q, a))
        crossRawInsertedArea ∧
      (∫ q : ℍ × ℍ, harmonicCrossSixCylinder R p u v w s (q, a) ∂crossRawInsertedArea) =
        (Real.pi : ℂ) ^ 2 * harmonicCrossRawBFour R p u v w s a := by
  let f : ℍ → ℂ := fun ζ => cauchySquare (conj (ζ : ℂ)) a.2.1 *
    cauchySquare ζ (conj (a.1.2 : ℂ))
  let g : ℍ → ℂ := fun z => cauchySquare (conj (z : ℂ)) a.1.1 *
    cauchySquare z (conj (a.2.2 : ℂ))
  let C : ℂ := cauchySquare (conj (a.2.2 : ℂ)) a.2.1 *
    cauchySquare a.1.1 (conj (a.1.2 : ℂ)) *
    NativeHarmonicBeltrami.coefficient R p u a.1.1 *
    conj (NativeHarmonicBeltrami.coefficient R p v a.1.2) *
    NativeHarmonicBeltrami.coefficient R p w a.2.1 *
    conj (NativeHarmonicBeltrami.coefficient R p s a.2.2)
  have hf := crossRaw_upper_composition a.2.1 a.1.2
  have hg := crossRaw_upper_composition a.1.1 a.2.2
  have heq (q : ℍ × ℍ) : harmonicCrossSixCylinder R p u v w s (q, a) =
      C * (f q.1 * g q.2) := by
    simp only [harmonicCrossSixCylinder, sesquilinearIntegrand, C, f, g, map_mul,
      crossRaw_square_conj, Complex.conj_conj]
    rw [crossRaw_square_swap (conj (a.1.2 : ℂ)) (q.1 : ℂ),
      crossRaw_square_swap (conj (a.1.2 : ℂ)) (a.1.1 : ℂ),
      crossRaw_square_swap (a.1.1 : ℂ) (conj (q.2 : ℂ)),
      crossRaw_square_swap (a.2.1 : ℂ) (conj (q.1 : ℂ)),
      crossRaw_square_swap (a.2.1 : ℂ) (conj (a.2.2 : ℂ)),
      crossRaw_square_swap (conj (a.2.2 : ℂ)) (q.2 : ℂ)]
    ring
  have hi : Integrable (fun q : ℍ × ℍ => C * (f q.1 * g q.2)) crossRawInsertedArea :=
    (hf.1.mul_prod hg.1).const_mul C
  refine ⟨hi.congr (Eventually.of_forall fun q => (heq q).symm), ?_⟩
  calc
    _ = C * ∫ q : ℍ × ℍ, f q.1 * g q.2 ∂crossRawInsertedArea := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall heq)
    _ = C * ((∫ ζ : ℍ, f ζ ∂flatArea) * ∫ z : ℍ, g z ∂flatArea) := by
      change C * (∫ q : ℍ × ℍ, f q.1 * g q.2 ∂(flatArea.prod flatArea)) = _
      rw [integral_prod_mul]
    _ = C * ((-(Real.pi : ℂ) * cauchySquare a.2.1 (conj (a.1.2 : ℂ))) *
        (-(Real.pi : ℂ) * cauchySquare a.1.1 (conj (a.2.2 : ℂ)))) := by
      rw [hf.2, hg.2]
    _ = _ := by
      unfold harmonicCrossRawBFour C
      rw [crossRaw_square_swap (a.1.1 : ℂ) (conj (a.2.2 : ℂ))]
      ring

include hp in
private theorem harmonicCrossSixCylinder_grouped
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas) (ζ z : ℍ) :
    Integrable (fun a : CrossRawFour => harmonicCrossSixCylinder R p u v w s ((ζ, z), a))
        crossRawFourArea ∧
      (∫ a : CrossRawFour, harmonicCrossSixCylinder R p u v w s ((ζ, z), a) ∂crossRawFourArea) =
        sesquilinear (NativeHarmonicBeltrami.coefficient R p u)
          (NativeHarmonicBeltrami.coefficient R p v) ζ z *
        conj (sesquilinear (NativeHarmonicBeltrami.coefficient R p s)
          (NativeHarmonicBeltrami.coefficient R p w) ζ z) := by
  let f : ℍ × ℍ → ℂ := fun a => sesquilinearIntegrand
    (NativeHarmonicBeltrami.coefficient R p u) (NativeHarmonicBeltrami.coefficient R p v)
      ζ z a.2 a.1
  let g : ℍ × ℍ → ℂ := fun a => sesquilinearIntegrand
    (NativeHarmonicBeltrami.coefficient R p s) (NativeHarmonicBeltrami.coefficient R p w)
      ζ z a.1 a.2
  have hswap := Measure.measurePreserving_swap (μ := flatArea) (ν := flatArea)
  have hfu := harmonicMixed_joint_integrable R p hp u v ζ z
  have hf : Integrable f (flatArea.prod flatArea) :=
    hswap.integrable_comp_of_integrable hfu
  have hg : Integrable g (flatArea.prod flatArea) :=
    harmonicMixed_joint_integrable R p hp s w ζ z
  have hfi : (∫ a : ℍ × ℍ, f a ∂(flatArea.prod flatArea)) =
      sesquilinear (NativeHarmonicBeltrami.coefficient R p u)
        (NativeHarmonicBeltrami.coefficient R p v) ζ z := by
    exact (hswap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding _).trans
      (integral_prod _ hfu)
  have hgi : (∫ a : ℍ × ℍ, g a ∂(flatArea.prod flatArea)) =
      sesquilinear (NativeHarmonicBeltrami.coefficient R p s)
        (NativeHarmonicBeltrami.coefficient R p w) ζ z := integral_prod _ hg
  refine ⟨hf.mul_prod (Complex.conjCLE.toContinuousLinearMap.integrable_comp hg), ?_⟩
  change (∫ a : (ℍ × ℍ) × (ℍ × ℍ), f a.1 * conj (g a.2)
    ∂((flatArea.prod flatArea).prod (flatArea.prod flatArea))) = _
  rw [integral_prod_mul f (fun a : ℍ × ℍ => conj (g a)), integral_conj, hfi, hgi]

variable (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)

include hp hF in
/-- The ordinary first six-cross density has equal absolute integrals on
the same original coefficient cylinder and on the inserted anchor cylinder. -/
theorem harmonicCrossSixCylinder_domain_exchange
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    IntegrableOn (harmonicCrossSixCylinder R p u v w s)
        {b : (ℍ × ℍ) × ((ℍ × ℍ) × (ℍ × ℍ)) | b.2.1.2 ∈ F}
        ((flatArea.prod flatArea).prod ((flatArea.prod flatArea).prod (flatArea.prod flatArea))) ∧
      IntegrableOn (harmonicCrossSixCylinder R p u v w s)
        {b : (ℍ × ℍ) × ((ℍ × ℍ) × (ℍ × ℍ)) | b.1.1 ∈ F}
        ((flatArea.prod flatArea).prod ((flatArea.prod flatArea).prod (flatArea.prod flatArea))) ∧
      (∫ b in {b : (ℍ × ℍ) × ((ℍ × ℍ) × (ℍ × ℍ)) | b.2.1.2 ∈ F},
        harmonicCrossSixCylinder R p u v w s b
          ∂((flatArea.prod flatArea).prod ((flatArea.prod flatArea).prod (flatArea.prod flatArea)))) =
      ∫ b in {b : (ℍ × ℍ) × ((ℍ × ℍ) × (ℍ × ℍ)) | b.1.1 ∈ F},
        harmonicCrossSixCylinder R p u v w s b
          ∂((flatArea.prod flatArea).prod ((flatArea.prod flatArea).prod (flatArea.prod flatArea))) := by
  let f := harmonicCrossSixCycle R p u v w s
  obtain ⟨M, _hM, hb⟩ := harmonicCrossSixCycle_root_bound R p hp u v w s
  have hfirst := invariantCycle_integrable_original_region R p hp P F hF f
    (harmonicCrossSixCycle_measurable R p hp u v w s) M hb
  have hd := invariantCycle_domain_exchange P F hF false f
    (harmonicCrossSixCycle_density_deck R p hp u v w s) hfirst
  have hfun := harmonicCrossSixCycle_pullback R p u v w s
  have hmp := crossRawSixMap_measurePreserving
  have ho : crossRawSixMap ⁻¹' {a : CrossCycleSix | a.1 ∈ F} =
      {b : CrossRawCylinder | b.2.1.2 ∈ F} := rfl
  have hi : crossRawSixMap ⁻¹' {a : CrossCycleSix | invariantInsertedPoint false a ∈ F} =
      {b : CrossRawCylinder | b.1.1 ∈ F} := rfl
  have h₀ := (hmp.integrableOn_comp_preimage crossRawSixMap.measurableEmbedding).mpr hd.1
  have h₁ := (hmp.integrableOn_comp_preimage crossRawSixMap.measurableEmbedding).mpr hd.2.1
  change IntegrableOn (f ∘ crossRawSixMap) _ _ at h₀ h₁
  rw [ho, show f ∘ crossRawSixMap = harmonicCrossSixCylinder R p u v w s from hfun] at h₀
  rw [hi, show f ∘ crossRawSixMap = harmonicCrossSixCylinder R p u v w s from hfun] at h₁
  have he₀ := hmp.setIntegral_preimage_emb crossRawSixMap.measurableEmbedding f
    {a : CrossCycleSix | a.1 ∈ F}
  have he₁ := hmp.setIntegral_preimage_emb crossRawSixMap.measurableEmbedding f
    {a : CrossCycleSix | invariantInsertedPoint false a ∈ F}
  change (∫ b in crossRawSixMap ⁻¹' {a : CrossCycleSix | a.1 ∈ F},
    (f ∘ crossRawSixMap) b ∂crossRawCylinderArea) = _ at he₀
  change (∫ b in crossRawSixMap ⁻¹' {a : CrossCycleSix | invariantInsertedPoint false a ∈ F},
    (f ∘ crossRawSixMap) b ∂crossRawCylinderArea) = _ at he₁
  rw [ho, show f ∘ crossRawSixMap = harmonicCrossSixCylinder R p u v w s from hfun] at he₀
  rw [hi, show f ∘ crossRawSixMap = harmonicCrossSixCylinder R p u v w s from hfun] at he₁
  exact ⟨h₀, h₁, he₀.trans (hd.2.2.trans he₁.symm)⟩

include hp hF in
/-- The original ordinary first four-kernel term is absolutely integrable
with `xi ∈ F`. Two cross compositions and the same genuine domain transfer
give exactly positive pi squared times that raw integral as the first mixed
source-kernel group on the inserted anchor cylinder. -/
theorem harmonicCrossRawBFour_integral_eq_source_product
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    let product : ℍ × ℍ → ℂ := fun q =>
      sesquilinear (NativeHarmonicBeltrami.coefficient R p u)
        (NativeHarmonicBeltrami.coefficient R p v) q.1 q.2 *
      conj (sesquilinear (NativeHarmonicBeltrami.coefficient R p s)
        (NativeHarmonicBeltrami.coefficient R p w) q.1 q.2)
    IntegrableOn (harmonicCrossRawBFour R p u v w s)
        {a : (ℍ × ℍ) × (ℍ × ℍ) | a.1.2 ∈ F}
        ((flatArea.prod flatArea).prod (flatArea.prod flatArea)) ∧
      Integrable product ((flatArea.restrict F).prod flatArea) ∧
      (Real.pi : ℂ) ^ 2 *
        (∫ a in {a : (ℍ × ℍ) × (ℍ × ℍ) | a.1.2 ∈ F},
          harmonicCrossRawBFour R p u v w s a
            ∂((flatArea.prod flatArea).prod (flatArea.prod flatArea))) =
        ∫ ζ in F, ∫ z : ℍ, product (ζ, z) ∂flatArea ∂flatArea := by
  dsimp only
  let f := harmonicCrossSixCylinder R p u v w s
  let raw := harmonicCrossRawBFour R p u v w s
  let S : Set CrossRawFour := {a | a.1.2 ∈ F}
  let product : ℍ × ℍ → ℂ := fun q =>
    sesquilinear (NativeHarmonicBeltrami.coefficient R p u)
      (NativeHarmonicBeltrami.coefficient R p v) q.1 q.2 *
    conj (sesquilinear (NativeHarmonicBeltrami.coefficient R p s)
      (NativeHarmonicBeltrami.coefficient R p w) q.1 q.2)
  have hd := harmonicCrossSixCylinder_domain_exchange R p hp P F hF u v w s
  have hswap := Measure.measurePreserving_swap (μ := crossRawFourArea) (ν := crossRawInsertedArea)
  have hpre : Prod.swap ⁻¹' {b : CrossRawCylinder | b.2.1.2 ∈ F} =
      S ×ˢ (univ : Set (ℍ × ℍ)) := by
    ext c
    simp only [S, mem_preimage, Prod.swap, mem_ofPred_eq, mem_prod, mem_univ, and_true]
  have hi := (hswap.integrableOn_comp_preimage MeasurableEquiv.prodComm.measurableEmbedding).mpr hd.1
  rw [hpre] at hi
  have hjoint : Integrable (fun c : CrossRawFour × (ℍ × ℍ) => f (c.2, c.1))
      ((crossRawFourArea.restrict S).prod crossRawInsertedArea) := by
    change IntegrableOn (fun c : CrossRawFour × (ℍ × ℍ) => f (c.2, c.1))
      (S ×ˢ univ) (crossRawFourArea.prod crossRawInsertedArea) at hi
    unfold IntegrableOn at hi
    rw [← Measure.prod_restrict, Measure.restrict_univ] at hi
    exact hi
  have hmarg : Integrable (fun a : CrossRawFour => (Real.pi : ℂ) ^ 2 * raw a)
      (crossRawFourArea.restrict S) :=
    hjoint.integral_prod_left.congr (Eventually.of_forall fun a =>
      (harmonicCrossSixCylinder_inserted_composition R p u v w s a).2)
  have hπ : (Real.pi : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hraw : IntegrableOn raw S crossRawFourArea := by
    refine (hmarg.const_mul (((Real.pi : ℂ) ^ 2)⁻¹)).congr (Eventually.of_forall fun a => ?_)
    change ((Real.pi : ℂ) ^ 2)⁻¹ * ((Real.pi : ℂ) ^ 2 * raw a) = raw a
    rw [← mul_assoc, inv_mul_cancel₀ hπ, one_mul]
  have hrawValue : (Real.pi : ℂ) ^ 2 * (∫ a in S, raw a ∂crossRawFourArea) =
      ∫ b in {b : CrossRawCylinder | b.2.1.2 ∈ F}, f b ∂crossRawCylinderArea := by
    have he := hswap.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding f
      {b : CrossRawCylinder | b.2.1.2 ∈ F}
    rw [hpre] at he
    calc
      _ = ∫ a in S, (Real.pi : ℂ) ^ 2 * raw a ∂crossRawFourArea :=
        (integral_const_mul _ _).symm
      _ = ∫ a in S, ∫ q : ℍ × ℍ, f (q, a) ∂crossRawInsertedArea ∂crossRawFourArea := by
        exact integral_congr_ae (Eventually.of_forall fun a =>
          (harmonicCrossSixCylinder_inserted_composition R p u v w s a).2.symm)
      _ = ∫ c : CrossRawFour × (ℍ × ℍ), f (c.2, c.1)
          ∂((crossRawFourArea.restrict S).prod crossRawInsertedArea) := (integral_prod _ hjoint).symm
      _ = ∫ c in S ×ˢ (univ : Set (ℍ × ℍ)), f (c.2, c.1)
          ∂(crossRawFourArea.prod crossRawInsertedArea) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      _ = _ := he
  have hmeasure : crossRawCylinderArea.restrict {b : CrossRawCylinder | b.1.1 ∈ F} =
      (((flatArea.restrict F).prod flatArea).prod crossRawFourArea) := by
    have hset : {b : CrossRawCylinder | b.1.1 ∈ F} =
        (F ×ˢ (univ : Set ℍ)) ×ˢ (univ : Set CrossRawFour) := by
      ext b
      simp only [mem_ofPred_eq, mem_prod, mem_univ, and_true]
    change ((flatArea.prod flatArea).prod crossRawFourArea).restrict _ = _
    rw [hset, ← Measure.prod_restrict, Measure.restrict_univ,
      ← Measure.prod_restrict, Measure.restrict_univ]
  have hgroupJoint : Integrable f (((flatArea.restrict F).prod flatArea).prod crossRawFourArea) := by
    have hi := hd.2.1
    change Integrable f (crossRawCylinderArea.restrict {b : CrossRawCylinder | b.1.1 ∈ F}) at hi
    rw [hmeasure] at hi
    exact hi
  have hg (q : ℍ × ℍ) : (∫ a : CrossRawFour, f (q, a) ∂crossRawFourArea) = product q :=
    (harmonicCrossSixCylinder_grouped R p hp u v w s q.1 q.2).2
  have hprod : Integrable product ((flatArea.restrict F).prod flatArea) :=
    hgroupJoint.integral_prod_left.congr (Eventually.of_forall hg)
  refine ⟨hraw, hprod, hrawValue.trans ?_⟩
  calc
    _ = ∫ b in {b : CrossRawCylinder | b.1.1 ∈ F}, f b ∂crossRawCylinderArea := hd.2.2
    _ = ∫ b : CrossRawCylinder, f b
        ∂(((flatArea.restrict F).prod flatArea).prod crossRawFourArea) := by rw [hmeasure]
    _ = ∫ q : ℍ × ℍ, ∫ a : CrossRawFour, f (q, a) ∂crossRawFourArea
        ∂((flatArea.restrict F).prod flatArea) := integral_prod f hgroupJoint
    _ = ∫ q : ℍ × ℍ, product q ∂((flatArea.restrict F).prod flatArea) :=
      integral_congr_ae (Eventually.of_forall hg)
    _ = _ := integral_prod product hprod

end LowDimensionalTopology.Geometry.Teichmuller.WeilPetersson.SourceKernel
