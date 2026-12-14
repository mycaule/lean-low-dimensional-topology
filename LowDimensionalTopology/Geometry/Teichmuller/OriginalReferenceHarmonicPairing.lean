module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalReferenceBersRecentring
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMirrorReferenceBersDerivative
public import LowDimensionalTopology.Geometry.Teichmuller.MarkingHarmonicNaturalityProof
public import LowDimensionalTopology.Geometry.Teichmuller.BeltramiHermitianRealMobius

/-!
# The actual conformal reference change preserves the harmonic pairing

The original zero-reference derivative square and the derived recentering
postnormalizer give the literal harmonic pullback in every compatible
direction. Its two phases cancel in the existing Petersson integral on
the corresponding genuine preimage fundamental region.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport

open Surfaces GammaMeasurableBeltrami BersWeighted TeichmullerSpace

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ClosedRiemannSurface X) (R1 : ClosedRiemannSurface Y)
    {Γ Γ1 : Subgroup Deck} {p : ℍ → X} {p1 : ℍ → Y}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    (hp1 : let := R1.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ1 p1)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) (hgenus1 : R1.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hΓ1 : LiZhongQC.IsFuchsian Γ1)
    (e : X ≃ₜ Y)
    (he : let := R.toRiemannAtlas.toChartedSpace
      let := R1.toRiemannAtlas.toChartedSpace; LiZhongQC.IsQCRS e)
    (w : ℍ ≃ₜ ℍ) (hw : LiZhongQC.IsLift p p1 e w) (M : Deck)
    (hM : ∀ τ : ℍ, normalizedUpperEquiv (zeroCoefficient Γ) τ = M • w τ)
    (ν : Ball Γ)

include hg he

/-- The actual conformal reference derivative transports every original
harmonic coefficient by its derived inverse postnormalizer. -/
theorem givenReference_zero_harmonic_pullback :
    let := R.toRiemannAtlas.toChartedSpace
    let := R1.toRiemannAtlas.toChartedSpace
    let E0 := givenLiftCoefficientIsometry hp hp1 hΓ e w hw (zeroCoefficient Γ) M hM
    let κ := givenReferenceChangedBall hp hp1 hΓ e w hw (zeroCoefficient Γ) M hM ν
    let D := E0.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (gammaTranslationDerivativeAt hΓ (zeroCoefficient Γ) ν)
    ∃ α : Deck, (∀ z : ℍ, normalizedUpperEquiv κ z =
        α • normalizedUpperEquiv ν (w.symm z)) ∧
      ∀ (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map Hyperbolic.realSLMobius))
        (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
        (P1 : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ1 κ).map Hyperbolic.realSLMobius))
        (F1 : Set ℍ) (hF1 : Fuchsian.IsHalfPlaneFundamentalRegion P1 F1)
        (δ : GammaMeasurableBeltrami.Space Γ),
        (NativePetersson.harmonicProjection (deformedNativeSurface R1 hgenus1 hΓ1 hp1 κ) P1
          (deformedTargetCover R1 hgenus1 hΓ1 hp1 κ)
          (deformedNativeSurface_uniformization R1 hgenus1 hΓ1 hp1 κ) F1 hF1
          (gammaDerivative hΓ1 κ (D δ))).val =
        GammaMeasurableBeltrami.pullback α⁻¹
          (NativePetersson.harmonicProjection (deformedNativeSurface R hgenus hΓ hp ν) P
            (deformedTargetCover R hgenus hΓ hp ν)
            (deformedNativeSurface_uniformization R hgenus hΓ hp ν) F hF
            (gammaDerivative hΓ ν δ)).val := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R1.toRiemannAtlas.toChartedSpace
  let E0 := givenLiftCoefficientIsometry hp hp1 hΓ e w hw (zeroCoefficient Γ) M hM
  let κ := givenReferenceChangedBall hp hp1 hΓ e w hw (zeroCoefficient Γ) M hM ν
  let D := E0.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (gammaTranslationDerivativeAt hΓ (zeroCoefficient Γ) ν)
  let G := givenReferenceBersMap hp hp1 hΓ e w hw (zeroCoefficient Γ) M hM
  obtain ⟨α, hα, _, haw⟩ := givenReferenceBersMap_recentringDerivative
    R R1 hp hp1 hg hgenus hΓ hΓ1 e he w hw (zeroCoefficient Γ) M hM hgenus1 ν
  have hsq := givenReferenceBersMap_zero_derivative_square
    R R1 hg hgenus hgenus1 hΓ hΓ1 hp hp1 e w hw M hM ν
  refine ⟨α, hα, ?_⟩
  intro P F hF P1 F1 hF1 δ
  have hDB := congrArg
    (fun L : GammaMeasurableBeltrami.Space Γ →L[ℂ] Automorphic Γ1 => L δ) hsq.1
  change fderiv ℂ G (baseBersValue hΓ ν) (nonzeroBersDerivative R hp hg hgenus hΓ ν δ) =
    nonzeroBersDerivative R1 hp1 hg hgenus1 hΓ1 κ (D δ) at hDB
  have hc := congrArg
    (fun L : GammaMeasurableBeltrami.Space Γ →L[ℂ] Automorphic (deformedGroup hΓ ν) => L δ)
    (nonzeroBersDerivative_commutation R hp hg hgenus hΓ ν)
  change (inverseBersDerivativeEquiv R hp hg hgenus hΓ ν).symm
      (nonzeroBersDerivative R hp hg hgenus hΓ ν δ) =
    automorphicIntegralOperator (deformedGroup_spec hΓ ν).1 (gammaDerivative hΓ ν δ) at hc
  have hc1 := congrArg
    (fun L : GammaMeasurableBeltrami.Space Γ1 →L[ℂ] Automorphic (deformedGroup hΓ1 κ) => L (D δ))
    (nonzeroBersDerivative_commutation R1 hp1 hg hgenus1 hΓ1 κ)
  change (inverseBersDerivativeEquiv R1 hp1 hg hgenus1 hΓ1 κ).symm
      (nonzeroBersDerivative R1 hp1 hg hgenus1 hΓ1 κ (D δ)) =
    automorphicIntegralOperator (deformedGroup_spec hΓ1 κ).1 (gammaDerivative hΓ1 κ (D δ)) at hc1
  rw [NativePetersson.harmonicProjection_eq_ahlforsWeill_integral
    (deformedNativeSurface R1 hgenus1 hΓ1 hp1 κ) P1 (deformedTargetCover R1 hgenus1 hΓ1 hp1 κ)
    (deformedNativeSurface_uniformization R1 hgenus1 hΓ1 hp1 κ) F1 hF1
    (deformedGroup_spec hΓ1 κ).1 (gammaDerivative hΓ1 κ (D δ)),
    NativePetersson.harmonicProjection_eq_ahlforsWeill_integral
    (deformedNativeSurface R hgenus hΓ hp ν) P (deformedTargetCover R hgenus hΓ hp ν)
    (deformedNativeSurface_uniformization R hgenus hΓ hp ν) F hF
    (deformedGroup_spec hΓ ν).1 (gammaDerivative hΓ ν δ), ← hc1, ← hc, ← hDB]
  exact haw (nonzeroBersDerivative R hp hg hgenus hΓ ν δ)

/-- The same actual reference derivative preserves the literal Hermitian
pairing on a derived genuine target region, for every pair of directions. -/
theorem givenReference_zero_harmonic_pairing :
    let := R.toRiemannAtlas.toChartedSpace
    let := R1.toRiemannAtlas.toChartedSpace
    let E0 := givenLiftCoefficientIsometry hp hp1 hΓ e w hw (zeroCoefficient Γ) M hM
    let κ := givenReferenceChangedBall hp hp1 hΓ e w hw (zeroCoefficient Γ) M hM ν
    let D := E0.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (gammaTranslationDerivativeAt hΓ (zeroCoefficient Γ) ν)
    ∃ α : Deck, (∀ z : ℍ, normalizedUpperEquiv κ z =
        α • normalizedUpperEquiv ν (w.symm z)) ∧
      ∀ (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map Hyperbolic.realSLMobius))
        (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F),
        ∃ (P1 : Fuchsian.HalfPlaneFuchsianGroup
            ((deformedGroup hΓ1 κ).map Hyperbolic.realSLMobius))
          (hF1 : Fuchsian.IsHalfPlaneFundamentalRegion P1 ((fun z : ℍ => α⁻¹ • z) ⁻¹' F)),
          ∀ δ η : GammaMeasurableBeltrami.Space Γ,
            WeilPetersson.beltramiPairing ((fun z : ℍ => α⁻¹ • z) ⁻¹' F)
              (NativePetersson.harmonicProjection (deformedNativeSurface R1 hgenus1 hΓ1 hp1 κ) P1
                (deformedTargetCover R1 hgenus1 hΓ1 hp1 κ)
                (deformedNativeSurface_uniformization R1 hgenus1 hΓ1 hp1 κ)
                ((fun z : ℍ => α⁻¹ • z) ⁻¹' F) hF1 (gammaDerivative hΓ1 κ (D δ))).val
              (NativePetersson.harmonicProjection (deformedNativeSurface R1 hgenus1 hΓ1 hp1 κ) P1
                (deformedTargetCover R1 hgenus1 hΓ1 hp1 κ)
                (deformedNativeSurface_uniformization R1 hgenus1 hΓ1 hp1 κ)
                ((fun z : ℍ => α⁻¹ • z) ⁻¹' F) hF1 (gammaDerivative hΓ1 κ (D η))).val =
            WeilPetersson.beltramiPairing F
              (NativePetersson.harmonicProjection (deformedNativeSurface R hgenus hΓ hp ν) P
                (deformedTargetCover R hgenus hΓ hp ν)
                (deformedNativeSurface_uniformization R hgenus hΓ hp ν) F hF
                (gammaDerivative hΓ ν δ)).val
              (NativePetersson.harmonicProjection (deformedNativeSurface R hgenus hΓ hp ν) P
                (deformedTargetCover R hgenus hΓ hp ν)
                (deformedNativeSurface_uniformization R hgenus hΓ hp ν) F hF
                (gammaDerivative hΓ ν η)).val := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R1.toRiemannAtlas.toChartedSpace
  let κ := givenReferenceChangedBall hp hp1 hΓ e w hw (zeroCoefficient Γ) M hM ν
  obtain ⟨α, hα, hH⟩ := givenReference_zero_harmonic_pullback
    R R1 hp hp1 hg hgenus hgenus1 hΓ hΓ1 e he w hw M hM ν
  refine ⟨α, hα, ?_⟩
  intro P F hF
  let P1 := sourceHalfPlaneFuchsianGroup (deformedGroup_spec hΓ1 κ).1
  have hF1 : Fuchsian.IsHalfPlaneFundamentalRegion P1 ((fun z : ℍ => α⁻¹ • z) ⁻¹' F) :=
    region_realMobius_preimage α⁻¹ P P1
      (referenceRecentring_projectiveImage hp hp1 hΓ hΓ1 e w hw ν κ α hα) F hF
  refine ⟨P1, hF1, ?_⟩
  intro δ η
  rw [hH P F hF P1 _ hF1 δ, hH P F hF P1 _ hF1 η]
  exact WeilPetersson.beltramiPairing_realMobiusPullback α⁻¹ F hF.1.measurableSet _ _

end LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport
