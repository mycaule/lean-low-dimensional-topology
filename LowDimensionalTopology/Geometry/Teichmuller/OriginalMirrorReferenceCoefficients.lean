module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMirrorReferenceMobius

/-!
# The given mirror reference changes coefficients by its actual Möbius map

The zero coefficient supplied by the conformal lift makes the existing
reference coefficient map the literal real Möbius pullback on its entire
open unit ball. The cover, lift, matrix, and supplied involution are retained.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport

open Surfaces GammaMeasurableBeltrami TeichmullerSpace

/-- Zero-base reference change is the same literal Möbius pullback on every coefficient. -/
theorem givenReferenceChangedBall_zeroCoefficient_val
    {A B : Type} [TopologicalSpace A] [ChartedSpace ℂ A]
    [TopologicalSpace B] [ChartedSpace ℂ B]
    {Γ Γ1 : Subgroup Deck} {p : ℍ → A} {p1 : ℍ → B}
    (hp : LiZhongQC.IsUniformization Γ p) (hp1 : LiZhongQC.IsUniformization Γ1 p1)
    (hΓ : LiZhongQC.IsFuchsian Γ) (e : A ≃ₜ B) (w : ℍ ≃ₜ ℍ)
    (hw : LiZhongQC.IsLift p p1 e w) (M : Deck)
    (hM : ∀ τ : ℍ, normalizedUpperEquiv (zeroCoefficient Γ) τ = M • w τ)
    (μ : Ball Γ) :
    (givenReferenceChangedBall hp hp1 hΓ e w hw (zeroCoefficient Γ) M hM μ).val.val =
      GammaMeasurableBeltrami.pullback M μ.val.val := by
  rw [givenReferenceChangedBall_val, translation_zeroCoefficient]

end LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport

namespace LowDimensionalTopology.Geometry.Teichmuller.GeneralQC

open Surfaces LiZhongQC GammaMeasurableBeltrami TeichmullerSpace
  NormalizedCoefficientTransport

/-- The supplied involution itself produces the all-coefficient reference pullback law. -/
theorem originalMirror_referenceCoefficientPullback
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : letI := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (hΓ : IsFuchsian Γ) (J : X ≃ₜ X)
    (hJ : @IsAnticonformalInvolution X inferInstance R.toRiemannAtlas.toChartedSpace J) :
    letI := R.toRiemannAtlas.toChartedSpace
    let E := bsu24_mirror_group hΓ (s27g_actsFreely hp)
    let Γσ := Classical.choose E
    let Eσ := Classical.choose_spec E
    let σ := Classical.choose Eσ
    let hs := Classical.choose_spec Eσ
    let hpSigma := originalMirrorUpperCover_isUniformization
      R.toSourceClosedRS p hp σ hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
    ∃ (wJ : ℍ ≃ₜ ℍ) (M : Deck)
      (hwJ : IsLift (fun τ => p (σ τ)) p J.symm wJ)
      (hM : ∀ τ : ℍ, normalizedUpperEquiv (zeroCoefficient Γσ) τ = M • wJ τ),
      ∀ μ : Ball Γσ,
        (@givenReferenceChangedBall X X inferInstance
          (originalMirrorNative R.toSourceClosedRS).toRiemannAtlas.toChartedSpace
          inferInstance R.toRiemannAtlas.toChartedSpace Γσ Γ (fun τ => p (σ τ)) p
          hpSigma hp hs.1 J.symm wJ hwJ
          (zeroCoefficient Γσ) M hM μ).val.val = GammaMeasurableBeltrami.pullback M μ.val.val := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let E := bsu24_mirror_group hΓ (s27g_actsFreely hp)
  let Γσ := Classical.choose E
  let Eσ := Classical.choose_spec E
  let σ := Classical.choose Eσ
  let hs := Classical.choose_spec Eσ
  let hpSigma := originalMirrorUpperCover_isUniformization
    R.toSourceClosedRS p hp σ hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
  obtain ⟨wJ, M, hwJ, hM⟩ := originalMirror_referenceZeroNormalization R hp hΓ J hJ
  refine ⟨wJ, M, hwJ, hM, fun μ => ?_⟩
  exact @givenReferenceChangedBall_zeroCoefficient_val X X inferInstance
    (originalMirrorNative R.toSourceClosedRS).toRiemannAtlas.toChartedSpace
    inferInstance R.toRiemannAtlas.toChartedSpace Γσ Γ (fun τ => p (σ τ)) p
    hpSigma hp hs.1 J.symm wJ hwJ M hM μ

end LowDimensionalTopology.Geometry.Teichmuller.GeneralQC
