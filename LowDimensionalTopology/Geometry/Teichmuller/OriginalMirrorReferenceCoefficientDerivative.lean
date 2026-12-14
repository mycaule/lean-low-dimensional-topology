module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMirrorReferenceCoefficients

/-!
# The actual zero-base reference differential on all coefficient directions

The existing normalized reference coefficient map agrees on the entire
coefficient ball with its actual real Möbius pullback. Its derivative at
every coefficient is therefore that same continuous linear operator.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport

open Surfaces GammaMeasurableBeltrami TeichmullerSpace

variable {A B : Type} [TopologicalSpace A] [ChartedSpace ℂ A]
    [TopologicalSpace B] [ChartedSpace ℂ B]
    {Γ Γ1 : Subgroup Deck} {p : ℍ → A} {p1 : ℍ → B}
    (hp : LiZhongQC.IsUniformization Γ p) (hp1 : LiZhongQC.IsUniformization Γ1 p1)
    (hΓ : LiZhongQC.IsFuchsian Γ) (e : A ≃ₜ B) (w : ℍ ≃ₜ ℍ)
    (hw : LiZhongQC.IsLift p p1 e w) (M : Deck)
    (hM : ∀ τ : ℍ, normalizedUpperEquiv (zeroCoefficient Γ) τ = M • w τ)

/-- The actual reference coefficient function has the Möbius derivative at every ball point. -/
theorem givenReferenceCoefficient_zero_hasFDerivAt (μ : Ball Γ) :
    HasFDerivAt
      (fun ξ : Space Γ =>
        (givenLiftCoefficientIsometry hp hp1 hΓ e w hw (zeroCoefficient Γ) M hM
          (gammaTranslation hΓ (zeroCoefficient Γ) ξ)).val)
      ((GammaMeasurableBeltrami.pullback M).comp (compatibleSubmodule Γ).subtypeL) μ.val := by
  let L : Space Γ →L[ℂ] Ambient := (GammaMeasurableBeltrami.pullback M).comp (compatibleSubmodule Γ).subtypeL
  apply L.hasFDerivAt.congr_of_eventuallyEq
  have hnear : ∀ᶠ ξ : Space Γ in 𝓝 μ.val, ‖ξ‖ < 1 :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (Ball.norm_lt_one μ)
  filter_upwards [hnear] with ξ hξ
  let ξball : Ball Γ := ⟨ξ, by simpa only [Metric.mem_ball, dist_zero_right] using hξ⟩
  exact givenReferenceChangedBall_zeroCoefficient_val hp hp1 hΓ e w hw M hM ξball

/-- Every compatible direction is transported by the same literal ambient pullback. -/
theorem givenReferenceCoefficient_zero_fderiv (μ : Ball Γ) (δ : Space Γ) :
    fderiv ℂ
      (fun ξ : Space Γ =>
        (givenLiftCoefficientIsometry hp hp1 hΓ e w hw (zeroCoefficient Γ) M hM
          (gammaTranslation hΓ (zeroCoefficient Γ) ξ)).val) μ.val δ =
      GammaMeasurableBeltrami.pullback M δ.val := by
  let L : GammaMeasurableBeltrami.Space Γ →L[ℂ] Ambient :=
    (GammaMeasurableBeltrami.pullback M).comp (compatibleSubmodule Γ).subtypeL
  have hd : HasFDerivAt
      (fun ξ : GammaMeasurableBeltrami.Space Γ =>
        (givenLiftCoefficientIsometry hp hp1 hΓ e w hw (zeroCoefficient Γ) M hM
          (gammaTranslation hΓ (zeroCoefficient Γ) ξ)).val)
      L μ.val := givenReferenceCoefficient_zero_hasFDerivAt hp hp1 hΓ e w hw M hM μ
  exact congrArg (fun L : GammaMeasurableBeltrami.Space Γ →L[ℂ] Ambient => L δ)
    hd.fderiv

end LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport

namespace LowDimensionalTopology.Geometry.Teichmuller.GeneralQC

open Surfaces LiZhongQC GammaMeasurableBeltrami TeichmullerSpace
  NormalizedCoefficientTransport

/-- The supplied involution gives the reference derivative at every mirror coefficient. -/
theorem originalMirror_referenceCoefficientDerivative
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
        HasFDerivAt
          (fun ξ : GammaMeasurableBeltrami.Space Γσ =>
            (@givenLiftCoefficientIsometry X X inferInstance
              (originalMirrorNative R.toSourceClosedRS).toRiemannAtlas.toChartedSpace
              inferInstance R.toRiemannAtlas.toChartedSpace Γσ Γ (fun τ => p (σ τ)) p
              hpSigma hp hs.1 J.symm wJ hwJ
              (zeroCoefficient Γσ) M hM
              (gammaTranslation hs.1 (zeroCoefficient Γσ) ξ)).val)
          ((GammaMeasurableBeltrami.pullback M).comp (compatibleSubmodule Γσ).subtypeL) μ.val := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let E := bsu24_mirror_group hΓ (s27g_actsFreely hp)
  let Eσ := Classical.choose_spec E
  let σ := Classical.choose Eσ
  let hs := Classical.choose_spec Eσ
  let hpSigma := originalMirrorUpperCover_isUniformization
    R.toSourceClosedRS p hp σ hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
  obtain ⟨wJ, M, hwJ, hM⟩ := originalMirror_referenceZeroNormalization R hp hΓ J hJ
  refine ⟨wJ, M, hwJ, hM, fun μ => ?_⟩
  exact @givenReferenceCoefficient_zero_hasFDerivAt X X inferInstance
    (originalMirrorNative R.toSourceClosedRS).toRiemannAtlas.toChartedSpace
    inferInstance R.toRiemannAtlas.toChartedSpace (Classical.choose E) Γ
    (fun τ => p (σ τ)) p hpSigma hp hs.1 J.symm wJ hwJ M hM μ

end LowDimensionalTopology.Geometry.Teichmuller.GeneralQC
