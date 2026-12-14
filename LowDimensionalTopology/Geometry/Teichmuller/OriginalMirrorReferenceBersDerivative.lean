module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMirrorReferenceCoefficientDerivative
public import LowDimensionalTopology.Geometry.Teichmuller.NativeReferenceBersChange

/-!
# The actual mirror reference derivative in weighted Bers coordinates

The existing coefficient projection square is differentiated at every
coefficient of the original ball. The reference derivative consequently
commutes with the genuine nonzero Bers derivatives. Its coefficient
direction is the literal Möbius pullback supplied by the given involution.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport

open Surfaces GammaMeasurableBeltrami BersWeighted TeichmullerSpace

/-- Differentiating the original reference square retains every coefficient and direction. -/
theorem givenReferenceBersMap_zero_derivative_square
    {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (R : ClosedRiemannSurface A) (R1 : ClosedRiemannSurface B)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) (hgenus1 : R1.HasGenus g)
    {Γ Γ1 : Subgroup Deck} (hΓ : LiZhongQC.IsFuchsian Γ)
    (hΓ1 : LiZhongQC.IsFuchsian Γ1) {p : ℍ → A} {p1 : ℍ → B}
    (hp : letI := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    (hp1 : letI := R1.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ1 p1)
    (e : A ≃ₜ B) (w : ℍ ≃ₜ ℍ) (hw : LiZhongQC.IsLift p p1 e w) (M : Deck)
    (hM : ∀ τ : ℍ, normalizedUpperEquiv (zeroCoefficient Γ) τ = M • w τ)
    (μ : Ball Γ) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R1.toRiemannAtlas.toChartedSpace
    let E := givenLiftCoefficientIsometry hp hp1 hΓ e w hw (zeroCoefficient Γ) M hM
    let κ := givenReferenceChangedBall hp hp1 hΓ e w hw (zeroCoefficient Γ) M hM μ
    let G := givenReferenceBersMap hp hp1 hΓ e w hw (zeroCoefficient Γ) M hM
    let D := E.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (gammaTranslationDerivativeAt hΓ (zeroCoefficient Γ) μ)
    (fderiv ℂ G (baseBersValue hΓ μ)).comp
        (nonzeroBersDerivative R hp hg hgenus hΓ μ) =
      (nonzeroBersDerivative R1 hp1 hg hgenus1 hΓ1 κ).comp D ∧
    (compatibleSubmodule Γ1).subtypeL.comp D =
      (GammaMeasurableBeltrami.pullback M).comp (compatibleSubmodule Γ).subtypeL := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R1.toRiemannAtlas.toChartedSpace
  let E := givenLiftCoefficientIsometry hp hp1 hΓ e w hw (zeroCoefficient Γ) M hM
  let C : Space Γ → Space Γ1 := fun ξ => E (gammaTranslation hΓ (zeroCoefficient Γ) ξ)
  let κ := givenReferenceChangedBall hp hp1 hΓ e w hw (zeroCoefficient Γ) M hM μ
  let G := givenReferenceBersMap hp hp1 hΓ e w hw (zeroCoefficient Γ) M hM
  let D := E.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (gammaTranslationDerivativeAt hΓ (zeroCoefficient Γ) μ)
  have hC : HasFDerivAt C D μ.val :=
    E.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp μ.val
      (hasFDerivAt_gammaTranslation_at hΓ (zeroCoefficient Γ) μ)
  have hmem : baseBersValue hΓ μ ∈ coefficientBersImage hΓ :=
    (mem_coefficientBersImage_iff_coefficient hΓ _).mpr ⟨μ, rfl⟩
  have hG : DifferentiableAt ℂ G (baseBersValue hΓ μ) :=
    ((givenReferenceBersMap_analytic_bothDirections R R1 hg hgenus hΓ hΓ1 hp hp1
      e w hw (zeroCoefficient Γ) M hM).1 _ hmem).differentiableAt
  have hleft := hG.hasFDerivAt.comp μ.val
    (hasFDerivAt_automorphicProjection_nonzero R hp hg hgenus hΓ μ)
  have hright := (hasFDerivAt_automorphicProjection_nonzero R1 hp1 hg hgenus1 hΓ1 κ).comp
    μ.val hC
  have heq :
      (fun ξ : Space Γ => G (automorphicProjection hΓ ξ)) =ᶠ[𝓝 μ.val]
        (fun ξ : Space Γ => automorphicProjection hΓ1 (C ξ)) := by
    have hnear : ∀ᶠ ξ : Space Γ in 𝓝 μ.val, ‖ξ‖ < 1 :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (Ball.norm_lt_one μ)
    filter_upwards [hnear] with ξ hξ
    let ξball : Ball Γ := ⟨ξ, by simpa only [Metric.mem_ball, dist_zero_right] using hξ⟩
    exact givenReferenceBersMap_projection hp hp1 hΓ hΓ1 e w hw
      (zeroCoefficient Γ) M hM ξball
  have hval : HasFDerivAt (fun ξ : Space Γ => (C ξ).val)
      ((compatibleSubmodule Γ1).subtypeL.comp D) μ.val :=
    (compatibleSubmodule Γ1).subtypeL.hasFDerivAt.comp μ.val hC
  exact ⟨(hleft.congr_of_eventuallyEq heq.symm).unique hright,
    hval.unique (givenReferenceCoefficient_zero_hasFDerivAt hp hp1 hΓ e w hw M hM μ)⟩

end LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport

namespace LowDimensionalTopology.Geometry.Teichmuller.GeneralQC

open Surfaces LiZhongQC GammaMeasurableBeltrami BersWeighted TeichmullerSpace
  NormalizedCoefficientTransport

/-- The supplied involution gives the full Bers derivative square without a transport premise. -/
theorem originalMirror_referenceBersDerivative
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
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
    let RStar := originalMirrorNative R.toSourceClosedRS
    let hgenusStar := originalMirrorNative_hasGenus R hgenus
    let hpSigma := originalMirrorUpperCover_isUniformization
      R.toSourceClosedRS p hp σ hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
    ∃ (wJ : ℍ ≃ₜ ℍ) (M : Deck)
      (hwJ : IsLift (fun τ => p (σ τ)) p J.symm wJ)
      (hM : ∀ τ : ℍ, normalizedUpperEquiv (zeroCoefficient Γσ) τ = M • wJ τ),
      ∀ μ : Ball Γσ,
        let L := @givenLiftCoefficientIsometry X X inferInstance
          RStar.toRiemannAtlas.toChartedSpace inferInstance R.toRiemannAtlas.toChartedSpace
          Γσ Γ (fun τ => p (σ τ)) p hpSigma hp hs.1 J.symm wJ hwJ
          (zeroCoefficient Γσ) M hM
        let κ := @givenReferenceChangedBall X X inferInstance
          RStar.toRiemannAtlas.toChartedSpace inferInstance R.toRiemannAtlas.toChartedSpace
          Γσ Γ (fun τ => p (σ τ)) p hpSigma hp hs.1 J.symm wJ hwJ
          (zeroCoefficient Γσ) M hM μ
        let G := @givenReferenceBersMap X X inferInstance
          RStar.toRiemannAtlas.toChartedSpace inferInstance R.toRiemannAtlas.toChartedSpace
          Γσ Γ (fun τ => p (σ τ)) p hpSigma hp hs.1 J.symm wJ hwJ
          (zeroCoefficient Γσ) M hM
        let D := L.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (gammaTranslationDerivativeAt hs.1 (zeroCoefficient Γσ) μ)
        (fderiv ℂ G (baseBersValue hs.1 μ)).comp
            (nonzeroBersDerivative RStar hpSigma hg hgenusStar hs.1 μ) =
          (nonzeroBersDerivative R hp hg hgenus hΓ κ).comp D ∧
        (compatibleSubmodule Γ).subtypeL.comp D =
          (GammaMeasurableBeltrami.pullback M).comp (compatibleSubmodule Γσ).subtypeL := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let E := bsu24_mirror_group hΓ (s27g_actsFreely hp)
  let Eσ := Classical.choose_spec E
  let σ := Classical.choose Eσ
  let hs := Classical.choose_spec Eσ
  let RStar := originalMirrorNative R.toSourceClosedRS
  let hgenusStar := originalMirrorNative_hasGenus R hgenus
  let hpSigma := originalMirrorUpperCover_isUniformization
    R.toSourceClosedRS p hp σ hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
  obtain ⟨wJ, M, hwJ, hM⟩ := originalMirror_referenceZeroNormalization R hp hΓ J hJ
  refine ⟨wJ, M, hwJ, hM, fun μ => ?_⟩
  exact givenReferenceBersMap_zero_derivative_square RStar R hg hgenusStar hgenus
    hs.1 hΓ hpSigma hp J.symm wJ hwJ M hM μ

end LowDimensionalTopology.Geometry.Teichmuller.GeneralQC
