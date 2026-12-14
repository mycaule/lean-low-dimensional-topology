module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalSameJReferenceLift
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalSameJClassSquare
public import LowDimensionalTopology.Geometry.Teichmuller.NativeCoefficientRealMobiusNaturality

/-!
# The actual given mirror reference has a conformal lift

The supplied antiholomorphic involution is biholomorphic from the existing
native mirror back to the original surface. Every lift through the existing
two coverings is consequently a real Möbius map. Its normalization uses the
actual zero compatible coefficient and the inverse of that same matrix.

The lift and conformal automorphism results reuse Wu Xiaobin's
Li-Zhong-QC-formalization, commit
`1c0d5473c020b66ed5106331a38a61536760b9b2` (Apache-2.0);
see `THIRD_PARTY_NOTICES.md`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.GeneralQC

open Surfaces LiZhongQC TeichmullerSpace GammaMeasurableBeltrami
  NormalizedCoefficientTransport

/-- The given inverse involution is biholomorphic from the same native mirror. -/
theorem originalMirror_referenceInverse_isBiholomorphic
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (J : X ≃ₜ X)
    (hJ : @IsAnticonformalInvolution X inferInstance R.toRiemannAtlas.toChartedSpace J) :
    @IsBiholomorphic X inferInstance
      (originalMirrorNative R.toSourceClosedRS).toRiemannAtlas.toChartedSpace
      X inferInstance R.toRiemannAtlas.toChartedSpace J.symm := by
  let S := R.toSourceClosedRS
  have hK := originalInvolution_isKQCRS_toMirror S J hJ
  have hb := (@isKQCRS_one_iff X inferInstance S.chartedSpace
    X inferInstance (originalMirrorChartedSpace S)
    S.isManifold (originalMirror_isManifold S) J).mp hK
  have hnative : @IsBiholomorphic X inferInstance S.chartedSpace
      X inferInstance (originalMirrorNative S).toRiemannAtlas.toChartedSpace J :=
    @IsBiholomorphic.comp X inferInstance S.chartedSpace
      X inferInstance (originalMirrorChartedSpace S)
      X inferInstance (originalMirrorNative S).toRiemannAtlas.toChartedSpace
      (J : X → X) (id : X → X)
      (closedTarget_identity_biholomorphic (originalMirrorClosedRS S)) hb
  exact @IsBiholomorphic.homeomorph_symm
    X inferInstance S.chartedSpace
    X inferInstance (originalMirrorNative S).toRiemannAtlas.toChartedSpace J hnative

/-- Every lift of the given inverse through the selected mirror cover is Möbius. -/
theorem originalMirror_referenceLift_mobius
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : letI := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (hΓ : IsFuchsian Γ) (J : X ≃ₜ X)
    (hJ : @IsAnticonformalInvolution X inferInstance R.toRiemannAtlas.toChartedSpace J) :
    letI := R.toRiemannAtlas.toChartedSpace
    let E := bsu24_mirror_group hΓ (s27g_actsFreely hp)
    let Eσ := Classical.choose_spec E
    let σ := Classical.choose Eσ
    ∀ (wJ : ℍ ≃ₜ ℍ), IsLift (fun τ => p (σ τ)) p J.symm wJ →
      ∃ M : Deck, ∀ τ : ℍ, wJ τ = M • τ := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let E := bsu24_mirror_group hΓ (s27g_actsFreely hp)
  let Γσ := Classical.choose E
  let Eσ := Classical.choose_spec E
  let σ := Classical.choose Eσ
  let hs := Classical.choose_spec Eσ
  let RStar := originalMirrorNative R.toSourceClosedRS
  let hpSigma := originalMirrorUpperCover_isUniformization
    R.toSourceClosedRS p hp σ hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
  change ∀ (wJ : ℍ ≃ₜ ℍ), IsLift (fun τ => p (σ τ)) p J.symm wJ →
    ∃ M : Deck, ∀ τ : ℍ, wJ τ = M • τ
  intro wJ hwJ
  have hK : @IsKQCRS X inferInstance RStar.toRiemannAtlas.toChartedSpace
      X inferInstance R.toRiemannAtlas.toChartedSpace J.symm 1 :=
    (@isKQCRS_one_iff X inferInstance RStar.toRiemannAtlas.toChartedSpace
      X inferInstance R.toRiemannAtlas.toChartedSpace
      RStar.toRiemannAtlas.isManifold R.toRiemannAtlas.isManifold J.symm).mpr
      (originalMirror_referenceInverse_isBiholomorphic R J hJ)
  exact utm_eq_smul_of_isKQC_one wJ
    (@h23l_lift_isKQC X inferInstance RStar.toRiemannAtlas.toChartedSpace
      X inferInstance R.toRiemannAtlas.toChartedSpace
      RStar.toRiemannAtlas.isManifold R.toRiemannAtlas.isManifold
      Γσ Γ (fun τ => p (σ τ)) p hpSigma hp J.symm 1 hK wJ hwJ)

/-- The actual given reference supplies its own lift and zero-coefficient normalization. -/
theorem originalMirror_referenceZeroNormalization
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
    ∃ (wJ : ℍ ≃ₜ ℍ) (M : Deck),
      IsLift (fun τ => p (σ τ)) p J.symm wJ ∧
      ∀ τ : ℍ, normalizedUpperEquiv (zeroCoefficient Γσ) τ = M • wJ τ := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let E := bsu24_mirror_group hΓ (s27g_actsFreely hp)
  let Γσ := Classical.choose E
  let Eσ := Classical.choose_spec E
  let σ := Classical.choose Eσ
  obtain ⟨wJ, hwJ⟩ := originalMirror_referenceLift R hΓ hp J
  obtain ⟨M, hM⟩ := originalMirror_referenceLift_mobius R hp hΓ J hJ wJ hwJ
  refine ⟨wJ, M⁻¹, hwJ, fun τ => ?_⟩
  rw [hM, inv_smul_smul]
  apply UpperHalfPlane.ext
  change normalizedMap (zeroCoefficient Γσ) (τ : ℂ) = (τ : ℂ)
  rw [normalizedMap_zeroCoefficient]
  rfl

end LowDimensionalTopology.Geometry.Teichmuller.GeneralQC
