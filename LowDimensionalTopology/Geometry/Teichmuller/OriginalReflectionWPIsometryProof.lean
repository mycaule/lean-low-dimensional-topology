module

public import LowDimensionalTopology.Geometry.Teichmuller.CompactQCMetricTopologyTransport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMarkedReflectionInvolution
public import LowDimensionalTopology.Geometry.Teichmuller.GammaWeilPeterssonRealTangentForm
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalReflectionNativeTangentTransport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalGammaRealWPDerivativePairing
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMirrorNativeHarmonicPairing
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalReferenceHarmonicPairing

/-!
# The original given-involution reflection preserves the real WP form

Every actual real tangent supplies its own genuine coefficient direction.
The actual mirror and conformal reference comparisons preserve its diagonal
metric value. Polarization then gives every pair of real tangent vectors
for the derivative of the same original marked reflection.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane Manifold ContDiff ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.GeneralQC

open Surfaces LiZhongQC GammaMeasurableBeltrami BersWeighted TeichmullerSpace
open NormalizedCoefficientTransport SourceDiscReflection

/-- The actual original marked reflection preserves the original real WP
form for every real tangent pair, retaining the original smoothing input. -/
theorem originalTeichmullerReflectionWPIsometry
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) (hΓ : IsFuchsian Γ)
    (J : X ≃ₜ X)
    (hJ : @IsAnticonformalInvolution X inferInstance R.toRiemannAtlas.toChartedSpace J) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI : TopologicalSpace (ClosedSpace R) :=
      GeneralQC.distanceTopology (Surface.ofRiemannSurface R.toRiemannSurface)
    letI := gammaQCMetricSpace R hg hgenus hΓ (LiZhongQC.s27g_actsFreely hp) hp
    letI := gammaBersChartedSpace R hg hgenus hΓ (LiZhongQC.s27g_actsFreely hp) hp
    let HR := closedGammaHomeomorph R hg hgenus hΓ hp
    let rΓ : LiZhongQC.TeichGamma Γ → LiZhongQC.TeichGamma Γ := fun a =>
      HR (originalTeichmullerReflection R J hJ (HR.symm a))
    ∀ (a : LiZhongQC.TeichGamma Γ)
      (v w : TangentSpace 𝓘(ℝ, Fin (3 * g - 3) → ℂ) a),
      gammaWeilPeterssonRealTangentForm R hp hg hgenus hΓ (rΓ a)
        (mfderiv 𝓘(ℝ, Fin (3 * g - 3) → ℂ) 𝓘(ℝ, Fin (3 * g - 3) → ℂ) rΓ a v)
        (mfderiv 𝓘(ℝ, Fin (3 * g - 3) → ℂ) 𝓘(ℝ, Fin (3 * g - 3) → ℂ) rΓ a w) =
        gammaWeilPeterssonRealTangentForm R hp hg hgenus hΓ a v w := by
  let := R.toRiemannAtlas.toChartedSpace
  let : TopologicalSpace (ClosedSpace R) :=
    distanceTopology (Surface.ofRiemannSurface R.toRiemannSurface)
  let := gammaQCMetricSpace R hg hgenus hΓ (s27g_actsFreely hp) hp
  let := gammaBersChartedSpace R hg hgenus hΓ (s27g_actsFreely hp) hp
  let := canonicalComplexChartedSpace R hg hgenus
    hΓ (s27g_actsFreely hp) hp
  let HR := closedGammaHomeomorph R hg hgenus hΓ hp
  let rΓ : TeichGamma Γ → TeichGamma Γ := fun a =>
    HR (originalTeichmullerReflection R J hJ (HR.symm a))
  let I := 𝓘(ℝ, Fin (3 * g - 3) → ℂ)
  let E := bsu24_mirror_group hΓ (s27g_actsFreely hp)
  let Γσ := Classical.choose E
  let Eσ := Classical.choose_spec E
  let σ := Classical.choose Eσ
  let hs := Classical.choose_spec Eσ
  let RStar := originalMirrorNative R.toSourceClosedRS
  let hgenusStar := originalMirrorNative_hasGenus R hgenus
  let hpSigma := originalMirrorUpperCover_isUniformization
    R.toSourceClosedRS p hp σ hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
  let S := nativeMirrorDirection σ hs.2.2.1 hs.2.2.2.1
  obtain ⟨wJ, M, hwJ, hM, htransport⟩ :=
    originalTeichmullerReflection_nativeTangentTransport R hp hg hgenus hΓ J hJ
  change ∀ (a : TeichGamma Γ) (v w : TangentSpace I a),
    gammaWeilPeterssonRealTangentForm R hp hg hgenus hΓ (rΓ a)
        (mfderiv I I rΓ a v) (mfderiv I I rΓ a w) =
      gammaWeilPeterssonRealTangentForm R hp hg hgenus hΓ a v w
  intro a v w
  have hdiag (u : TangentSpace I a) :
      gammaWeilPeterssonRealTangentForm R hp hg hgenus hΓ (rΓ a)
          (mfderiv I I rΓ a u) (mfderiv I I rΓ a u) =
        gammaWeilPeterssonRealTangentForm R hp hg hgenus hΓ a u u := by
    obtain ⟨ν, δ, η, hν, hδ, hκ, hη, himage⟩ := htransport a u
    let νσ := fromSourceGamma
      (fixedBersReflectionGamma σ hs.2.2.1 hs.2.2.2.1 (toSourceGamma ν))
    let κ := @givenReferenceChangedBall X X inferInstance RStar.toRiemannAtlas.toChartedSpace
      inferInstance R.toRiemannAtlas.toChartedSpace Γσ Γ (fun t => p (σ t)) p
      hpSigma hp hs.1 J.symm wJ hwJ (zeroCoefficient Γσ) M hM νσ
    let E0 := @givenLiftCoefficientIsometry X X inferInstance RStar.toRiemannAtlas.toChartedSpace
      inferInstance R.toRiemannAtlas.toChartedSpace Γσ Γ (fun t => p (σ t)) p
      hpSigma hp hs.1 J.symm wJ hwJ (zeroCoefficient Γσ) M hM
    let D := E0.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (gammaTranslationDerivativeAt hs.1 (zeroCoefficient Γσ) νσ)
    have hsq := givenReferenceBersMap_zero_derivative_square
      RStar R hg hgenusStar hgenus hs.1 hΓ hpSigma hp J.symm wJ hwJ M hM νσ
    have hDval := congrArg
      (fun L : GammaMeasurableBeltrami.Space Γσ →L[ℂ] Ambient => L (S δ)) hsq.2
    change (D (S δ)).val = GammaMeasurableBeltrami.pullback M (S δ).val at hDval
    have hηD : η = D (S δ) := Subtype.ext (hη.trans hDval.symm)
    let P := sourceHalfPlaneFuchsianGroup (deformedGroup_spec hΓ ν).1
    obtain ⟨F, hF⟩ := exists_sourceHalfPlaneFundamentalRegion (deformedGroup_spec hΓ ν).1
      (deformedNativeSurface_actsFreely R hgenus hΓ hp ν)
    let Pσ := sourceHalfPlaneFuchsianGroup (deformedGroup_spec hs.1 νσ).1
    obtain ⟨Fσ, hFσ⟩ := exists_sourceHalfPlaneFundamentalRegion (deformedGroup_spec hs.1 νσ).1
      (deformedNativeSurface_actsFreely RStar hgenusStar hs.1 hpSigma νσ)
    have hmirror := nativeHarmonicPairing_nativeMirrorDirection
      R RStar hp hpSigma hgenus hgenusStar hΓ hs.1
      σ hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 ν P F hF Pσ Fσ hFσ δ δ
    obtain ⟨α, _, href⟩ := givenReference_zero_harmonic_pairing
      RStar R hpSigma hp hg hgenusStar hgenus hs.1 hΓ J.symm
      (originalMirror_referenceInverse_isQCRS R J hJ) wJ hwJ M hM νσ
    obtain ⟨P1, hF1, hpair⟩ := href Pσ Fσ hFσ
    have hreference := hpair (S δ) (S δ)
    rw [hηD] at himage
    have hsource := gammaWeilPeterssonRealTangentForm_nonzeroDerivative
      R hp hg hgenus hΓ ν P F hF a u u δ δ hν hδ hδ
    have htarget := gammaWeilPeterssonRealTangentForm_nonzeroDerivative
      R hp hg hgenus hΓ κ P1 ((fun z : ℍ => α⁻¹ • z) ⁻¹' Fσ) hF1
      (rΓ a) (mfderiv I I rΓ a u) (mfderiv I I rΓ a u)
      (D (S δ)) (D (S δ)) hκ himage himage
    have hreal := congrArg (fun z : ℂ => 2 * z.re) (hreference.trans hmirror)
    simp only [Complex.conj_re] at hreal
    exact htarget.trans (hreal.trans hsource.symm)
  have hv := hdiag v
  have hw := hdiag w
  have hsum := hdiag (v + w)
  simp only [map_add, add_apply] at hsum
  have hsym := gammaWeilPeterssonRealTangentForm_symm R hp hg hgenus hΓ a v w
  have himageSym := gammaWeilPeterssonRealTangentForm_symm R hp hg hgenus hΓ
    (rΓ a) (mfderiv I I rΓ a v) (mfderiv I I rΓ a w)
  linarith only [hsum, hv, hw, hsym, himageSym]

end LowDimensionalTopology.Geometry.Teichmuller.GeneralQC
