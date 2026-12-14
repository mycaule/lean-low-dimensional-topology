module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalReflectionReferenceDerivative
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMirrorReferenceFiniteDerivative
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMirrorNativeBersDerivative
public import LowDimensionalTopology.Geometry.Teichmuller.NativeNonzeroTangentQuotient
public import LowDimensionalTopology.Geometry.Teichmuller.GammaSourcePointRepresentability

/-!
# The actual given reflection on every real tangent vector

The genuine nonzero Bers derivative represents every actual tangent vector.
Its reflected native direction is followed by the actual Möbius reference
pullback. The existing marked reflection and its actual real manifold
derivative have precisely the resulting coefficient point and direction.
No coefficient representation or tangent transport is supplied as a premise.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.GeneralQC

open Surfaces LiZhongQC GammaMeasurableBeltrami BersWeighted TeichmullerSpace
  NormalizedCoefficientTransport SourceDiscReflection

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : letI := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) (hΓ : IsFuchsian Γ)
    (J : X ≃ₜ X)
    (hJ : @IsAnticonformalInvolution X inferInstance R.toRiemannAtlas.toChartedSpace J)

local notation "Z" => Fin (3 * g - 3) → ℂ
local notation "RI" => 𝓘(ℝ, Z)
local notation "TG" => TeichGamma Γ
local notation "hP" => canonicalHandleGroupPresentation g
local notation "W" => weightedLinearBersCoordinates R hg hgenus hP hΓ hp
local notation "mΓ" => gammaQCMetricSpace R hg hgenus hΓ (s27g_actsFreely hp) hp
local notation "CG" => gammaBersChartedSpace R hg hgenus hΓ (s27g_actsFreely hp) hp
local notation "coord" => gammaWeilPeterssonRealTangentCoordinateEquiv R hp hg hgenus hΓ

/-- Every actual real tangent has the exact native reflected and reference-pulled coefficient direction. -/
theorem originalTeichmullerReflection_nativeTangentTransport :
    letI := R.toRiemannAtlas.toChartedSpace
    letI : TopologicalSpace (ClosedSpace R) :=
      distanceTopology (Surface.ofRiemannSurface R.toRiemannSurface)
    letI := mΓ
    letI := CG
    let E := bsu24_mirror_group hΓ (s27g_actsFreely hp)
    let Γσ := Classical.choose E
    let Eσ := Classical.choose_spec E
    let σ := Classical.choose Eσ
    let hs := Classical.choose_spec Eσ
    let RStar := originalMirrorNative R.toSourceClosedRS
    let hpSigma := originalMirrorUpperCover_isUniformization
      R.toSourceClosedRS p hp σ hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
    let S := nativeMirrorDirection σ hs.2.2.1 hs.2.2.2.1
    let HR := closedGammaHomeomorph R hg hgenus hΓ hp
    let rΓ : TG → TG := fun a => HR (originalTeichmullerReflection R J hJ (HR.symm a))
    ∃ (wJ : ℍ ≃ₜ ℍ) (M : Deck)
      (hwJ : IsLift (fun τ => p (σ τ)) p J.symm wJ)
      (hM : ∀ τ : ℍ, normalizedUpperEquiv (zeroCoefficient Γσ) τ = M • wJ τ),
      ∀ (a : TG) (v : TangentSpace RI a),
        ∃ (ν : Ball Γ) (δ η : GammaMeasurableBeltrami.Space Γ),
          Quotient.mk _ (toSourceGamma ν) = a ∧
          coord a v = W (nonzeroBersDerivative R hp hg hgenus hΓ ν δ) ∧
          let νσ := fromSourceGamma
            (fixedBersReflectionGamma σ hs.2.2.1 hs.2.2.2.1 (toSourceGamma ν))
          let κ := @givenReferenceChangedBall X X inferInstance
            RStar.toRiemannAtlas.toChartedSpace inferInstance R.toRiemannAtlas.toChartedSpace
            Γσ Γ (fun τ => p (σ τ)) p hpSigma hp hs.1 J.symm wJ hwJ
            (zeroCoefficient Γσ) M hM νσ
          Quotient.mk _ (toSourceGamma κ) = rΓ a ∧
          η.val = GammaMeasurableBeltrami.pullback M (S δ).val ∧
          coord (rΓ a) (mfderiv RI RI rΓ a v) =
            W (nonzeroBersDerivative R hp hg hgenus hΓ κ η) := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let : TopologicalSpace (ClosedSpace R) :=
    distanceTopology (Surface.ofRiemannSurface R.toRiemannSurface)
  let := mΓ
  let := CG
  let E := bsu24_mirror_group hΓ (s27g_actsFreely hp)
  let Γσ := Classical.choose E
  let Eσ := Classical.choose_spec E
  let σ := Classical.choose Eσ
  let hs := Classical.choose_spec Eσ
  let RStar := originalMirrorNative R.toSourceClosedRS
  let hgenusStar := originalMirrorNative_hasGenus R hgenus
  let hpSigma := originalMirrorUpperCover_isUniformization
    R.toSourceClosedRS p hp σ hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
  let := gammaQCMetricSpace RStar hg hgenusStar hs.1 hs.2.1 hpSigma
  let : Nonempty (TeichGamma Γσ) := ⟨TeichGamma.origin Γσ⟩
  let S := nativeMirrorDirection σ hs.2.2.1 hs.2.2.2.1
  let K := automorphicFixedBersReflection σ hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
  let rho : BeltramiGamma Γ → BeltramiGamma Γσ :=
    fixedBersReflectionGamma σ hs.2.2.1 hs.2.2.2.1
  let WStar := weightedLinearBersCoordinates RStar hg hgenusStar hP hs.1 hpSigma
  let G := gammaBersCoordinates R hg hgenus hΓ (s27g_actsFreely hp) hp
  let GStar := gammaBersCoordinates RStar hg hgenusStar hs.1 hs.2.1 hpSigma
  let hGStar := gammaBersCoordinates_isOpenEmbedding RStar hg hgenusStar hs.1 hs.2.1 hpSigma
  let eStar := hGStar.toOpenPartialHomeomorph GStar
  let Ref := referenceGammaEquiv RStar R hg hgenusStar hgenus J.symm
    (originalMirror_referenceInverse_isQCRS R J hJ) hs.1 hΓ hpSigma hp
  let F : Z → Z := G ∘ Ref ∘ eStar.symm
  let C := originalMirrorFiniteBersReflection R hg hgenus hΓ hp
  let HR := closedGammaHomeomorph R hg hgenus hΓ hp
  let rΓ : TG → TG := fun a => HR (originalTeichmullerReflection R J hJ (HR.symm a))
  obtain ⟨wJ, M, hwJ, hM⟩ := originalMirror_referenceZeroNormalization R hp hΓ J hJ
  let L := @givenLiftCoefficientIsometry X X inferInstance
    RStar.toRiemannAtlas.toChartedSpace inferInstance R.toRiemannAtlas.toChartedSpace
    Γσ Γ (fun τ => p (σ τ)) p hpSigma hp hs.1 J.symm wJ hwJ
    (zeroCoefficient Γσ) M hM
  let GRef := @givenReferenceBersMap X X inferInstance
    RStar.toRiemannAtlas.toChartedSpace inferInstance R.toRiemannAtlas.toChartedSpace
    Γσ Γ (fun τ => p (σ τ)) p hpSigma hp hs.1 J.symm wJ hwJ
    (zeroCoefficient Γσ) M hM
  refine ⟨wJ, M, hwJ, hM, fun a v => ?_⟩
  obtain ⟨ν, hν⟩ := exists_nativeBall_sourcePoint a
  obtain ⟨δ, hδ⟩ := nonzeroBersDerivative_surjective R hp hg hgenus hΓ ν
    ((W).symm (coord a v))
  let νσ := fromSourceGamma (rho (toSourceGamma ν))
  let b : TeichGamma Γσ := Quotient.mk _ (toSourceGamma νσ)
  let κ := @givenReferenceChangedBall X X inferInstance
    RStar.toRiemannAtlas.toChartedSpace inferInstance R.toRiemannAtlas.toChartedSpace
    Γσ Γ (fun τ => p (σ τ)) p hpSigma hp hs.1 J.symm wJ hwJ
    (zeroCoefficient Γσ) M hM νσ
  let D := L.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (gammaTranslationDerivativeAt hs.1 (zeroCoefficient Γσ) νσ)
  let η := D (S δ)
  have hrepr : coord a v = W (nonzeroBersDerivative R hp hg hgenus hΓ ν δ) :=
    ((congrArg (W) hδ).trans ((W).apply_symm_apply _)).symm
  have hb : b = Quotient.mk _ (rho (toSourceGamma ν)) :=
    sourcePoint_fromSourceGamma (rho (toSourceGamma ν))
  let m : ClosedMarked R := Quotient.out (HR.symm a)
  have hm : mk m = HR.symm a := Quotient.out_eq (HR.symm a)
  have hma : HR (mk m) = a := (congrArg HR hm).trans (HR.apply_symm_apply a)
  have hsame := originalTeichmullerReflection_coefficientSquare R hg hgenus hΓ hp J hJ
    (toSourceGamma ν) m (hma.trans hν.symm)
  have hrb : rΓ a = Ref b := by
    calc
      rΓ a = HR (originalTeichmullerReflection R J hJ (mk m)) :=
        congrArg (fun q => HR (originalTeichmullerReflection R J hJ q)) hm.symm
      _ = Ref (Quotient.mk _ (rho (toSourceGamma ν))) := hsame
      _ = Ref b := congrArg Ref hb.symm
  have hκ : Quotient.mk _ (toSourceGamma κ) = rΓ a :=
    (referenceGammaEquiv_coefficientProjection RStar R hg hgenusStar hgenus
      J.symm (originalMirror_referenceInverse_isQCRS R J hJ) hs.1 hΓ hpSigma hp
      wJ hwJ (zeroCoefficient Γσ) M hM νσ).symm.trans hrb.symm
  have hCpoint : GStar b = C (G a) := by
    have h := originalMirrorFiniteBersReflection_coefficientSquare R hg hgenus hΓ hp
      (toSourceGamma ν)
    change GStar (Quotient.mk _ (rho (toSourceGamma ν))) =
      C (G (Quotient.mk _ (toSourceGamma ν))) at h
    rw [hν] at h
    exact (congrArg GStar hb).trans h
  have hGb : GStar b = WStar (baseBersValue hs.1 νσ) :=
    coefficientProjectionBall_coordinates RStar hg hgenusStar hP hs.1 hs.2.1 hpSigma νσ
  have hCbase : WStar.symm (C (G a)) = baseBersValue hs.1 νσ := by
    rw [← hCpoint, hGb, WStar.symm_apply_apply]
  have hnative : K (nonzeroBersDerivative R hp hg hgenus hΓ ν δ) =
      nonzeroBersDerivative RStar hpSigma hg hgenusStar hs.1 νσ (S δ) :=
    nonzeroBersDerivative_nativeMirrorDirection hΓ hs.1 σ hs.2.2.1
      hs.2.2.2.1 hs.2.2.2.2 R RStar hg hgenus hgenusStar hp hpSigma ν δ
  have hCdir : WStar.symm (C (coord a v)) =
      nonzeroBersDerivative RStar hpSigma hg hgenusStar hs.1 νσ (S δ) := by
    rw [hrepr]
    change WStar.symm (WStar (K ((W).symm
      (W (nonzeroBersDerivative R hp hg hgenus hΓ ν δ))))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
    exact hnative
  have hF : HasFDerivAt F
      (((W).toContinuousLinearMap.comp (fderiv ℂ GRef (WStar.symm (GStar b)))).comp
        WStar.symm.toContinuousLinearMap) (GStar b) :=
    referenceGammaEquiv_zero_finiteChart_hasFDerivAt RStar R hg hgenusStar hgenus
      J.symm (originalMirror_referenceInverse_isQCRS R J hJ) hs.1 hΓ hpSigma hp wJ hwJ M hM b
  have hFderiv := hF.fderiv
  rw [hCpoint] at hFderiv
  have hFvalue := congrArg (fun A : Z →L[ℂ] Z => A (C (coord a v))) hFderiv
  change fderiv ℂ F (C (G a)) (C (coord a v)) =
    W (fderiv ℂ GRef (WStar.symm (C (G a))) (WStar.symm (C (coord a v)))) at hFvalue
  rw [hCbase, hCdir] at hFvalue
  have hsquare := givenReferenceBersMap_zero_derivative_square RStar R hg hgenusStar hgenus
    hs.1 hΓ hpSigma hp J.symm wJ hwJ M hM νσ
  have hBers := congrArg
    (fun A : GammaMeasurableBeltrami.Space Γσ →L[ℂ] Automorphic Γ => A (S δ)) hsquare.1
  change fderiv ℂ GRef (baseBersValue hs.1 νσ)
      (nonzeroBersDerivative RStar hpSigma hg hgenusStar hs.1 νσ (S δ)) =
    nonzeroBersDerivative R hp hg hgenus hΓ κ η at hBers
  have hη : η.val = GammaMeasurableBeltrami.pullback M (S δ).val :=
    congrArg (fun A : GammaMeasurableBeltrami.Space Γσ →L[ℂ] Ambient => A (S δ)) hsquare.2
  have hactual : coord (rΓ a) (mfderiv RI RI rΓ a v) =
      fderiv ℂ F (C (G a)) (C (coord a v)) :=
    originalTeichmullerReflection_mfderiv_reference R hg hgenus hΓ hp J hJ a v
  exact ⟨ν, δ, η, hν, hrepr, hκ, hη, hactual.trans (hFvalue.trans (congrArg (W) hBers))⟩

end LowDimensionalTopology.Geometry.Teichmuller.GeneralQC
