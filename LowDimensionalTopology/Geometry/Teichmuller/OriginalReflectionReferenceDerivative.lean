module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMarkedReflectionAnalytic
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMarkedReflectionInvolution
public import LowDimensionalTopology.Geometry.Teichmuller.GammaWeilPeterssonCoordinates
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Calculus.FDeriv.Star

/-!
# The actual reflected tangent in the original reference coordinates

The given marked reflection factors through the selected mirror and the
actual inverse reference map. Its real manifold derivative is the complex
derivative of that reference factor applied to the literal conjugate-linear
mirror direction. Both independently chosen finite Bers frames are retained.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set Filter Topology
open scoped ComplexConjugate UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.GeneralQC

open Surfaces LiZhongQC TeichmullerSpace GammaMeasurableBeltrami BersWeighted

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {Γ : Subgroup Deck} (hΓ : IsFuchsian Γ) {p : ℍ → X}
    (hp : letI := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (J : X ≃ₜ X)
    (hJ : @IsAnticonformalInvolution X inferInstance R.toRiemannAtlas.toChartedSpace J)

local notation "Z" => Fin (3 * g - 3) → ℂ
local notation "RI" => 𝓘(ℝ, Z)
local notation "TG" => TeichGamma Γ
local notation "mΓ" => gammaQCMetricSpace R hg hgenus hΓ (s27g_actsFreely hp) hp
local notation "CG" => gammaBersChartedSpace R hg hgenus hΓ (s27g_actsFreely hp) hp
local notation "realCoord" => gammaWeilPeterssonRealTangentCoordinateEquiv R hp hg hgenus hΓ

/-- The actual given-J derivative retains its selected reflected reference factor. -/
theorem originalTeichmullerReflection_mfderiv_reference :
    letI := R.toRiemannAtlas.toChartedSpace
    letI : TopologicalSpace (ClosedSpace R) :=
      distanceTopology (Surface.ofRiemannSurface R.toRiemannSurface)
    letI := mΓ
    letI := CG
    let E := bsu24_mirror_group hΓ (s27g_actsFreely hp)
    let Eσ := Classical.choose_spec E
    let σ := Classical.choose Eσ
    let hs := Classical.choose_spec Eσ
    let RStar := originalMirrorNative R.toSourceClosedRS
    let hgenusStar := originalMirrorNative_hasGenus R hgenus
    let hpSigma := originalMirrorUpperCover_isUniformization
      R.toSourceClosedRS p hp σ hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
    letI := gammaQCMetricSpace RStar hg hgenusStar hs.1 hs.2.1 hpSigma
    letI : Nonempty (TeichGamma (Classical.choose E)) :=
      ⟨TeichGamma.origin (Classical.choose E)⟩
    let G := gammaBersCoordinates R hg hgenus hΓ (s27g_actsFreely hp) hp
    let GStar := gammaBersCoordinates RStar hg hgenusStar hs.1 hs.2.1 hpSigma
    let hGStar := gammaBersCoordinates_isOpenEmbedding RStar hg hgenusStar hs.1 hs.2.1 hpSigma
    let eStar := hGStar.toOpenPartialHomeomorph GStar
    let RefJ := referenceGammaEquiv RStar R hg hgenusStar hgenus
      J.symm (originalMirror_referenceInverse_isQCRS R J hJ) hs.1 hΓ hpSigma hp
    let F : Z → Z := G ∘ RefJ ∘ eStar.symm
    let C := originalMirrorFiniteBersReflection R hg hgenus hΓ hp
    let HR := closedGammaHomeomorph R hg hgenus hΓ hp
    let rΓ : TG → TG := fun a => HR (originalTeichmullerReflection R J hJ (HR.symm a))
    ∀ (a : TG) (v : TangentSpace RI a),
      realCoord (rΓ a) (mfderiv RI RI rΓ a v) =
        fderiv ℂ F (C (G a)) (C (realCoord a v)) := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let : TopologicalSpace (ClosedSpace R) :=
    distanceTopology (Surface.ofRiemannSurface R.toRiemannSurface)
  let E := bsu24_mirror_group hΓ (s27g_actsFreely hp)
  let Γσ := Classical.choose E
  let Eσ := Classical.choose_spec E
  let σ := Classical.choose Eσ
  let hs := Classical.choose_spec Eσ
  let RStar := originalMirrorNative R.toSourceClosedRS
  let hgenusStar := originalMirrorNative_hasGenus R hgenus
  let hpSigma := originalMirrorUpperCover_isUniformization
    R.toSourceClosedRS p hp σ hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
  let := mΓ
  let := CG
  let := gammaQCMetricSpace RStar hg hgenusStar hs.1 hs.2.1 hpSigma
  let := gammaBersChartedSpace RStar hg hgenusStar hs.1 hs.2.1 hpSigma
  let : Nonempty TG := ⟨TeichGamma.origin Γ⟩
  let : Nonempty (TeichGamma Γσ) := ⟨TeichGamma.origin Γσ⟩
  let G := gammaBersCoordinates R hg hgenus hΓ (s27g_actsFreely hp) hp
  let GStar := gammaBersCoordinates RStar hg hgenusStar hs.1 hs.2.1 hpSigma
  let hG := gammaBersCoordinates_isOpenEmbedding R hg hgenus hΓ (s27g_actsFreely hp) hp
  let hGStar := gammaBersCoordinates_isOpenEmbedding RStar hg hgenusStar hs.1 hs.2.1 hpSigma
  let : IsManifold RI ω TG := hG.isManifold_singleton
  let e := hG.toOpenPartialHomeomorph G
  let eStar := hGStar.toOpenPartialHomeomorph GStar
  let RefJ := referenceGammaEquiv RStar R hg hgenusStar hgenus
    J.symm (originalMirror_referenceInverse_isQCRS R J hJ) hs.1 hΓ hpSigma hp
  let F : Z → Z := G ∘ RefJ ∘ eStar.symm
  let C := originalMirrorFiniteBersReflection R hg hgenus hΓ hp
  let HR := closedGammaHomeomorph R hg hgenus hΓ hp
  let r := originalTeichmullerReflection R J hJ
  let rΓ : TG → TG := fun a => HR (r (HR.symm a))
  let rho : BeltramiGamma Γ → BeltramiGamma Γσ :=
    fixedBersReflectionGamma σ hs.2.2.1 hs.2.2.2.1
  obtain ⟨wJ, hwJ⟩ := originalMirror_referenceLift R hΓ hp J
  change IsLift (fun τ => p (σ τ)) p J.symm wJ at hwJ
  have hRef : ContMDiff 𝓘(ℂ, Z) 𝓘(ℂ, Z) ω RefJ :=
    (referenceGammaEquiv_contMDiff_bothDirections RStar R hg hgenusStar hgenus
      J.symm (originalMirror_referenceInverse_isQCRS R J hJ)
      hs.1 hΓ hpSigma hp wJ hwJ).1
  have hGdiff : ContMDiff 𝓘(ℂ, Z) 𝓘(ℂ, Z) ω G := contMDiff_isOpenEmbedding hG
  have hF : DifferentiableOn ℂ F (range GStar) :=
    ((hGdiff.comp hRef).comp_contMDiffOn
      (contMDiffOn_isOpenEmbedding_symm hGStar)).contDiffOn.differentiableOn (by simp)
  have hcoordinateQ (q : ClosedSpace R) : G (HR (r q)) = F (C (G (HR q))) := by
    refine Quotient.inductionOn q ?_
    intro m
    let μ : BeltramiGamma Γ := Quotient.out (HR (mk m))
    have hclass : HR (mk m) = Quotient.mk _ μ := (Quotient.out_eq (HR (mk m))).symm
    have hsame := originalTeichmullerReflection_coefficientSquare R hg hgenus hΓ hp J hJ
      μ m hclass
    change HR (r (mk m)) = RefJ (Quotient.mk _ (rho μ)) at hsame
    have hfinite := originalMirrorFiniteBersReflection_coefficientSquare R hg hgenus hΓ hp μ
    change GStar (Quotient.mk _ (rho μ)) = C (G (Quotient.mk _ μ)) at hfinite
    erw [hsame, hclass, ← hfinite]
    change G (RefJ (Quotient.mk _ (rho μ))) =
      G (RefJ (eStar.symm (GStar (Quotient.mk _ (rho μ)))))
    erw [hGStar.toOpenPartialHomeomorph_left_inv]
  have hcoordinate (a : TG) : G (rΓ a) = F (C (G a)) := by
    simpa only [HR.apply_symm_apply] using hcoordinateQ (HR.symm a)
  have himage (a : TG) : C (G a) ∈ range GStar := by
    let μ : BeltramiGamma Γ := Quotient.out a
    have hfinite := originalMirrorFiniteBersReflection_coefficientSquare R hg hgenus hΓ hp μ
    change GStar (Quotient.mk _ (rho μ)) = C (G (Quotient.mk _ μ)) at hfinite
    refine ⟨Quotient.mk _ (rho μ), ?_⟩
    exact hfinite.trans (congrArg (fun b => C (G b)) (Quotient.out_eq a))
  let D := originalMirrorFiniteBersLinear R hg hgenus hΓ hp
  let CR : Z →L[ℝ] Z := (D.toContinuousLinearMap.restrictScalars ℝ).comp
    (starL' ℝ : Z ≃L[ℝ] Z).toContinuousLinearMap
  have hCR (z : Z) : CR z = C z :=
    (originalMirrorFiniteBersReflection_eq_linear R hg hgenus hΓ hp z).symm
  have hC (z : Z) : HasFDerivAt (fun x => C x) CR z := by
    exact CR.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun x => (hCR x).symm)
  have hc : Continuous rΓ := HR.continuous.comp
    ((originalTeichmullerReflection_continuous R J hJ).comp HR.symm.continuous)
  change ∀ (a : TG) (v : TangentSpace RI a),
    realCoord (rΓ a) (mfderiv RI RI rΓ a v) =
      fderiv ℂ F (C (G a)) (C (realCoord a v))
  intro a v
  have hFd : DifferentiableAt ℂ F (C (G a)) :=
    hF.differentiableAt (hGStar.isOpenMap.isOpen_range.mem_nhds (himage a))
  let T : Z →L[ℝ] Z := ((fderiv ℂ F (C (G a))).restrictScalars ℝ).comp CR
  have hFC : HasFDerivAt (fun x => F (C x)) T (G a) :=
    (hFd.hasFDerivAt.restrictScalars ℝ).comp (G a) (hC (G a))
  let f : Z → Z := G ∘ rΓ ∘ e.symm
  have hnear : f =ᶠ[𝓝 (G a)] fun x => F (C x) := by
    filter_upwards [hG.isOpenMap.isOpen_range.mem_nhds (mem_range_self a)] with x hx
    obtain ⟨b, rfl⟩ := hx
    change G (rΓ (e.symm (G b))) = F (C (G b))
    rw [hG.toOpenPartialHomeomorph_left_inv]
    exact hcoordinate b
  have hf : HasFDerivAt f T (G a) := hFC.congr_of_eventuallyEq hnear
  let L : TangentSpace RI a →L[ℝ] TangentSpace RI (rΓ a) :=
    (realCoord (rΓ a)).symm.toContinuousLinearMap.comp
      (T.comp (realCoord a).toContinuousLinearMap)
  have hL : HasMFDerivAt RI RI rΓ a L := by
    refine ⟨hc.continuousAt, ?_⟩
    change HasFDerivWithinAt f T (range RI) (G a)
    exact hf.hasFDerivWithinAt
  rw [hL.mfderiv]
  change fderiv ℂ F (C (G a)) (CR (realCoord a v)) =
    fderiv ℂ F (C (G a)) (C (realCoord a v))
  exact congrArg (fderiv ℂ F (C (G a))) (hCR (realCoord a v))

end LowDimensionalTopology.Geometry.Teichmuller.GeneralQC
