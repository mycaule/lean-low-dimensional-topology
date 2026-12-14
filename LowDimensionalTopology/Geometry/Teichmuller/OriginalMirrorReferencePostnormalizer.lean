module

public import LowDimensionalTopology.Geometry.Teichmuller.NormalizerNormalizedComposition
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMirrorReferenceMobius
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMirroredMarked

/-!
# The actual point-dependent postnormalizer of the given mirror reference

The original changed coefficient represents the actual precomposed marking.
The existing normalized-lift uniqueness theorem therefore supplies its real
postnormalizer. The given lift, base normalization, and point-dependent
postnormalizer remain distinct.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport

open Surfaces GammaMeasurableBeltrami TeichmullerSpace

/-- The actual given two-reference coefficient change has its own real
postnormalizer at every original coefficient. -/
theorem givenReferenceChangedBall_normalizedComposition
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ClosedRiemannSurface X) (R1 : ClosedRiemannSurface Y)
    {Γ Γ1 : Subgroup Deck} {p : ℍ → X} {p1 : ℍ → Y}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    (hp1 : let := R1.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ1 p1)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) (hΓ : LiZhongQC.IsFuchsian Γ)
    (e : X ≃ₜ Y)
    (he : let := R.toRiemannAtlas.toChartedSpace
      let := R1.toRiemannAtlas.toChartedSpace; LiZhongQC.IsQCRS e)
    (w : ℍ ≃ₜ ℍ) (hw : LiZhongQC.IsLift p p1 e w)
    (ρ : Ball Γ) (M : Deck)
    (hM : ∀ τ : ℍ, normalizedUpperEquiv ρ τ = M • w τ) (μ : Ball Γ) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R1.toRiemannAtlas.toChartedSpace
    ∃ α : Deck, ∀ τ : ℍ,
      normalizedUpperEquiv (givenReferenceChangedBall hp hp1 hΓ e w hw ρ M hM μ) τ =
        α • normalizedUpperEquiv μ (w.symm τ) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R1.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R1.toRiemannAtlas.isManifold
  let μnew := givenReferenceChangedBall hp hp1 hΓ e w hw ρ M hM μ
  obtain ⟨m, _, hm, _⟩ := exists_coefficientProjectionBall_realization R hg hgenus
    (canonicalHandleGroupPresentation g) hΓ (LiZhongQC.s27g_actsFreely hp) hp μ
  obtain ⟨F, hF, hpS, hN, _, _⟩ :=
    LiZhongQC.s27u_uniformization_transport hp m.marking m.qc
  obtain ⟨k, hk0, hk1, hmbound⟩ := LiZhongQC.s27v_liftCoeff_bound hp m
  have hsym := LiZhongQC.s27u_fSym_congr_ae hk0 hk1 hmbound
    (norm_nonneg μ.val.val) (Ball.norm_lt_one μ)
    (planeRepresentative_isBeltramiCoeff μ.val.val) hm
  have hFμ : ∀ τ : ℍ, F τ = normalizedUpperEquiv μ τ := by
    intro τ
    apply UpperHalfPlane.ext
    change (F τ : ℂ) = LiZhongQC.fMuSym (planeRepresentative μ.val.val) τ
    rw [← LiZhongQC.s33v_fSym_eq]
    exact (hF τ).trans (congrFun hsym (τ : ℂ))
  have hc := SourceReferenceChange.marked_liftCoeff_eq_mobiusTranslated
    e he w hw hp1 hΓ ρ μ M hM m hpS F hN.1 hFμ
  have hμnew : planeRepresentative μnew.val.val =ᵐ[volume.restrict LiZhongQC.upperHalf]
      LiZhongQC.s27u_liftCoeff p1 (SourceReferenceChange.marked e he m).marking := by
    filter_upwards [givenReferenceChangedBall_source_ae hp hp1 hΓ e w hw ρ M hM μ,
      ae_restrict_mem LiZhongQC.isOpen_upperHalf.measurableSet] with z hz hzU
    exact hz.trans (hc hzU).symm
  obtain ⟨α, hα, _, _⟩ := givenLift_sameCoefficient_real_normalizer hp1 hpS
    (SourceReferenceChange.marked e he m).marking
    (SourceReferenceChange.marked e he m).qc (w.symm.trans F)
    (SourceReferenceChange.marked_isLift e he w hw m F hN.1) μnew hμnew
  exact ⟨α, fun τ => by simpa only [Homeomorph.trans_apply, hFμ] using hα τ⟩

end LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport

namespace LowDimensionalTopology.Geometry.Teichmuller.GeneralQC

open Surfaces LiZhongQC GammaMeasurableBeltrami NormalizedCoefficientTransport TeichmullerSpace

/-- The selected mirror cover and the original given involution determine
both the base lift and every required point-dependent real postnormalizer. -/
theorem originalMirror_referencePostnormalizer
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) (hΓ : IsFuchsian Γ)
    (J : X ≃ₜ X)
    (hJ : @IsAnticonformalInvolution X inferInstance R.toRiemannAtlas.toChartedSpace J) :
    let := R.toRiemannAtlas.toChartedSpace
    let E := bsu24_mirror_group hΓ (s27g_actsFreely hp)
    let Γσ := Classical.choose E
    let Eσ := Classical.choose_spec E
    let σ := Classical.choose Eσ
    let hs := Classical.choose_spec Eσ
    let RStar := originalMirrorNative R.toSourceClosedRS
    let hpSigma := originalMirrorUpperCover_isUniformization
      R.toSourceClosedRS p hp σ hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
    ∃ (wJ : ℍ ≃ₜ ℍ) (M : Deck)
      (hwJ : IsLift (fun τ => p (σ τ)) p J.symm wJ)
      (hM : ∀ τ : ℍ, normalizedUpperEquiv (zeroCoefficient Γσ) τ = M • wJ τ),
      ∀ ν : Ball Γσ, ∃ α : Deck, ∀ τ : ℍ,
        normalizedUpperEquiv
          (@givenReferenceChangedBall X X inferInstance RStar.toRiemannAtlas.toChartedSpace
            inferInstance R.toRiemannAtlas.toChartedSpace Γσ Γ
            (fun t => p (σ t)) p hpSigma hp hs.1 J.symm wJ hwJ
            (zeroCoefficient Γσ) M hM ν) τ =
          α • normalizedUpperEquiv ν (wJ.symm τ) := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let E := bsu24_mirror_group hΓ (s27g_actsFreely hp)
  let Γσ := Classical.choose E
  let Eσ := Classical.choose_spec E
  let σ := Classical.choose Eσ
  let hs := Classical.choose_spec Eσ
  let RStar := originalMirrorNative R.toSourceClosedRS
  let hgenusStar := originalMirrorNative_hasGenus R hgenus
  let hpSigma := originalMirrorUpperCover_isUniformization
    R.toSourceClosedRS p hp σ hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
  obtain ⟨wJ, M, hwJ, hM⟩ := originalMirror_referenceZeroNormalization R hp hΓ J hJ
  refine ⟨wJ, M, hwJ, hM, fun ν => ?_⟩
  exact givenReferenceChangedBall_normalizedComposition RStar R hpSigma hp hg hgenusStar hs.1
    J.symm (originalMirror_referenceInverse_isQCRS R J hJ) wJ hwJ
    (zeroCoefficient Γσ) M hM ν

end LowDimensionalTopology.Geometry.Teichmuller.GeneralQC
