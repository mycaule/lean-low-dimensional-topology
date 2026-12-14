module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalReferenceRecentringActions
public import LowDimensionalTopology.Geometry.Teichmuller.NativeBersTranslationGlobalAnalytic

/-!
# The given reference's actual recentering derivative

The exact normalized composition at each coefficient gives the full Bers
translation square. Differentiating on the genuine open Bers image gives
the actual inverse-translation derivative and its literal harmonic
coefficient pullback by the same point-dependent postnormalizer.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport

open Surfaces GammaMeasurableBeltrami BersWeighted TeichmullerSpace

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ClosedRiemannSurface X) (R1 : ClosedRiemannSurface Y)
    {Γ Γ1 : Subgroup Deck} {p : ℍ → X} {p1 : ℍ → Y}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    (hp1 : let := R1.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ1 p1)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hΓ1 : LiZhongQC.IsFuchsian Γ1)
    (e : X ≃ₜ Y)
    (he : let := R.toRiemannAtlas.toChartedSpace
      let := R1.toRiemannAtlas.toChartedSpace; LiZhongQC.IsQCRS e)
    (w : ℍ ≃ₜ ℍ) (hw : LiZhongQC.IsLift p p1 e w)
    (ρ : Ball Γ) (M : Deck)
    (hM : ∀ τ : ℍ, normalizedUpperEquiv ρ τ = M • w τ)

include hg hgenus he in
/-- The actual reference change commutes with recentering on the full
genuine Bers image, using its derived point-dependent postnormalizer. -/
theorem givenReferenceBersMap_recentring :
    let := R.toRiemannAtlas.toChartedSpace
    let := R1.toRiemannAtlas.toChartedSpace
    ∀ ν : Ball Γ,
      let ν1 := givenReferenceChangedBall hp hp1 hΓ e w hw ρ M hM ν
      ∃ (α : Deck) (hα : ∀ z : ℍ, normalizedUpperEquiv ν1 z =
          α • normalizedUpperEquiv ν (w.symm z)),
        ∀ (φ : Automorphic Γ) (_hφ : φ ∈ coefficientBersImage hΓ),
          bersTranslation hΓ1 ν1 (givenReferenceBersMap hp hp1 hΓ e w hw ρ M hM φ) =
            referenceRecentringIsometry hp hp1 hΓ hΓ1 e w hw ν ν1 α hα
              (bersTranslation hΓ ν φ) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R1.toRiemannAtlas.toChartedSpace
  dsimp only
  intro ν
  let ν1 := givenReferenceChangedBall hp hp1 hΓ e w hw ρ M hM ν
  obtain ⟨α, hα⟩ := givenReferenceChangedBall_normalizedComposition
    R R1 hp hp1 hg hgenus hΓ e he w hw ρ M hM ν
  refine ⟨α, hα, ?_⟩
  intro φ hφ
  obtain ⟨η, rfl⟩ := (mem_coefficientBersImage_iff_coefficient hΓ φ).mp hφ
  let η1 := givenReferenceChangedBall hp hp1 hΓ e w hw ρ M hM η
  obtain ⟨αη, hη⟩ := givenReferenceChangedBall_normalizedComposition
    R R1 hp hp1 hg hgenus hΓ e he w hw ρ M hM η
  let κ := translatedBall hΓ ν η
  let κ1 := translatedBall hΓ1 ν1 η1
  have hrelative (z : ℍ) : normalizedUpperEquiv κ1 z =
      αη • normalizedUpperEquiv κ (α⁻¹ • z) := by
    obtain ⟨x, rfl⟩ := (normalizedUpperEquiv ν1).surjective z
    change normalizedUpperEquiv (translatedBall hΓ1 ν1 η1) (normalizedUpperEquiv ν1 x) =
      αη • normalizedUpperEquiv (translatedBall hΓ ν η) (α⁻¹ • normalizedUpperEquiv ν1 x)
    rw [normalizedUpperEquiv_translatedBall_comp, hη]
    have hi : α⁻¹ • normalizedUpperEquiv ν1 x = normalizedUpperEquiv ν (w.symm x) := by
      rw [hα, inv_smul_smul]
    rw [hi, normalizedUpperEquiv_translatedBall_comp]
  have hraw :
      LiZhongQC.bersFunction (planeRepresentative κ1.val.val) =
        realMobiusPullback α⁻¹ (LiZhongQC.bersFunction (planeRepresentative κ.val.val)) :=
    rawBers_realMobiusPullback_of_symmetricPostcomp
      (toSourceGamma κ).val (toSourceGamma κ1).val αη α⁻¹ (fun z hz => by
        change normalizedMap κ1 z =
          LiZhongQC.mobiusFn (αη 0 0) (αη 0 1) (αη 1 0) (αη 1 1)
            (normalizedMap κ
              (LiZhongQC.mobiusFn (α⁻¹ 0 0) (α⁻¹ 0 1) (α⁻¹ 1 0) (α⁻¹ 1 1) z))
        have heq := congrArg (fun q : ℍ => (q : ℂ)) (hrelative ⟨z, hz⟩)
        simpa only [normalizedUpperEquiv_coe, LiZhongQC.h23l_b_coe_smul,
          LiZhongQC.mobiusFn] using heq)
  have hleft :
      bersTranslation hΓ1 ν1
          (givenReferenceBersMap hp hp1 hΓ e w hw ρ M hM (automorphicProjection hΓ η.val)) =
        automorphicProjection (deformedGroup_spec hΓ1 ν1).1 κ1.val :=
    (congrArg (bersTranslation hΓ1 ν1)
      (givenReferenceBersMap_projection hp hp1 hΓ hΓ1 e w hw ρ M hM η)).trans
        (bersTranslation_automorphicProjection hΓ1 ν1 η1)
  have hright : bersTranslation hΓ ν (automorphicProjection hΓ η.val) =
      automorphicProjection (deformedGroup_spec hΓ ν).1 κ.val :=
    bersTranslation_automorphicProjection hΓ ν η
  apply Automorphic.toSource_injective
  apply Subtype.ext
  calc
    _ = LiZhongQC.bersFunction (planeRepresentative κ1.val.val) :=
      (congrArg (fun ψ : Automorphic (deformedGroup hΓ1 ν1) =>
        (ψ.toSource : ℂ → ℂ)) hleft).trans
          (automorphicProjection_toSource_eq (deformedGroup_spec hΓ1 ν1).1
            κ1.val (Ball.norm_lt_one κ1))
    _ = realMobiusPullback α⁻¹
        (LiZhongQC.bersFunction (planeRepresentative κ.val.val)) := hraw
    _ = realMobiusPullback α⁻¹
        ((bersTranslation hΓ ν (automorphicProjection hΓ η.val)).toSource : ℂ → ℂ) :=
      congrArg (realMobiusPullback α⁻¹)
        ((congrArg (fun ψ : Automorphic (deformedGroup hΓ ν) =>
          (ψ.toSource : ℂ → ℂ)) hright).trans
            (automorphicProjection_toSource_eq (deformedGroup_spec hΓ ν).1
              κ.val (Ball.norm_lt_one κ))).symm
    _ = _ :=
      (referenceRecentringIsometry_toSource hp hp1 hΓ hΓ1 e w hw ν ν1 α hα
        (bersTranslation hΓ ν (automorphicProjection hΓ η.val))).symm

include he in
/-- The original reference derivative intertwines the genuine recentering
derivatives and has the exact same postnormalized harmonic pullback. -/
theorem givenReferenceBersMap_recentringDerivative (hgenus1 : R1.HasGenus g) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R1.toRiemannAtlas.toChartedSpace
    ∀ ν : Ball Γ,
      let ν1 := givenReferenceChangedBall hp hp1 hΓ e w hw ρ M hM ν
      ∃ (α : Deck) (hα : ∀ z : ℍ, normalizedUpperEquiv ν1 z =
          α • normalizedUpperEquiv ν (w.symm z)),
        let G := givenReferenceBersMap hp hp1 hΓ e w hw ρ M hM
        let J := referenceRecentringIsometry hp hp1 hΓ hΓ1 e w hw ν ν1 α hα
        let Eν := inverseBersDerivativeEquiv R hp hg hgenus hΓ ν
        let Eν1 := inverseBersDerivativeEquiv R1 hp1 hg hgenus1 hΓ1 ν1
        Eν1.symm.toContinuousLinearMap.comp (fderiv ℂ G (baseBersValue hΓ ν)) =
            J.toContinuousLinearEquiv.toContinuousLinearMap.comp Eν.symm.toContinuousLinearMap ∧
          ∀ v : Automorphic Γ,
            (ahlforsWeill (Eν1.symm (fderiv ℂ G (baseBersValue hΓ ν) v))).val =
              GammaMeasurableBeltrami.pullback α⁻¹ (ahlforsWeill (Eν.symm v)).val := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R1.toRiemannAtlas.toChartedSpace
  dsimp only
  intro ν
  let ν1 := givenReferenceChangedBall hp hp1 hΓ e w hw ρ M hM ν
  obtain ⟨α, hα, hn⟩ := givenReferenceBersMap_recentring
    R R1 hp hp1 hg hgenus hΓ hΓ1 e he w hw ρ M hM ν
  let G := givenReferenceBersMap hp hp1 hΓ e w hw ρ M hM
  let J := referenceRecentringIsometry hp hp1 hΓ hΓ1 e w hw ν ν1 α hα
  let Eν := inverseBersDerivativeEquiv R hp hg hgenus hΓ ν
  let Eν1 := inverseBersDerivativeEquiv R1 hp1 hg hgenus1 hΓ1 ν1
  let b := baseBersValue hΓ ν
  have hmem : b ∈ coefficientBersImage hΓ :=
    (mem_coefficientBersImage_iff_coefficient hΓ b).mpr ⟨ν, rfl⟩
  have hcenter : G b = baseBersValue hΓ1 ν1 :=
    givenReferenceBersMap_projection hp hp1 hΓ hΓ1 e w hw ρ M hM ν
  have hG : DifferentiableAt ℂ G b :=
    ((givenReferenceBersMap_analytic_bothDirections R R1 hg hgenus hΓ hΓ1 hp hp1
      e w hw ρ M hM).1 b hmem).differentiableAt
  have hν1 : HasFDerivAt (bersTranslation hΓ1 ν1) Eν1.symm.toContinuousLinearMap (G b) := by
    rw [hcenter]
    exact hasFDerivAt_bersTranslation R1 hp1 hg hgenus1 hΓ1 ν1
  have hleft := hν1.comp b hG.hasFDerivAt
  have hright := J.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp b
    (hasFDerivAt_bersTranslation R hp hg hgenus hΓ ν)
  have heq : (fun φ : Automorphic Γ => bersTranslation hΓ1 ν1 (G φ)) =ᶠ[𝓝 b]
      (fun φ : Automorphic Γ => J (bersTranslation hΓ ν φ)) := by
    filter_upwards [(isOpen_coefficientBersImage R hp hg hgenus hΓ).mem_nhds hmem]
      with φ hφ
    exact hn φ hφ
  have hd : Eν1.symm.toContinuousLinearMap.comp (fderiv ℂ G b) =
      J.toContinuousLinearEquiv.toContinuousLinearMap.comp Eν.symm.toContinuousLinearMap :=
    (hleft.congr_of_eventuallyEq heq.symm).unique hright
  refine ⟨α, hα, hd, ?_⟩
  intro v
  let φ := Eν.symm v
  let ψ := Eν1.symm (fderiv ℂ G b v)
  have hv : ψ = J φ :=
    congrArg (fun L : Automorphic Γ →L[ℂ] Automorphic (deformedGroup hΓ1 ν1) => L v) hd
  have hs : (ψ.toSource : ℂ → ℂ) = realMobiusPullback α⁻¹ (φ.toSource : ℂ → ℂ) :=
    (congrArg (fun q : Automorphic (deformedGroup hΓ1 ν1) => (q.toSource : ℂ → ℂ)) hv).trans
      (referenceRecentringIsometry_toSource hp hp1 hΓ hΓ1 e w hw ν ν1 α hα φ)
  exact ahlforsWeill_realMobiusPullback α⁻¹ φ ψ hs

end LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport
