/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalDeformedSmoothRepresentative
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNSignedPathIdentification
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCuffFixedWord
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalQuasiconformalSmoothing
public import LowDimensionalTopology.Unproved.Teichmuller.OriginalFNDeformedReferenceMarking

/-! The actual unit curve after changing reference to a normalized deformed target.
The prescribed loop and deck element are kept by oriented free homotopy. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces Surfaces.HandlePresentation GammaMeasurableBeltrami

open NormalizedCoefficientTransport

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0,0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    (D₀ : OriginalFNRealization M inc)

variable
    (hU : Unproved.Teichmuller.OriginalFNTwistPhaseAnalytic R hg hgenus hA hAlt D₀)
    (φ : C(nativeFrickeImage hA, Fin (3*g-3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3*g-3) → ℝ))
    (hφ : ∀ (m : MarkedRiemannSurface.{0,0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D₁ : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D₁)
      (j : Fin (3*g-3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m,rfl⟩⟩ j = D₁.phase j)
    (hΘ : ∀ j, Circle.exp ∘ (fun t => Θ t j) = fun t => φ t j)
    (hRigid : Unproved.Teichmuller.OriginalFNMarkedCoordinateRigidity
      R hg hgenus hA hAlt D₀ φ Θ)
    (hRealize : Unproved.Teichmuller.OriginalFNMarkedGluingRealization
      R hg hgenus hA hAlt D₀ φ Θ)

set_option backward.isDefEq.respectTransparency false in
/-- At every coefficient, each geometric left label realizes the exact raw
angular coefficient for the same inverse-coordinate curve, in every specified
positive full-cuff normalization of the actual deformed cover. -/
theorem originalFNSameCurveDeformedReferenceMarking_proved
    (left : Fin (3 * g - 3) → Fin 2)
    (hleft : ∀ j, OriginalFNCopyLeftGerm D₀ j (left j)) :
    Unproved.Teichmuller.OriginalFNSameCurveDeformedReferenceMarking R hp hg hgenus
      hΓ hfree hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize left := by
  let := R.toRiemannAtlas.toChartedSpace
  intro ν
  let Y := deformedNativeSurface R hgenus hΓ hp ν
  let := Y.toRiemannAtlas.toChartedSpace
  let hY := deformedNativeSurface_hasGenus R hgenus hΓ hp ν
  let eY := deformedTargetMarking R hgenus hΓ hp ν
  let hqc := deformedTargetMarking_nativeQC R hp hgenus hΓ ν
  let hpY := deformedNativeSurface_uniformization R hgenus hΓ hp ν
  let a := coefficientProjectionBall R hg hgenus
    (canonicalHandleGroupPresentation g) hΓ hfree hp ν
  obtain ⟨K, hK⟩ := hqc
  obtain ⟨F, hF, hhom, _⟩ := quasiconformalSmoothing_proved R Y eY K hK.1 hK 1 zero_lt_one
  let m : MarkedRiemannSurface.{0, 0} R :=
    { carrier := (deformedTargetSource R hgenus hΓ hp ν).carrier
      topology := inferInstance
      surface := Y
      marking := F
      orientation_preserving := hF }
  have hm : a = mk m := coefficientProjectionBall_eq_mk_deformed R hp hg hgenus hΓ hfree ν F hF hhom
  obtain ⟨N, hN⟩ := exists_hyperbolicSurfaceModel_of_uniformization Y.toRiemannSurface hpY
  obtain ⟨D, hD⟩ := D₀.exists_marked_realization hg hgenus m N
  obtain ⟨l, hl, ht⟩ := originalFNBookLeftCopyTransport_proved D₀
  dsimp only
  intro j A Q s hs hAΔ hcov hQA _hsep
  have hbj : OriginalFNCopyLeftGerm D j (left j) := by
    rw [(D₀.existsUnique_copyLeftGerm j).unique (hleft j) (hl j)]
    exact ht m N D hD j
  have hfree' := LiZhongQC.s30b_fh_trans
    (LiZhongQC.s30b_fh_symm (LiZhongQC.s30b_fh_of_homotopic hhom (D₀.cuff j).toLoop))
    (hD.cuff_orientation j)
  have hcov' := covers_of_oriented_free_homotopy hpY A hAΔ hcov hfree'
  have hpN : LiZhongQC.IsUniformization (deformedGroup hΓ ν) N.halfPlaneCover := hN.symm ▸ hpY
  have hcN : LiZhongQC.Covers N.halfPlaneCover A (D.cuff j).toLoop := hN.symm ▸ hcov'
  obtain ⟨μ, hclass, hcoeff⟩ := sameOriginalFN_unitCurve_prescribed_markings R hg hgenus
    hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize m hY eY ⟨K, hK⟩ hhom D hD hpN j (left j)
    hbj A Q s hs hAΔ hcN hQA
  refine ⟨μ, ?_, ?_⟩
  · rw [show coefficientProjectionBall R hg hgenus
        (canonicalHandleGroupPresentation g) hΓ hfree hp ν = mk m from hm]
    exact hclass
  · rw [hN] at hcoeff
    exact hcoeff

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
