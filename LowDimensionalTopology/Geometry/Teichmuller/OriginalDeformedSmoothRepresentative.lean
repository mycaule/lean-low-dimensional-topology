/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNReferenceChangePhase
public import LowDimensionalTopology.Geometry.Teichmuller.DeformedReferenceChangeDerivative

/-! Every smooth representative homotopic to the normalized deformation has
precisely its original coefficient projection as marked class. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces Surfaces.HandlePresentation GammaMeasurableBeltrami

open NormalizedCoefficientTransport

/-- The actual deformed marking and a positive smooth replacement determine
the same point of the original space. -/
theorem coefficientProjectionBall_eq_mk_deformed
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ) (ν : Ball Γ)
    (F : SmoothSurfaceEquiv R.toRiemannSurface
      (deformedNativeSurface R hgenus hΓ hp ν).toRiemannSurface)
    (hF : PreservesComplexOrientation R.toRiemannAtlas
      (deformedNativeSurface R hgenus hΓ hp ν).toRiemannAtlas F.toHomeomorph)
    (hhom : ContinuousMap.Homotopic (ContinuousMap.ofClass F.toHomeomorph)
      (ContinuousMap.ofClass (deformedTargetMarking R hgenus hΓ hp ν))) :
    coefficientProjectionBall R hg hgenus (canonicalHandleGroupPresentation g) hΓ hfree hp ν =
      mk ({ carrier := (deformedTargetSource R hgenus hΓ hp ν).carrier
            topology := inferInstance
            surface := deformedNativeSurface R hgenus hΓ hp ν
            marking := F
            orientation_preserving := hF } : MarkedRiemannSurface.{0, 0} R) := by
  let := R.toRiemannAtlas.toChartedSpace
  let Y := deformedNativeSurface R hgenus hΓ hp ν
  let := Y.toRiemannAtlas.toChartedSpace
  let hY := deformedNativeSurface_hasGenus R hgenus hΓ hp ν
  let eY := deformedTargetMarking R hgenus hΓ hp ν
  let hqc := deformedTargetMarking_nativeQC R hp hgenus hΓ ν
  let a := coefficientProjectionBall R hg hgenus
    (canonicalHandleGroupPresentation g) hΓ hfree hp ν
  let B := deformedReferenceChangeEquiv R hp hg hgenus hΓ ν
  obtain ⟨K, hK⟩ := hqc
  let m : MarkedRiemannSurface.{0, 0} R :=
    { carrier := (deformedTargetSource R hgenus hΓ hp ν).carrier
      topology := inferInstance
      surface := Y
      marking := F
      orientation_preserving := hF }
  have hbase : B a = basePoint Y := by
    have h := deformedReferenceChangeEquiv_base R hp hg hgenus hΓ hfree ν
    rw [coefficientProjection_ball] at h
    exact h
  have hm : a = mk m := by
    apply B.injective
    rw [hbase]
    have hcomp := originalFN_referenceChange_composed_marking R hg hgenus m hY eY
      ⟨K, hK⟩ hhom (MarkedRiemannSurface.refl Y)
    have hid : mk (originalFNComposedMarkedSurface m (MarkedRiemannSurface.refl Y)) = mk m := by
      apply Quotient.sound
      exact ⟨Homeomorph.refl m.carrier, RiemannAnalyticMap.id Y.toRiemannAtlas,
        ContinuousMap.Homotopic.refl m.markingMap⟩
    rw [hid] at hcomp
    exact hcomp.symm
  exact hm

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
