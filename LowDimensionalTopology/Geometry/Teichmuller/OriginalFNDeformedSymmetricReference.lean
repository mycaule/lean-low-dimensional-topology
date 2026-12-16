/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPhaseOneReflection
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCompatibleDeformedSymmetricReferenceProof

/-! The actual phase-one reflection supplies a symmetric marked target;
normalized coefficient realization then gives the complete original
deformed symmetric reference with its positive smooth marking. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation GammaMeasurableBeltrami NormalizedCoefficientTransport

/-- The complete original compatible deformed symmetric-reference
proposition, with the same actual ordered pants incidence and marking. -/
theorem originalFNCompatibleDeformedSymmetricReference_proved
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc) :
    ∃ ν : Ball Γ,
      let Yν := deformedNativeSurface R hgenus hΓ hp ν
      let eν := deformedTargetMarking R hgenus hΓ hp ν
      ∃ (F : SmoothSurfaceEquiv R.toRiemannSurface Yν.toRiemannSurface)
        (hF : PreservesComplexOrientation
          R.toRiemannAtlas Yν.toRiemannAtlas F.toHomeomorph),
        ContinuousMap.Homotopic (ContinuousMap.ofClass F.toHomeomorph)
          (ContinuousMap.ofClass eν) ∧
        let mν : MarkedRiemannSurface.{0, 0} R :=
          { carrier := (deformedTargetSource R hgenus hΓ hp ν).carrier
            topology := inferInstance
            surface := Yν
            marking := F
            orientation_preserving := hF }
        ∃ (N : HyperbolicSurfaceModel Yν.toRiemannSurface)
          (D' : OriginalFNRealization N inc)
          (_transport : OriginalFNMarkedTransport D₀ mν D')
          (J : (deformedTargetSource R hgenus hΓ hp ν).carrier ≃ₜ
            (deformedTargetSource R hgenus hΓ hp ν).carrier),
          @LiZhongQC.IsAnticonformalInvolution
            (deformedTargetSource R hgenus hΓ hp ν).carrier inferInstance
            Yν.toRiemannAtlas.toChartedSpace J ∧
          (∀ j, J '' Set.range (D'.cuff j).curve = Set.range (D'.cuff j).curve) ∧
          (∀ a, J '' (D'.component a).val = (D'.component a).val) :=
  originalFNCompatibleDeformedSymmetricReference_of_marked R hp hg hgenus hΓ D₀
    (OriginalFNRealization.exists_marked_symmetric_reference R hg hgenus D₀)

end LowDimensionalTopology.Geometry.Teichmuller
