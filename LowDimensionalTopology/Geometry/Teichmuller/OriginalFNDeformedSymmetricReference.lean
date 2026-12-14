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
open Surfaces Surfaces.HandlePresentation GammaMeasurableBeltrami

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
    Unproved.Teichmuller.OriginalFNCompatibleDeformedSymmetricReference
      R hp hg hgenus hΓ D₀ :=
  originalFNCompatibleDeformedSymmetricReference_of_marked R hp hg hgenus hΓ D₀
    (OriginalFNRealization.exists_marked_symmetric_reference R hg hgenus D₀)

end LowDimensionalTopology.Geometry.Teichmuller
