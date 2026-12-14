/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNAllLiftedPantsOrbits
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPeripheralOrbitComparison

/-! The literal Nielsen exact stabilizer is the action stabilizer of the
SAME actual disc chamber. Its actual free basis therefore feeds the orbit
comparison construction without a new group-identification certificate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Pointwise
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius DiscreteGroups
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ} {inc : OriginalFNCuffIncidence g}
local instance : MulAction M.group extendedUnitDisc :=
  mobiusDomainAction (unitDiscMobiusInvariantDomain M.group M.invariant)

/-- Exact membership in the actual chamber action stabilizer is precisely
membership in the original literal Nielsen stabilizer. -/
theorem OriginalFNRealization.discPantsLift_stabilizer_mem
    (D : OriginalFNRealization M inc) (a : Fin (2 * g - 2)) (γ : M.group) :
    γ ∈ MulAction.stabilizer M.group (D.discPantsLift a) ↔
      γ.val ∈ pantsNielsenStabilizer M (D.component a).val (D.pants a).seed := by
  have himage : Subtype.val '' ((fun u : extendedUnitDisc => γ • u) '' D.discPantsLift a) =
      γ.val.val '' (Subtype.val '' D.discPantsLift a) := by
    rw [image_image, image_image]
    rfl
  constructor
  · intro hγ
    refine ⟨γ.property, ?_⟩
    change γ.val.val '' (Subtype.val '' D.discPantsLift a) = Subtype.val '' D.discPantsLift a
    have he : (fun u : extendedUnitDisc => γ • u) '' D.discPantsLift a = D.discPantsLift a := hγ
    rw [← himage, he]
  · intro hγ
    change (fun u : extendedUnitDisc => γ • u) '' D.discPantsLift a = D.discPantsLift a
    apply Set.image_injective.mpr Subtype.val_injective
    rw [himage]
    exact hγ.2

/-- The SAME underlying deck transformation identifies the intrinsic
Nielsen stabilizer with the stabilizer of the entire actual chosen chamber. -/
def OriginalFNRealization.discPantsLift_stabilizerEquiv
    (D : OriginalFNRealization M inc) (a : Fin (2 * g - 2)) :
    pantsNielsenStabilizer M (D.component a).val (D.pants a).seed ≃*
      MulAction.stabilizer M.group (D.discPantsLift a) where
  toFun k := ⟨⟨k.val, k.property.1⟩,
    (D.discPantsLift_stabilizer_mem a ⟨k.val, k.property.1⟩).mpr k.property⟩
  invFun k := ⟨k.val.val, (D.discPantsLift_stabilizer_mem a k.val).mp k.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_mul' _ _ := Subtype.ext (Subtype.ext rfl)

/-- A given actual peripheral basis is retained in the chamber action
stabilizer, with each original underlying geometric deck word unchanged. -/
def OriginalFNRealization.discPantsLift_basis
    (D : OriginalFNRealization M inc) (a : Fin (2 * g - 2))
    (b : FreeGroupBasis (Fin 2)
      (pantsNielsenStabilizer M (D.component a).val (D.pants a).seed)) :
    FreeGroupBasis (Fin 2) (MulAction.stabilizer M.group (D.discPantsLift a)) :=
  b.map (D.discPantsLift_stabilizerEquiv a)

theorem OriginalFNRealization.discPantsLift_basis_val
    (D : OriginalFNRealization M inc) (a : Fin (2 * g - 2))
    (b : FreeGroupBasis (Fin 2)
      (pantsNielsenStabilizer M (D.component a).val (D.pants a).seed)) (i : Fin 2) :
    ((D.discPantsLift_basis a b i).val).val = (b i).val := rfl

end LowDimensionalTopology.Geometry.Teichmuller
