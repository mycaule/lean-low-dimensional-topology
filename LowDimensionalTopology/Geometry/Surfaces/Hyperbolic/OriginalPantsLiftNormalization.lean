module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PantsNielsenExtension
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalAnticonformalIsometricLift

/-!
# Normalize the actual lift of a pants-preserving reflection

An actual deck transformation moves a lift of the given surface map to the
same chosen component. For an anticonformal involution the lift is constructed
from its genuine covering isometry. No extra component-lift certificate is
assumed. Intrinsic cuff permutations and seam feet are not asserted here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

/-- Normalize an actual covering lift by a genuine original deck element so
that it preserves the selected preimage component of the same pants region. -/
theorem HyperbolicSurfaceModel.exists_component_preserving_discLift
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (hP : IsPathConnected P)
    (z : M.discCover ⁻¹' P) (J : X ≃ₜ X) (hJP : J '' P = P)
    (e : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (he : ∀ u, M.discCover (e u) = J (M.discCover u)) :
    ∃ (a : M.group) (f : extendedUnitDisc ≃ₜ extendedUnitDisc),
      (∀ u, (f u).val = a.val.val (e u).val) ∧
      (∀ u, M.discCover (f u) = J (M.discCover u)) ∧
      f '' connectedComponentIn (M.discCover ⁻¹' P) z.val =
        connectedComponentIn (M.discCover ⁻¹' P) z.val := by
  let : MulAction M.group extendedUnitDisc :=
    mobiusDomainAction (unitDiscMobiusInvariantDomain M.group M.invariant)
  let : ContinuousConstSMul M.group extendedUnitDisc :=
    mobiusDomainContinuousConstSMul (unitDiscMobiusInvariantDomain M.group M.invariant)
  have hp (a : M.group) (u : extendedUnitDisc) : M.discCover (a • u) = M.discCover u := by
    change M.homeomorph.symm
      (mobiusDomainProjection (unitDiscMobiusInvariantDomain M.group M.invariant) (a • u)) = _
    apply congrArg M.homeomorph.symm
    exact Quotient.sound ⟨a, rfl⟩
  have hjiff (x : X) : J x ∈ P ↔ x ∈ P := by
    constructor
    · intro hx
      rw [← hJP] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      exact J.injective hyx ▸ hy
    · intro hx
      rw [← hJP]
      exact mem_image_of_mem J hx
  let : PathConnectedSpace P := isPathConnected_iff_pathConnectedSpace.mp hP
  have hs := IsCoveringMap.comp_subtypeVal_pathComponent_surjective
    (M.discCover_covering.restrictPreimage P) z
  obtain ⟨v, hv⟩ := hs ⟨J (M.discCover z.val), (hjiff _).mpr z.property⟩
  have hvC : v.val.val ∈ connectedComponentIn (M.discCover ⁻¹' P) z.val := by
    rw [connectedComponentIn_eq_image z.property]
    exact ⟨v.val, pathComponent_subset_component z v.property, rfl⟩
  have hvp : M.discCover v.val.val = J (M.discCover z.val) := congrArg Subtype.val hv
  have hquot :
      mobiusDomainProjection (unitDiscMobiusInvariantDomain M.group M.invariant) v.val.val =
        mobiusDomainProjection (unitDiscMobiusInvariantDomain M.group M.invariant) (e z.val) :=
    M.homeomorph.symm.injective (hvp.trans (he z.val).symm)
  obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp
    (MulAction.orbitRel_apply.mp (Quotient.exact hquot))
  let f : extendedUnitDisc ≃ₜ extendedUnitDisc := e.trans (Homeomorph.smul a)
  have hfe (u : extendedUnitDisc) : f u = a • e u := rfl
  have hfc (u : extendedUnitDisc) : M.discCover (f u) = J (M.discCover u) := by
    rw [hfe, hp, he]
  have hfU : f '' (M.discCover ⁻¹' P) = M.discCover ⁻¹' P := by
    ext u
    constructor
    · rintro ⟨w, hw, rfl⟩
      change M.discCover (f w) ∈ P
      rw [hfc]
      exact (hjiff _).mpr hw
    · intro hu
      refine ⟨f.symm u, ?_, f.apply_symm_apply u⟩
      change M.discCover (f.symm u) ∈ P
      apply (hjiff _).mp
      rw [← hfc, f.apply_symm_apply]
      exact hu
  have hfz : f z.val = v.val.val := ha
  have hfC := f.image_connectedComponentIn z.property
  rw [hfU, hfz] at hfC
  refine ⟨a, f, ?_, hfc, ?_⟩
  · intro u
    rfl
  · exact hfC.trans (connectedComponentIn_eq hvC).symm


/-- The same given anticonformal involution has a lift preserving the chosen
component of the actual original pants; no lift is supplied as a premise. -/
theorem HyperbolicSurfaceModel.exists_originalPants_preserving_discLift
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) (P : Set X)
    (hP : IsHyperbolicPairOfPants M P) (z : M.discCover ⁻¹' P)
    (J : X ≃ₜ X)
    (hJ : @LiZhongQC.IsAnticonformalInvolution X inferInstance
      R.toRiemannAtlas.toChartedSpace J) (hJP : J '' P = P) :
    ∃ f : extendedUnitDisc ≃ₜ extendedUnitDisc,
      (∀ u, M.discCover (f u) = J (M.discCover u)) ∧
      f '' connectedComponentIn (M.discCover ⁻¹' P) z.val =
        connectedComponentIn (M.discCover ⁻¹' P) z.val := by
  obtain ⟨ι, hι⟩ := M.exists_originalAnticonformal_isometricLift R J hJ
  let C : ℍ ≃ₜ extendedUnitDisc := cayleyHomeomorph.trans discFiniteHomeomorph.symm
  let e : extendedUnitDisc ≃ₜ extendedUnitDisc :=
    C.symm.trans (ι.toHomeomorph.trans C)
  have hC (u : extendedUnitDisc) : M.halfPlaneCover (C.symm u) = M.discCover u := by
    change M.discCover (C (C.symm u)) = M.discCover u
    rw [C.apply_symm_apply]
  have he (u : extendedUnitDisc) : M.discCover (e u) = J (M.discCover u) := by
    change M.discCover (C (ι (C.symm u))) = J (M.discCover u)
    change M.halfPlaneCover (ι (C.symm u)) = J (M.discCover u)
    rw [hι, hC]
  obtain ⟨a, f, _ha, hf, hcomp⟩ := M.exists_component_preserving_discLift
    P hP.isPathConnected z J hJP e he
  exact ⟨f, hf, hcomp⟩

end LowDimensionalTopology.Geometry.Surfaces
