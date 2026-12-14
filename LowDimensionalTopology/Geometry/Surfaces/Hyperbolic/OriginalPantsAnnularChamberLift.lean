/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsAnnularClockLift
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularNativeCoverLift
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.Transversals

/-! The actual annular clock lift realizes a prescribed original half-plane
pants component, retaining its entire chamber and all complete boundary lines. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Fuchsian

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X)

/-- The chosen disk seed gives exactly the corresponding original half-plane
component in the actual whole Nielsen-extension cover. -/
theorem pantsNielsen_halfPlane_kernel_component (z : M.discCover ⁻¹' P) :
    (pantsNielsenExtensionModel M P z).halfPlaneCover ⁻¹' pantsNielsenKernel M P z =
      connectedComponentIn (M.halfPlaneCover ⁻¹' P)
        ((cayleyHomeomorph.trans discFiniteHomeomorph.symm).symm z.val) := by
  let E : ℍ ≃ₜ extendedUnitDisc := cayleyHomeomorph.trans discFiniteHomeomorph.symm
  have hu : E.symm z.val ∈ M.halfPlaneCover ⁻¹' P := by
    change M.discCover (E (E.symm z.val)) ∈ P
    rw [E.apply_symm_apply]
    exact z.property
  have himage : E '' (M.halfPlaneCover ⁻¹' P) = M.discCover ⁻¹' P := by
    change E '' (E ⁻¹' (M.discCover ⁻¹' P)) = _
    exact E.image_preimage _
  have hc : E '' connectedComponentIn (M.halfPlaneCover ⁻¹' P) (E.symm z.val) =
      connectedComponentIn (M.discCover ⁻¹' P) z.val := by
    rw [E.image_connectedComponentIn hu, himage, E.apply_symm_apply]
  have hd := pantsNielsenExtensionModel_preimage_kernel M P z
  ext u
  change E u ∈ (pantsNielsenExtensionModel M P z).discCover ⁻¹' pantsNielsenKernel M P z ↔ _
  rw [hd, ← hc]
  exact E.injective.mem_set_image

/-- Select the original chosen-lift disk seed from the actual half-plane
point in the specified pants component. -/
def originalPantsHalfPlaneSeed (u : ℍ) (hu : M.halfPlaneCover u ∈ P) : M.discCover ⁻¹' P :=
  ⟨(cayleyHomeomorph.trans discFiniteHomeomorph.symm) u, hu⟩

namespace OriginalPantsAnnularClockLift
variable {M P} {z : M.discCover ⁻¹' P} (T : OriginalPantsAnnularClockLift M P z)

/-- Exactly the same native chamber used by the actual simple-chord classification. -/
def nativeRegion : Set ℍ :=
  (annularPairReflectionHalfPlaneData T.E T.r T.x T.hE T.hr T.hin T.hout).cayleyCoordinate ⁻¹'
    fuchsianNielsenCore
      (annularPairReflectionHalfPlaneData T.E T.r T.x T.hE T.hr T.hin T.hout).cayleyData
      (annularPairReflectionDiscGroup_nonElementary T.E T.r T.x T.hE T.hr T.hin)

theorem nativeRegion_eq_preimage_core :
    T.nativeRegion = T.model.halfPlaneCover ⁻¹' threeBoundaryOpenCore
      (annularPairReflectionHalfPlaneData T.E T.r T.x T.hE T.hr T.hin T.hout).cayleyData
      (annularPairReflectionDiscGroup_nonElementary T.E T.r T.x T.hE T.hr T.hin) := by
  simpa only [nativeRegion, model] using
    (annularNative_preimage_openCore T.E T.r T.x T.hE T.hr T.hin T.hout).symm

/-- The actual SL lift maps the whole annular chamber onto the selected
original component, with no union of additional deck translates. -/
theorem lift_nativeRegion : T.lift '' T.nativeRegion =
    connectedComponentIn (M.halfPlaneCover ⁻¹' P)
      ((cayleyHomeomorph.trans discFiniteHomeomorph.symm).symm z.val) := by
  rw [← pantsNielsen_halfPlane_kernel_component M P z]
  have hmem (u : ℍ) : T.matrix • u ∈ T.nativeRegion ↔
      (pantsNielsenExtensionModel M P z).halfPlaneCover u ∈ pantsNielsenKernel M P z := by
    rw [T.nativeRegion_eq_preimage_core]
    change T.model.halfPlaneCover (T.matrix • u) ∈ threeBoundaryOpenCore
      (annularPairReflectionHalfPlaneData T.E T.r T.x T.hE T.hr T.hin T.hout).cayleyData
      (annularPairReflectionDiscGroup_nonElementary T.E T.r T.x T.hE T.hr T.hin) ↔ _
    have hcov : T.model.halfPlaneCover (T.matrix • u) =
        T.homeomorph ((pantsNielsenExtensionModel M P z).halfPlaneCover u) := T.cover_square u
    rw [hcov]
    exact ((Set.ext_iff.mp T.kernel_image)
      (T.homeomorph ((pantsNielsenExtensionModel M P z).halfPlaneCover u))).symm.trans
      T.homeomorph.injective.mem_set_image
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    apply (hmem (T.lift v)).mp
    change T.matrix • (T.matrix⁻¹ • v) ∈ T.nativeRegion
    rwa [smul_inv_smul]
  · intro hu
    refine ⟨T.matrix • u, (hmem u).mpr hu, ?_⟩
    exact inv_smul_smul T.matrix u

/-- The same map sends the entire original frontier, not merely selected feet. -/
theorem lift_frontier_nativeRegion : T.lift '' frontier T.nativeRegion =
    frontier (connectedComponentIn (M.halfPlaneCover ⁻¹' P)
      ((cayleyHomeomorph.trans discFiniteHomeomorph.symm).symm z.val)) := by
  have h := (hSLIsometry T.matrix⁻¹).toHomeomorph.image_frontier T.nativeRegion
  change T.lift '' frontier T.nativeRegion = frontier (T.lift '' T.nativeRegion) at h
  exact h.trans (congrArg frontier T.lift_nativeRegion)

/-- The forward comparison sends the chosen entire original chamber back to
exactly the original annular chamber. -/
theorem matrix_component_image : (T.matrix • · : ℍ → ℍ) ''
    connectedComponentIn (M.halfPlaneCover ⁻¹' P)
      ((cayleyHomeomorph.trans discFiniteHomeomorph.symm).symm z.val) = T.nativeRegion := by
  rw [← T.lift_nativeRegion, image_image]
  simp only [lift, smul_inv_smul, Set.image_id']

theorem matrix_frontier_component_image : (T.matrix • · : ℍ → ℍ) ''
    frontier (connectedComponentIn (M.halfPlaneCover ⁻¹' P)
      ((cayleyHomeomorph.trans discFiniteHomeomorph.symm).symm z.val)) = frontier T.nativeRegion := by
  have h := (hSLIsometry T.matrix).toHomeomorph.image_frontier
    (connectedComponentIn (M.halfPlaneCover ⁻¹' P)
      ((cayleyHomeomorph.trans discFiniteHomeomorph.symm).symm z.val))
  exact h.trans (congrArg frontier T.matrix_component_image)

/-- The actual complete original line sent to the annular half-plane. -/
def toAnnularLine (L : HalfPlaneLine) : HalfPlaneLine :=
  L.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ T.matrix)

theorem toAnnularLine_carrier (L : HalfPlaneLine) :
    (T.toAnnularLine L).carrier = (T.matrix • · : ℍ → ℍ) '' L.carrier := by
  simpa only [toAnnularLine, Matrix.SpecialLinearGroup.mapGL_smul] using
    L.realGLMap_carrier (Matrix.SpecialLinearGroup.mapGL ℝ T.matrix)

theorem lift_toAnnularLine (L : HalfPlaneLine) :
    T.lift '' (T.toAnnularLine L).carrier = L.carrier := by
  rw [T.toAnnularLine_carrier, image_image]
  simp only [lift, inv_smul_smul, Set.image_id']

/-- Every given whole boundary line of the actual original chamber becomes
a whole boundary line of the exact annular chamber used for classification. -/
theorem toAnnularLine_frontier (L : HalfPlaneLine)
    (hL : L.carrier ⊆ frontier (connectedComponentIn (M.halfPlaneCover ⁻¹' P)
      ((cayleyHomeomorph.trans discFiniteHomeomorph.symm).symm z.val))) :
    (T.toAnnularLine L).carrier ⊆ frontier T.nativeRegion := by
  rw [T.toAnnularLine_carrier, ← T.matrix_frontier_component_image]
  exact image_mono hL

end OriginalPantsAnnularClockLift

/-- Every specified original half-plane seed admits an actual annular
comparison realizing precisely its original pants component. -/
theorem originalPants_exists_annular_chamber_lift (hP : IsHyperbolicPairOfPants M P)
    (u : ℍ) (hu : M.halfPlaneCover u ∈ P) :
    ∃ T : OriginalPantsAnnularClockLift M P (originalPantsHalfPlaneSeed M P u hu),
      T.lift '' T.nativeRegion = connectedComponentIn (M.halfPlaneCover ⁻¹' P) u := by
  obtain ⟨T⟩ := originalPants_exists_annular_clock_lift M P (originalPantsHalfPlaneSeed M P u hu) hP
  refine ⟨T, ?_⟩
  simpa only [originalPantsHalfPlaneSeed, Homeomorph.symm_apply_apply] using T.lift_nativeRegion

end LowDimensionalTopology.Geometry.Surfaces
