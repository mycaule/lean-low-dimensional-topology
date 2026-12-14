/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsHomotopicComponent
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsLiftDescent
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsExtensionProjection
public import LowDimensionalTopology.Geometry.Auxiliary.Topology.OpenQuotientHomotopy

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius
variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R)
local instance homotopicExtensionOriginalDiscAction : MulAction M.group extendedUnitDisc :=
  mobiusDomainAction (unitDiscMobiusInvariantDomain M.group M.invariant)

/-- A pants-preserving actual homeomorphism homotopic to id induces an
actual whole-own-extension homeomorphism homotopic to id. It retains the
literal original projection, kernel and closed kernel. -/
theorem HyperbolicSurfaceModel.exists_homotopic_pantsNielsenExtension_homeomorph
    (P : Set X) (hP : IsHyperbolicPairOfPants M P) (z : M.discCover ⁻¹' P)
    (h : X ≃ₜ X)
    (hhom : ContinuousMap.Homotopic (ContinuousMap.ofClass h) (ContinuousMap.id X))
    (hPP : h '' P = P) :
    ∃ F : PantsNielsenExtension M P z ≃ₜ PantsNielsenExtension M P z,
      ContinuousMap.Homotopic (ContinuousMap.ofClass F) (ContinuousMap.id _) ∧
      (∀ y, pantsNielsenExtensionProjection M P z (F y) =
        h (pantsNielsenExtensionProjection M P z y)) ∧
      F '' pantsNielsenKernel M P z = pantsNielsenKernel M P z ∧
      F '' closure (pantsNielsenKernel M P z) = closure (pantsNielsenKernel M P z) := by
  obtain ⟨f, T, hcover, hequiv⟩ := M.exists_equivariant_disc_lift_homotopy_of_homotopic_id h hhom
  have hcomm (a : M.group) (u : extendedUnitDisc) : f (a • u) = a • f u := by
    simpa only [T.apply_one, ContinuousMap.coe_ofClass] using hequiv 1 a u
  obtain ⟨w, hw, hC⟩ :=
    pants_components_eq_of_equivariant_disc_lift M P P hP hP h hPP f hcover hcomm z
  have hpre : f '' (M.discCover ⁻¹' P) = M.discCover ⁻¹' P := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      change M.discCover (f v) ∈ P
      rw [hcover, ← hPP]
      exact mem_image_of_mem h hv
    · intro hu
      refine ⟨f.symm u, ?_, f.apply_symm_apply u⟩
      have he : h (M.discCover (f.symm u)) ∈ h '' P := by
        rw [hPP, ← hcover, f.apply_symm_apply]
        exact hu
      exact h.injective.mem_set_image.mp he
  have hfC : f '' connectedComponentIn (M.discCover ⁻¹' P) z.val =
      connectedComponentIn (M.discCover ⁻¹' P) z.val := by
    calc
      f '' connectedComponentIn (M.discCover ⁻¹' P) z.val =
          connectedComponentIn (M.discCover ⁻¹' P) (f z.val) := by
        rw [f.image_connectedComponentIn z.property, hpre]
      _ = connectedComponentIn (M.discCover ⁻¹' P) z.val := by rw [← hw]; exact hC.symm
  obtain ⟨F, hF, hkernel, hclosed⟩ := M.exists_pantsNielsenExtension_homeomorph P z h f hcover hfC
  let D := pantsNielsenExtensionDomain M P z
  let q : extendedUnitDisc → PantsNielsenExtension M P z := mobiusDomainProjection D
  let : MulAction (pantsNielsenStabilizer M P z) extendedUnitDisc := mobiusDomainAction D
  have hTf (t : I) (u v : extendedUnitDisc) (huv : q u = q v) :
      q (T (t, u)) = q (T (t, v)) := by
    obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (Quotient.exact huv.symm))
    let b : M.group := ⟨a.val, a.property.1⟩
    have hb (x : extendedUnitDisc) : b • x = a • x := rfl
    have hav : b • u = v := (hb u).trans ha
    calc
      q (T (t, u)) = q (a • T (t, u)) := (mobiusDomainProjection_smul D a _).symm
      _ = q (T (t, b • u)) := by rw [← hb, hequiv]
      _ = q (T (t, v)) := congrArg (fun x => q (T (t, x))) hav
  have hhomF : ContinuousMap.Homotopic (ContinuousMap.id (PantsNielsenExtension M P z))
      (ContinuousMap.ofClass F) :=
    Auxiliary.Topology.homotopic_of_open_quotient_homotopy q
      (mobiusDomainProjection_continuous D)
      (mobiusDomainProjection_isOpenQuotientMap D).isOpenMap
      (mobiusDomainProjection_surjective D) T.toContinuousMap _ _
      (fun u => by change q (T (0, u)) = q u; rw [T.apply_zero]; rfl)
      (fun u => by change q (T (1, u)) = F (q u); rw [T.apply_one]; exact (hF u).symm)
      hTf
  refine ⟨F, hhomF.symm, ?_, hkernel, hclosed⟩
  intro y
  obtain ⟨u, rfl⟩ := mobiusDomainProjection_surjective D y
  change pantsNielsenExtensionProjection M P z (F (q u)) =
    h (pantsNielsenExtensionProjection M P z (q u))
  calc
    pantsNielsenExtensionProjection M P z (F (q u)) =
        pantsNielsenExtensionProjection M P z (q (f u)) :=
      congrArg (pantsNielsenExtensionProjection M P z) (hF u)
    _ = h (pantsNielsenExtensionProjection M P z (q u)) := hcover u

end LowDimensionalTopology.Geometry.Surfaces
