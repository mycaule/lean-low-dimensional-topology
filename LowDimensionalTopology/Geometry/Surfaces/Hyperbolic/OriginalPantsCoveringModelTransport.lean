/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsLiftDescent
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsExtensionProjection

/-! Transport the actual chosen-component extension across a genuine
covering square. The exact original stabilizer fibers, whole quotient, kernel,
closure and natural projection are transported without geometric certificates.
The final producer chooses the target seed from the actual lifted base point. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : RiemannSurface X} {T : RiemannSurface Y}
  (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel T)
local instance : MulAction M.group extendedUnitDisc :=
  mobiusDomainAction (unitDiscMobiusInvariantDomain M.group M.invariant)
local instance : ContinuousConstSMul M.group extendedUnitDisc :=
  mobiusDomainContinuousConstSMul (unitDiscMobiusInvariantDomain M.group M.invariant)
local instance : MulAction N.group extendedUnitDisc :=
  mobiusDomainAction (unitDiscMobiusInvariantDomain N.group N.invariant)
local instance : ContinuousConstSMul N.group extendedUnitDisc :=
  mobiusDomainContinuousConstSMul (unitDiscMobiusInvariantDomain N.group N.invariant)

private theorem cover_smul (a : M.group) (u : extendedUnitDisc) :
    M.discCover (a • u) = M.discCover u := by
  apply congrArg M.homeomorph.symm
  exact Quotient.sound ⟨a, rfl⟩

variable (P : Set X) (Q : Set Y) (z : M.discCover ⁻¹' P) (w : N.discCover ⁻¹' Q)
local notation "CM" => connectedComponentIn (M.discCover ⁻¹' P) z.val
local notation "CN" => connectedComponentIn (N.discCover ⁻¹' Q) w.val
local notation "KM" => pantsNielsenStabilizer M P z
local notation "KN" => pantsNielsenStabilizer N Q w
local instance : MulAction KM extendedUnitDisc := mobiusDomainAction (pantsNielsenExtensionDomain M P z)
local instance : MulAction KN extendedUnitDisc := mobiusDomainAction (pantsNielsenExtensionDomain N Q w)

private theorem carrier_mem_iff (u : extendedUnitDisc) :
    u.val ∈ pantsNielsenLiftCarrier M P z ↔ u ∈ CM := by
  constructor
  · rintro ⟨v, hv, hvu⟩
    exact (Subtype.ext hvu : v = u) ▸ hv
  · intro hu
    exact ⟨u, hu, rfl⟩

theorem HyperbolicSurfaceModel.exists_crossModel_pantsStabilizer_intertwiner
    (E : X ≃ₜ Y) (f : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (hf : ∀ u, N.discCover (f u) = E (M.discCover u))
    (hfC : f '' CM = CN) (a : KM) :
    ∃ b : KN, ∀ u, f (a • u) = b • f u := by
  let a₀ : M.group := ⟨a.val, a.property.1⟩
  obtain ⟨b, hb⟩ := N.exists_discDeck_between_lifts
    ((Homeomorph.smul a₀).trans f) f (fun u => by
      change N.discCover (f (a₀ • u)) = N.discCover (f u)
      rw [hf, hf, cover_smul]) z.val
  have hz : z.val ∈ CM := mem_connectedComponentIn z.property
  have hfmem {u : extendedUnitDisc} (hu : u ∈ CM) : f u ∈ CN := by
    rw [← hfC]
    exact mem_image_of_mem f hu
  have haz : a₀ • z.val ∈ CM := by
    apply (carrier_mem_iff M P z _).mp
    rw [← a.property.2]
    exact ⟨z.val.val, (carrier_mem_iff M P z _).mpr hz, rfl⟩
  have hbK : b.val ∈ mobiusSetStabilizer N.group (pantsNielsenLiftCarrier N Q w) :=
    mobiusStableSet_mem_stabilizer_of_intersection (pantsNielsenLiftCarrier_stable N Q w)
      b.val b.property ⟨(f (a₀ • z.val)).val,
        ⟨(f z.val).val, (carrier_mem_iff N Q w _).mpr (hfmem hz),
          congrArg Subtype.val (hb z.val).symm⟩,
        (carrier_mem_iff N Q w _).mpr (hfmem haz)⟩
  exact ⟨⟨b.val, hbK⟩, hb⟩

private theorem crossModel_fiber_map
    (E : X ≃ₜ Y) (f : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (hf : ∀ u, N.discCover (f u) = E (M.discCover u))
    (hfC : f '' CM = CN) {u v : extendedUnitDisc}
    (h : mobiusDomainProjection (pantsNielsenExtensionDomain M P z) u =
      mobiusDomainProjection (pantsNielsenExtensionDomain M P z) v) :
    mobiusDomainProjection (pantsNielsenExtensionDomain N Q w) (f u) =
      mobiusDomainProjection (pantsNielsenExtensionDomain N Q w) (f v) := by
  obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp
    (MulAction.orbitRel_apply.mp (Quotient.exact h))
  obtain ⟨b, hb⟩ := M.exists_crossModel_pantsStabilizer_intertwiner N P Q z w E f hf hfC a
  exact Quotient.sound ⟨b, (hb v).symm.trans (congrArg f ha)⟩

theorem HyperbolicSurfaceModel.crossModel_pants_projection_fiber_iff
    (E : X ≃ₜ Y) (f : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (hf : ∀ u, N.discCover (f u) = E (M.discCover u))
    (hfC : f '' CM = CN) (u v : extendedUnitDisc) :
    mobiusDomainProjection (pantsNielsenExtensionDomain M P z) u =
        mobiusDomainProjection (pantsNielsenExtensionDomain M P z) v ↔
      mobiusDomainProjection (pantsNielsenExtensionDomain N Q w) (f u) =
        mobiusDomainProjection (pantsNielsenExtensionDomain N Q w) (f v) := by
  have hfinv (v : extendedUnitDisc) : M.discCover (f.symm v) = E.symm (N.discCover v) := by
    apply E.injective
    rw [E.apply_symm_apply, ← hf, f.apply_symm_apply]
  have hfinvC : f.symm '' CN = CM := by
    rw [← hfC, image_image]
    simpa only [Function.comp_def, f.symm_apply_apply] using (image_id' CM)
  constructor
  · exact crossModel_fiber_map M N P Q z w E f hf hfC
  · intro h
    have h' := crossModel_fiber_map N M Q P w z E.symm f.symm hfinv hfinvC h
    simpa only [f.symm_apply_apply] using h'

private theorem kernel_projection_component :
    mobiusDomainProjection (pantsNielsenExtensionDomain M P z) '' CM =
      pantsNielsenKernel M P z := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u.val, ⟨u, hu, rfl⟩⟩, rfl⟩
  · rintro ⟨⟨_, ⟨u, hu, rfl⟩⟩, rfl⟩
    exact ⟨u, hu, rfl⟩

theorem HyperbolicSurfaceModel.exists_crossModel_pantsExtension_homeomorph
    (E : X ≃ₜ Y) (f : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (hf : ∀ u, N.discCover (f u) = E (M.discCover u))
    (hfC : f '' CM = CN) :
    ∃ F : PantsNielsenExtension M P z ≃ₜ PantsNielsenExtension N Q w,
      (∀ u : extendedUnitDisc, F (mobiusDomainProjection (pantsNielsenExtensionDomain M P z) u) =
        mobiusDomainProjection (pantsNielsenExtensionDomain N Q w) (f u)) ∧
      F '' pantsNielsenKernel M P z = pantsNielsenKernel N Q w ∧
      F '' closure (pantsNielsenKernel M P z) = closure (pantsNielsenKernel N Q w) := by
  let p := mobiusDomainProjection (pantsNielsenExtensionDomain M P z)
  let q := mobiusDomainProjection (pantsNielsenExtensionDomain N Q w)
  let F : PantsNielsenExtension M P z ≃ₜ PantsNielsenExtension N Q w :=
    Homeomorph.Quotient.congr f (fun u v => by
      constructor
      · intro h
        exact Quotient.exact ((M.crossModel_pants_projection_fiber_iff N P Q z w E f hf hfC u v).mp
          (Quotient.sound h))
      · intro h
        exact Quotient.exact ((M.crossModel_pants_projection_fiber_iff N P Q z w E f hf hfC u v).mpr
          (Quotient.sound h)))
  have hF (u : extendedUnitDisc) : F (p u) = q (f u) := rfl
  have hp : p '' CM = pantsNielsenKernel M P z := kernel_projection_component M P z
  have hq : q '' CN = pantsNielsenKernel N Q w := kernel_projection_component N Q w
  have hkernel : F '' pantsNielsenKernel M P z = pantsNielsenKernel N Q w := by
    calc
      F '' pantsNielsenKernel M P z = F '' (p '' CM) := congrArg (fun A => F '' A) hp.symm
      _ = (F ∘ p) '' CM := image_image F p CM
      _ = (q ∘ f) '' CM := congrArg (fun h => h '' CM) (funext hF)
      _ = q '' (f '' CM) := (image_image q f CM).symm
      _ = q '' CN := congrArg (fun A => q '' A) hfC
      _ = pantsNielsenKernel N Q w := hq
  refine ⟨F, hF, hkernel, ?_⟩
  rw [F.image_closure, hkernel]

theorem HyperbolicSurfaceModel.exists_crossModel_pantsExtension_transport
    (E : X ≃ₜ Y) (f : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (hf : ∀ u, N.discCover (f u) = E (M.discCover u))
    (hPQ : E '' P = Q) :
    ∃ (w : N.discCover ⁻¹' Q)
      (F : PantsNielsenExtension M P z ≃ₜ PantsNielsenExtension N Q w),
      w.val = f z.val ∧
      (∀ u : extendedUnitDisc, F (mobiusDomainProjection (pantsNielsenExtensionDomain M P z) u) =
        mobiusDomainProjection (pantsNielsenExtensionDomain N Q w) (f u)) ∧
      F '' pantsNielsenKernel M P z = pantsNielsenKernel N Q w ∧
      F '' closure (pantsNielsenKernel M P z) = closure (pantsNielsenKernel N Q w) ∧
      ∀ p, pantsNielsenExtensionProjection N Q w (F p) =
        E (pantsNielsenExtensionProjection M P z p) := by
  have hmem (x : X) : E x ∈ Q ↔ x ∈ P := by
    rw [← hPQ]
    exact E.injective.mem_set_image
  let w : N.discCover ⁻¹' Q := ⟨f z.val, by
    change N.discCover (f z.val) ∈ Q
    rw [hf]
    exact (hmem _).mpr z.property⟩
  have hfU : f '' (M.discCover ⁻¹' P) = N.discCover ⁻¹' Q := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      change N.discCover (f v) ∈ Q
      rw [hf]
      exact (hmem _).mpr hv
    · intro hu
      refine ⟨f.symm u, ?_, f.apply_symm_apply u⟩
      apply (hmem _).mp
      rw [← hf, f.apply_symm_apply]
      exact hu
  have hfC : f '' CM = connectedComponentIn (N.discCover ⁻¹' Q) w.val := by
    have h := f.image_connectedComponentIn z.property
    rw [hfU] at h
    exact h
  obtain ⟨F, hF, hK, hcl⟩ := M.exists_crossModel_pantsExtension_homeomorph N P Q z w E f hf hfC
  refine ⟨w, F, rfl, hF, hK, hcl, ?_⟩
  intro p
  obtain ⟨u, rfl⟩ := mobiusDomainProjection_surjective (pantsNielsenExtensionDomain M P z) p
  exact (congrArg (pantsNielsenExtensionProjection N Q w) (hF u)).trans (hf u)

end LowDimensionalTopology.Geometry.Surfaces
