module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsNielsenRecognition

/-! The literal projection from the exact-stabilizer whole-disk extension to
the original surface. Its kernel lifts to the same selected component, with
the same frontier and closure. This retains intrinsic copies even when the
projection identifies two distinct cuff images in the original surface. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X) (z : M.discCover ⁻¹' P)

local notation "N" => pantsNielsenExtensionModel M P z
local notation "D" => pantsNielsenExtensionDomain M P z
local notation "C" => connectedComponentIn (M.discCover ⁻¹' P) z.val

local instance projectionStabilizerAction :
    MulAction (pantsNielsenStabilizer M P z) extendedUnitDisc := mobiusDomainAction D

/-- The exact original stabilizer really preserves the same selected disk component. -/
theorem pantsNielsenStabilizer_component_invariant
    (g : pantsNielsenStabilizer M P z) {w : extendedUnitDisc} (hw : w ∈ C) : g • w ∈ C := by
  have hs : g.val.val '' pantsNielsenLiftCarrier M P z = pantsNielsenLiftCarrier M P z := g.property.2
  have hgs := hs ▸ mem_image_of_mem g.val.val
    (show w.val ∈ pantsNielsenLiftCarrier M P z from ⟨w, hw, rfl⟩)
  exact Subtype.val_injective.mem_set_image.mp hgs

/-- The whole original cover has exactly the original chosen component above
the intrinsic kernel, not a union of additional translates. -/
theorem pantsNielsenExtensionModel_preimage_kernel :
    (N).discCover ⁻¹' pantsNielsenKernel M P z = C := by
  rw [← pantsNielsenExtensionModel_component_image M P z]
  ext u
  constructor
  · rintro ⟨v, hv, hvu⟩
    have hrel : ∃ g : pantsNielsenStabilizer M P z, g • u = v := Quotient.exact hvu
    obtain ⟨g, hg⟩ := hrel
    have h := pantsNielsenStabilizer_component_invariant M P z g⁻¹ hv
    have he : g⁻¹ • v = u := by
      rw [← hg]
      exact inv_smul_smul g u
    exact he ▸ h
  · intro hu
    exact ⟨u, hu, rfl⟩

/-- Closure is taken in the unchanged extension and the unchanged original disk. -/
theorem pantsNielsenExtensionModel_preimage_closure_kernel :
    (N).discCover ⁻¹' closure (pantsNielsenKernel M P z) = closure C := by
  rw [(N).discCover_covering.isLocalHomeomorph.isOpenMap.preimage_closure_eq_closure_preimage
    (N).discCover_covering.continuous, pantsNielsenExtensionModel_preimage_kernel M P z]

/-- Intrinsic kernel frontier points lift to exactly the frontier of the same
original component, before any boundary census or normalization is chosen. -/
theorem pantsNielsenExtensionModel_preimage_frontier_kernel :
    (N).discCover ⁻¹' frontier (pantsNielsenKernel M P z) = frontier C := by
  rw [(N).discCover_covering.isLocalHomeomorph.isOpenMap.preimage_frontier_eq_frontier_preimage
    (N).discCover_covering.continuous, pantsNielsenExtensionModel_preimage_kernel M P z]

/-- The actual closed kernel is the literal projection of the selected lift's closure. -/
theorem pantsNielsenExtensionModel_image_closure_component :
    (N).discCover '' closure C = closure (pantsNielsenKernel M P z) := by
  rw [← pantsNielsenExtensionModel_preimage_closure_kernel M P z]
  exact (N).discCover_surjective.image_preimage _

/-- The actual intrinsic frontier is the literal projection of the same lift frontier. -/
theorem pantsNielsenExtensionModel_image_frontier_component :
    (N).discCover '' frontier C = frontier (pantsNielsenKernel M P z) := by
  rw [← pantsNielsenExtensionModel_preimage_frontier_kernel M P z]
  exact (N).discCover_surjective.image_preimage _

/-- The natural original projection is induced by the actual subgroup
inclusion and the unchanged original disc cover. -/
def pantsNielsenExtensionProjection : C(PantsNielsenExtension M P z, X) where
  toFun := Quotient.lift M.discCover (by
    intro u v huv
    obtain ⟨g, hg⟩ := huv
    exact congrArg M.homeomorph.symm
      (Quotient.sound ⟨⟨g.val, g.property.1⟩, hg⟩))
  continuous_toFun := by
    apply (mobiusDomainProjection_isOpenQuotientMap D).isQuotientMap.continuous_iff.mpr
    exact M.discCover_covering.continuous

@[simp]
theorem pantsNielsenExtensionProjection_discCover (u : extendedUnitDisc) :
    pantsNielsenExtensionProjection M P z ((N).discCover u) = M.discCover u := rfl

/-- The actual original projection is surjective on the whole extension. -/
theorem pantsNielsenExtensionProjection_surjective :
    Function.Surjective (pantsNielsenExtensionProjection M P z) := by
  intro x
  obtain ⟨u, hu⟩ := M.discCover_surjective x
  exact ⟨(N).discCover u, hu⟩

/-- The natural projection is locally an actual homeomorphism, since both
literal disc-cover maps are local homeomorphisms. -/
theorem pantsNielsenExtensionProjection_isLocalHomeomorph :
    IsLocalHomeomorph (pantsNielsenExtensionProjection M P z) := by
  have hcomp : IsLocalHomeomorph ((pantsNielsenExtensionProjection M P z) ∘ (N).discCover) :=
    M.discCover_covering.isLocalHomeomorph
  have h := (hcomp.isLocalHomeomorphOn (s := univ)).of_comp_right
    ((N).discCover_covering.isLocalHomeomorph.isLocalHomeomorphOn (s := univ))
  intro x
  obtain ⟨u, hu⟩ := (N).discCover_surjective x
  exact h x ⟨u, mem_univ _, hu⟩

/-- The inherited quotient atlas makes the same actual projection analytic. -/
theorem pantsNielsenExtensionProjection_analytic :
    RiemannAnalyticMap (pantsNielsenExtensionRiemannSurface M P z).toRiemannAtlas
      R.toRiemannAtlas (pantsNielsenExtensionProjection M P z) := by
  exact RiemannAnalyticMap.of_comp_surjective_localHomeomorph (N).discCover_analytic
    (N).discCover_covering.isLocalHomeomorph (N).discCover_surjective
    (pantsNielsenExtensionProjection M P z).continuous M.discCover_analytic

/-- On the given original pants, the canonical projection is the actual
inverse of the already-constructed intrinsic kernel identification. -/
theorem pantsNielsenExtensionProjection_kernelHomeomorph
    (hP : IsHyperbolicPairOfPants M P) (p : P) :
    pantsNielsenExtensionProjection M P z (pantsNielsenKernelHomeomorph M P z hP p).val = p.val := by
  let : MulAction (pantsNielsenStabilizer M P z) (pantsNielsenLiftCarrier M P z) :=
    mobiusDomainAction (pantsOriginalLiftDomain M P z hP)
  obtain ⟨⟨u, huS⟩, hu⟩ := (pantsOriginalLiftProjection_isQuotientCoveringMap M P z hP).surjective p
  obtain ⟨w, hw, rfl⟩ := huS
  have hv : M.discCover w = p.val := congrArg Subtype.val hu
  have hsq := pantsNielsenExtensionModel_kernel_projection M P z hP ⟨w, hw⟩
  have hp : (⟨M.discCover w, connectedComponentIn_subset (M.discCover ⁻¹' P) z.val hw⟩ : P) = p :=
    Subtype.ext hv
  rw [hp] at hsq
  rw [hsq, pantsNielsenExtensionProjection_discCover]
  exact hv

/-- The same projection maps the whole actual intrinsic kernel onto the
original pants, preserving all original points. -/
theorem pantsNielsenExtensionProjection_kernel_image (hP : IsHyperbolicPairOfPants M P) :
    pantsNielsenExtensionProjection M P z '' pantsNielsenKernel M P z = P := by
  let E := pantsNielsenKernelHomeomorph M P z hP
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    obtain ⟨p, hp⟩ := E.surjective ⟨x, hx⟩
    have h := pantsNielsenExtensionProjection_kernelHomeomorph M P z hP p
    rw [hp] at h
    exact h ▸ p.property
  · intro p hp
    exact ⟨(E ⟨p, hp⟩).val, (E ⟨p, hp⟩).property,
      pantsNielsenExtensionProjection_kernelHomeomorph M P z hP ⟨p, hp⟩⟩

/-- Every genuine intrinsic frontier copy maps to an original ambient
frontier point. Distinct intrinsic copies are not asserted to have distinct images. -/
theorem pantsNielsenExtensionProjection_frontier_subset (hP : IsHyperbolicPairOfPants M P) :
    pantsNielsenExtensionProjection M P z '' frontier (pantsNielsenKernel M P z) ⊆ frontier P := by
  let := discRiemannSurface.toRiemannAtlas.locallyPathConnectedSpace
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨w, rfl⟩ := (N).discCover_surjective x
  have hw : w ∈ frontier C := (pantsNielsenExtensionModel_preimage_frontier_kernel M P z) ▸ hx
  have hV : IsOpen (M.discCover ⁻¹' P) := hP.1.preimage M.discCover_covering.continuous
  have hf := frontier_connectedComponentIn_open_subset hV z.val hw
  rw [← M.discCover_covering.isLocalHomeomorph.isOpenMap.preimage_frontier_eq_frontier_preimage
    M.discCover_covering.continuous P] at hf
  exact hf

end LowDimensionalTopology.Geometry.Surfaces
