module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsExtensionProjection

/-! Applying the selected-lift stabilizer construction to its own actual
kernel retains the identical original group. This lets original-cover
monodromy consumers on intrinsic cuffs keep the same concrete group. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X) (z : M.discCover ⁻¹' P)

local notation "N" => pantsNielsenExtensionModel M P z
local notation "K" => pantsNielsenKernel M P z
local notation "C" => connectedComponentIn (M.discCover ⁻¹' P) z.val

/-- Any genuine seed in the intrinsic kernel selects the same original full
preimage component under its own model. No new pants assumption is needed. -/
theorem pantsOriginalKernel_selected_component
    (w : (N).discCover ⁻¹' K) :
    connectedComponentIn ((N).discCover ⁻¹' K) w.val = C := by
  have hw : w.val ∈ C := (pantsNielsenExtensionModel_preimage_kernel M P z) ▸ w.property
  calc
    connectedComponentIn ((N).discCover ⁻¹' K) w.val = connectedComponentIn C w.val :=
      congrArg (fun S : Set extendedUnitDisc => connectedComponentIn S w.val)
        (pantsNielsenExtensionModel_preimage_kernel M P z)
    _ = C := subset_antisymm (connectedComponentIn_subset _ _)
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn hw subset_rfl)

/-- The actual sphere carrier also remains exactly the original chosen lift. -/
theorem pantsOriginalKernel_selected_carrier
    (w : (N).discCover ⁻¹' K) :
    pantsNielsenLiftCarrier N K w = pantsNielsenLiftCarrier M P z := by
  change Subtype.val '' connectedComponentIn ((N).discCover ⁻¹' K) w.val = Subtype.val '' C
  rw [pantsOriginalKernel_selected_component M P z w]

/-- The exact stabilizer for the intrinsic kernel is literally the existing
original extension group, rather than another group supplied for the cuffs. -/
theorem pantsOriginalKernel_stabilizer_eq_group
    (w : (N).discCover ⁻¹' K) :
    pantsNielsenStabilizer N K w = (N).group := by
  apply Subgroup.ext
  intro g
  constructor
  · intro hg
    exact hg.1
  · intro hg
    refine ⟨hg, ?_⟩
    rw [pantsOriginalKernel_selected_carrier M P z w]
    exact hg.2

/-- The whole native half-plane preimage of the intrinsic kernel is connected,
already from the selected-component construction, without a pants hypothesis. -/
theorem pantsOriginalKernel_halfPlane_preimage_preconnected :
    IsPreconnected ((N).halfPlaneCover ⁻¹' K) := by
  let E : ℍ ≃ₜ extendedUnitDisc := cayleyHomeomorph.trans discFiniteHomeomorph.symm
  have hpre : (N).halfPlaneCover ⁻¹' K = E ⁻¹' C := by
    change E ⁻¹' ((N).discCover ⁻¹' K) = _
    rw [pantsNielsenExtensionModel_preimage_kernel M P z]
  rw [hpre]
  exact E.isPreconnected_preimage.mpr isPreconnected_connectedComponentIn

/-- Every genuine native seed selects that same whole preimage. -/
theorem pantsOriginalKernel_halfPlane_selected_component
    (w : (N).halfPlaneCover ⁻¹' K) :
    connectedComponentIn ((N).halfPlaneCover ⁻¹' K) w.val = (N).halfPlaneCover ⁻¹' K :=
  subset_antisymm (connectedComponentIn_subset _ _)
    ((pantsOriginalKernel_halfPlane_preimage_preconnected M P z).subset_connectedComponentIn
      w.property subset_rfl)

/-- Every actual complete axis projecting into the intrinsic frontier is
automatically adjacent to the same chosen native component. No separate
adjacency certificate is required when the period-loop theorem is applied
to the intrinsic kernel. -/
theorem pantsOriginalKernel_boundary_axis_adjacent
    (w : (N).discCover ⁻¹' K) (L : HalfPlaneLine)
    (hL : (N).halfPlaneCover '' L.carrier ⊆ frontier K) :
    (closure (connectedComponentIn ((N).halfPlaneCover ⁻¹' K)
      (discToHalfPlane (discFiniteHomeomorph w.val))) ∩ L.carrier).Nonempty := by
  let E : ℍ ≃ₜ extendedUnitDisc := cayleyHomeomorph.trans discFiniteHomeomorph.symm
  let y : (N).halfPlaneCover ⁻¹' K := ⟨E.symm w.val, by
    change (N).discCover (E (E.symm w.val)) ∈ K
    rw [E.apply_symm_apply]
    exact w.property⟩
  obtain ⟨u, _v, hu, _hv, _hne⟩ := L.exists_two_points
  refine ⟨u, ?_, hu⟩
  change u ∈ closure (connectedComponentIn ((N).halfPlaneCover ⁻¹' K) y.val)
  rw [pantsOriginalKernel_halfPlane_selected_component M P z y]
  apply frontier_subset_closure
  rw [← (N).halfPlaneCover_covering.isOpenMap.preimage_frontier_eq_frontier_preimage
    (N).halfPlaneCover_covering.continuous K]
  exact hL ⟨u, hu, rfl⟩

end LowDimensionalTopology.Geometry.Surfaces
