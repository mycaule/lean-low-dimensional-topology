/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibPantsOriginalCuffs
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCompactConvexRegionCore
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicNielsenCore
public import LowDimensionalTopology.Geometry.Fuchsian.Nielsen.NielsenCoreRegularOpen

/-! The same actual source pants-tile region is the genuine whole-group
Nielsen core in its canonical original quotient. Its actual three
original geodesics supply the frontier containment, and its compact
octagon quotient excludes every retained off-core component.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius Fuchsian DiscreteGroups
open TauCeti.UpperHalfPlane TauCeti.UpperHalfPlane.PantsDecomposition

variable {g : ℕ} (hg : 2 ≤ g)
local notation "P" => standardPantsDecomposition hg

/-- The actual full closed source tile region in the unchanged disc coordinate. -/
def paperLibPantsOriginalClosedLift (p : Fin (2 * g - 3 + 1)) : Set extendedUnitDisc :=
  paperLibPantsDiscCoordinate '' (P).pantsCover p

theorem paperLibPantsOriginalClosedLift_interior (p : Fin (2 * g - 3 + 1)) :
    interior (paperLibPantsOriginalClosedLift hg p) =
      paperLibPantsDiscCoordinate '' interior ((P).pantsCover p) :=
  (paperLibPantsDiscCoordinate.image_interior _).symm

theorem paperLibPantsOriginalClosedLift_regular (p : Fin (2 * g - 3 + 1)) :
    closure (interior (paperLibPantsOriginalClosedLift hg p)) =
      paperLibPantsOriginalClosedLift hg p := by
  rw [paperLibPantsOriginalClosedLift_interior,
    ← paperLibPantsDiscCoordinate.image_closure, (P).closure_interior_pantsCover]
  rfl

theorem paperLibPantsOriginalClosedLift_frontier (p : Fin (2 * g - 3 + 1)) :
    frontier (paperLibPantsOriginalClosedLift hg p) =
      paperLibPantsDiscCoordinate '' frontier ((P).pantsCover p) :=
  (paperLibPantsDiscCoordinate.image_frontier _).symm

local instance pantsCoreDiscAction (p : Fin (2 * g - 3 + 1)) :
    MulAction (paperLibPantsDiscGroup hg p) extendedUnitDisc :=
  mobiusDomainAction (paperLibPantsDiscData hg p).domain

theorem paperLibPantsOriginalClosedLift_invariant (p : Fin (2 * g - 3 + 1))
    (a : paperLibPantsDiscGroup hg p) (z : extendedUnitDisc)
    (hz : z ∈ paperLibPantsOriginalClosedLift hg p) :
    a • z ∈ paperLibPantsOriginalClosedLift hg p := by
  obtain ⟨γ, rfl⟩ := (paperLibPantsDiscGroupEquiv hg p).surjective a
  obtain ⟨u, hu, rfl⟩ := hz
  rw [← paperLibPantsDiscCoordinate_equivariant hg p γ u]
  refine ⟨(γ.val : PSL(2, ℝ)) • u, ?_, rfl⟩
  rw [← (P).smul_pantsCover_of_mem p γ.property]
  exact ⟨u, hu, rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem paperLibPantsOriginalClosedLift_convex (p : Fin (2 * g - 3 + 1)) :
    (originalHyperbolicDiscGroup (paperLibPantsQuotientModel hg p)).asFuchsianDisc.HyperbolicallyConvex
      (Subtype.val '' interior (paperLibPantsOriginalClosedLift hg p)) := by
  let M := paperLibPantsQuotientModel hg p
  let K := paperLibPantsOriginalClosedLift hg p
  have hC : DiscHConvex (discFiniteHomeomorph '' interior K) := by
    rw [paperLibPantsOriginalClosedLift_interior, image_image]
    have hf : (fun z : ℍ => discFiniteHomeomorph (paperLibPantsDiscCoordinate z)) = halfPlaneToDisc := by
      funext z
      rw [paperLibPantsDiscCoordinate, Homeomorph.trans_apply]
      exact discFiniteHomeomorph.apply_symm_apply (cayleyHomeomorph z)
    rw [hf]
    exact (hConvex_iff_cayley_discHConvex _).mp ((P).interior_pantsCover_hConvex p)
  have he : extendedDiscPoint '' (discFiniteHomeomorph '' interior K) =
      Subtype.val '' interior K := by
    rw [image_image]
    have hf : (fun z : extendedUnitDisc => extendedDiscPoint (discFiniteHomeomorph z)) = Subtype.val :=
      funext (fun z => discFiniteChart_coe z)
    rw [hf]
  rw [← he]
  exact ((originalHyperbolicDiscGroup M).asFuchsianDisc.hyperbolicallyConvex_disc rfl _).mpr hC

/-- The actual native geodesic frontier is in the same original closed
core, using the given real original geodesics and the literal cover. -/
theorem paperLibPantsOriginalClosedLift_frontier_subset_core (p : Fin (2 * g - 3 + 1)) :
    frontier (paperLibPantsOriginalClosedLift hg p) ⊆
      closure (fuchsianNielsenCore (originalHyperbolicDiscGroup (paperLibPantsQuotientModel hg p))
        (paperLibPantsDiscGroup_nonElementary hg p)) := by
  rw [paperLibPantsOriginalClosedLift_frontier]
  rintro _ ⟨z, hz, rfl⟩
  let M := paperLibPantsQuotientModel hg p
  let hNE := paperLibPantsDiscGroup_nonElementary hg p
  have hzF : M.halfPlaneCover z ∈ frontier (paperLibPantsOriginalKernel hg p) := by
    exact (Set.ext_iff.mp (paperLibPantsOriginalKernel_frontier_preimage hg p) z).mpr hz
  rw [← paperLibPantsOriginalCuff_frontier_union hg p] at hzF
  obtain ⟨s, hs⟩ := mem_iUnion.mp hzF
  have hc := (paperLibPantsOriginalCuff hg p s).trace_subset_modelConvexCore hNE hs
  apply (Set.ext_iff.mp (M.preimage_modelConvexCore hNE) (paperLibPantsDiscCoordinate z)).mp
  exact hc

theorem paperLibPantsOriginalClosedLift_compact_image (p : Fin (2 * g - 3 + 1)) :
    IsCompact ((paperLibPantsQuotientModel hg p).discCover '' paperLibPantsOriginalClosedLift hg p) := by
  rw [paperLibPantsOriginalClosedLift, image_image]
  change IsCompact ((paperLibPantsQuotientModel hg p).halfPlaneCover '' (P).pantsCover p)
  rw [← paperLibPantsOriginalKernel_closure]
  exact paperLibPantsOriginalKernel_compact_closure hg p

/-- The same actual whole closed tile region is the group's closed
Nielsen core; no pants classification or core-equality premise is used. -/
theorem paperLibPantsOriginalClosedLift_eq_closedCore (p : Fin (2 * g - 3 + 1)) :
    paperLibPantsOriginalClosedLift hg p =
      closure (fuchsianNielsenCore (originalHyperbolicDiscGroup (paperLibPantsQuotientModel hg p))
        (paperLibPantsDiscGroup_nonElementary hg p)) := by
  apply (paperLibPantsQuotientModel hg p).compact_convex_region_eq_closedCore
    (paperLibPantsDiscGroup_nonElementary hg p) (paperLibPantsOriginalClosedLift hg p)
    (paperLibPantsOriginalClosedLift_regular hg p)
  · rw [paperLibPantsOriginalClosedLift_interior]
    exact ((P).nonempty_interior_pantsCover p).image _
  · exact paperLibPantsOriginalClosedLift_invariant hg p
  · exact paperLibPantsOriginalClosedLift_convex hg p
  · exact paperLibPantsOriginalClosedLift_frontier_subset_core hg p
  · exact paperLibPantsOriginalClosedLift_compact_image hg p

set_option backward.isDefEq.respectTransparency false in
/-- The literal open kernel of the actual standard pants tiles is exactly
the genuine projected original open core, on the same quotient carrier. -/
theorem paperLibPantsOriginalKernel_eq_openCore (p : Fin (2 * g - 3 + 1)) :
    paperLibPantsOriginalKernel hg p =
      threeBoundaryOpenCore (paperLibPantsDiscData hg p) (paperLibPantsDiscGroup_nonElementary hg p) := by
  have hi : interior (paperLibPantsOriginalClosedLift hg p) =
      fuchsianNielsenCore (paperLibPantsDiscData hg p) (paperLibPantsDiscGroup_nonElementary hg p) := by
    rw [paperLibPantsOriginalClosedLift_eq_closedCore, fuchsianNielsenCore_interior_closure]
  rw [paperLibPantsOriginalClosedLift_interior] at hi
  change (paperLibPantsQuotientModel hg p).halfPlaneCover '' interior ((P).pantsCover p) =
    mobiusDomainProjection (paperLibPantsDiscData hg p).domain ''
      fuchsianNielsenCore (paperLibPantsDiscData hg p) (paperLibPantsDiscGroup_nonElementary hg p)
  rw [← hi]
  rw [image_image]
  rfl

end LowDimensionalTopology.Geometry.Teichmuller
