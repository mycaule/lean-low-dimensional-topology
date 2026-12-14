module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsFreeGroup
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsExtensionModel
public import LowDimensionalTopology.Geometry.Fuchsian.Elementary.CyclicOrbitCircles
public import LowDimensionalTopology.Geometry.Fuchsian.Nielsen.NielsenOriginalRegion
public import Mathlib.GroupTheory.FreeGroup.Reduce

/-! The exact original pants stabilizer is non-elementary. Its genuine Nielsen
region is contained in the actual chosen lift, by the already-proved geometric
convexity and the original least-region theorem. The reverse containment is
not asserted here. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian DiscreteGroups

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X) (z : M.discCover ⁻¹' P)

/-- The unchanged disk with the exact original pants stabilizer is an actual Fuchsian disc. -/
def pantsNielsenFuchsianDisc : FuchsianDisc (pantsNielsenStabilizer M P z) :=
  ⟨extendedUnitDisc, extendedUnitDisc_isComplexOpenDisc,
    (pantsNielsenExtensionModel M P z).invariant, (pantsNielsenExtensionModel M P z).discontinuous⟩

/-- Rank-two freeness rules out the elementary cyclic alternative of this actual group. -/
theorem pantsNielsenStabilizer_nonElementary (hP : IsHyperbolicPairOfPants M P) :
    IsNonElementary (pantsNielsenStabilizer M P z) := by
  intro he
  let : IsCyclic (pantsNielsenStabilizer M P z) :=
    (pantsNielsenFuchsianDisc M P z).elementary_noElliptic_isCyclic he
      (fun f hf hell => M.no_elliptic f hf.1 hell.1 hell)
  have hc : IsCyclic (FreeGroup (Fin 2)) :=
    isCyclic_of_surjective (pantsNielsenStabilizerFreeGroupEquiv M P hP z).symm
      (pantsNielsenStabilizerFreeGroupEquiv M P hP z).symm.surjective
  have hs : Subsingleton (Fin 2) := FreeGroup.isCyclic_iff_subsingleton.mp hc
  have h01 : (0 : Fin 2) = 1 := hs.elim 0 1
  norm_num at h01

/-- Original sphere convexity of the same chosen lift for its genuine Fuchsian model. -/
theorem IsHyperbolicPairOfPants.liftCarrier_hyperbolicallyConvex
    (hP : IsHyperbolicPairOfPants M P) :
    (pantsNielsenFuchsianDisc M P z).HyperbolicallyConvex (pantsNielsenLiftCarrier M P z) := by
  let C := connectedComponentIn (M.discCover ⁻¹' P) z.val
  have he : extendedDiscPoint '' (discFiniteHomeomorph '' C) = pantsNielsenLiftCarrier M P z := by
    erw [image_image]
    have hf : (fun u : extendedUnitDisc => extendedDiscPoint (discFiniteHomeomorph u)) = Subtype.val := by
      funext u
      exact discFiniteChart_coe u
    rw [hf]
    rfl
  rw [← he]
  exact ((pantsNielsenFuchsianDisc M P z).hyperbolicallyConvex_disc rfl _).mpr
    (hP.disc_component_convex M P z)

/-- The original minimal Nielsen region lies in the actual selected original lift. -/
theorem pantsNielsenRegion_subset_originalLift (hP : IsHyperbolicPairOfPants M P) :
    (pantsNielsenFuchsianDisc M P z).nielsenRegion (pantsNielsenStabilizer_nonElementary M P z hP) ⊆
      pantsNielsenLiftCarrier M P z := by
  apply ((pantsNielsenFuchsianDisc M P z).nielsenRegion_isLeast_nonempty_open_invariant_convex
    (pantsNielsenStabilizer_nonElementary M P z hP)).2
  exact ⟨pantsNielsenLiftCarrier_subset M P z, (hP.liftCarrier_isConnected M P z).nonempty,
    hP.liftCarrier_isOpen M P z, hP.liftCarrier_hyperbolicallyConvex M P z,
    (pantsOriginalLiftDomain M P z hP).invariant⟩

/-- The actual projected Nielsen region sits inside the original chosen-lift kernel
in the same whole-disk extension, with its original orbit projection. -/
theorem pantsNielsenRegion_projection_subset_originalKernel (hP : IsHyperbolicPairOfPants M P) :
    mobiusDomainProjection (pantsNielsenExtensionDomain M P z) ''
      (Subtype.val ⁻¹' (pantsNielsenFuchsianDisc M P z).nielsenRegion
        (pantsNielsenStabilizer_nonElementary M P z hP)) ⊆ pantsNielsenKernel M P z := by
  rintro q ⟨u, hu, rfl⟩
  exact ⟨⟨u.val, pantsNielsenRegion_subset_originalLift M P z hP hu⟩, rfl⟩

end LowDimensionalTopology.Geometry.Surfaces
