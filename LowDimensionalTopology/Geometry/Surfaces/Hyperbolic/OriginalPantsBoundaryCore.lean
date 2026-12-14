module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsBoundaryAxes
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsNielsenContainment
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicNielsenCore

/-! The actual frontier of the selected original pants lift lies in the
closed Nielsen core of its exact stabilizer. Its hyperbolic periods are
transported through the literal Cayley coordinate into that same subgroup. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian

private def pantsBoundaryCoordinate : ℍ ≃ₜ extendedUnitDisc :=
  cayleyHomeomorph.trans discFiniteHomeomorph.symm

private theorem pantsBoundaryCoordinate_coe (w : ℍ) :
    (pantsBoundaryCoordinate w).val = cayleyMobius.val (halfPlaneBoundaryPoint w) := by
  change _ = cayleyMobius.val (((w : ℂ) : ExtendedComplex))
  rw [cayleyMobius_apply, extendedCayley_halfPlane]
  exact discFiniteHomeomorph_symm_coe (halfPlaneToDisc w)

private theorem pantsBoundaryCoordinate_smul
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (w : ℍ) :
    (cayleyMobius * realSLMobius A * cayleyMobius⁻¹).val (pantsBoundaryCoordinate w).val =
      (pantsBoundaryCoordinate (A • w)).val := by
  have ha : halfPlaneBoundaryPoint (A • w) =
      (realSLMobius A).val (halfPlaneBoundaryPoint w) := (realSLMobius_action A w).symm
  rw [pantsBoundaryCoordinate_coe, pantsBoundaryCoordinate_coe, ha]
  change (cayleyMobius * realSLMobius A * cayleyMobius⁻¹) •
    (cayleyMobius • halfPlaneBoundaryPoint w) = cayleyMobius • (realSLMobius A • halfPlaneBoundaryPoint w)
  simp only [mul_smul, inv_smul_smul]

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X) (z : M.discCover ⁻¹' P)

/-- The actual Cayley coordinate carries the corresponding original half-plane
component onto the exact disk component used by the original pants extension. -/
theorem pantsHalfPlane_component_cayley_image :
    (fun w : ℍ => discFiniteHomeomorph.symm (halfPlaneToDisc w)) ''
      connectedComponentIn (M.halfPlaneCover ⁻¹' P)
        (discToHalfPlane (discFiniteHomeomorph z.val)) =
      connectedComponentIn (M.discCover ⁻¹' P) z.val := by
  let E := pantsBoundaryCoordinate
  have hy : E.symm z.val ∈ M.halfPlaneCover ⁻¹' P := by
    change M.discCover (E (E.symm z.val)) ∈ P
    rw [E.apply_symm_apply]
    exact z.property
  have himage : E '' (M.halfPlaneCover ⁻¹' P) = M.discCover ⁻¹' P :=
    E.image_preimage (M.discCover ⁻¹' P)
  change E '' connectedComponentIn (M.halfPlaneCover ⁻¹' P) (E.symm z.val) = _
  rw [E.image_connectedComponentIn hy, himage, E.apply_symm_apply]

/-- A true original deck matrix preserving the selected half-plane lift is,
after actual Cayley conjugation, in its exact original disk stabilizer. -/
theorem cayley_deck_mem_pantsStabilizer_of_component_image
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hdeck : ∀ w : ℍ, M.halfPlaneCover (A • w) = M.halfPlaneCover w)
    (hC : (A • · : ℍ → ℍ) '' connectedComponentIn (M.halfPlaneCover ⁻¹' P)
      (discToHalfPlane (discFiniteHomeomorph z.val)) =
        connectedComponentIn (M.halfPlaneCover ⁻¹' P)
          (discToHalfPlane (discFiniteHomeomorph z.val))) :
    cayleyMobius * realSLMobius A * cayleyMobius⁻¹ ∈ pantsNielsenStabilizer M P z := by
  let E := pantsBoundaryCoordinate
  let C := connectedComponentIn (M.halfPlaneCover ⁻¹' P) (E.symm z.val)
  let F : ℍ → ExtendedComplex := fun w => (E w).val
  let g := cayleyMobius * realSLMobius A * cayleyMobius⁻¹
  have hS : F '' C = pantsNielsenLiftCarrier M P z := by
    change (Subtype.val ∘ E) '' C = _
    rw [image_comp]
    rw [show E '' C = connectedComponentIn (M.discCover ⁻¹' P) z.val from
      pantsHalfPlane_component_cayley_image M P z]
    rfl
  refine ⟨M.cayley_conjugate_mem_group_of_deck A hdeck, ?_⟩
  change g.val '' pantsNielsenLiftCarrier M P z = pantsNielsenLiftCarrier M P z
  rw [← hS, image_image]
  have hfun : (fun w => g.val (F w)) = fun w => F (A • w) :=
    funext (pantsBoundaryCoordinate_smul A)
  rw [hfun, ← image_image]
  exact congrArg (fun T => F '' T) hC

/-- Every actual selected-lift frontier point belongs to the closed Nielsen
core of that same exact stabilizer. No boundary census or core equality is assumed. -/
theorem IsHyperbolicPairOfPants.frontier_disc_component_subset_closedNielsen
    (hP : IsHyperbolicPairOfPants M P) :
    frontier (connectedComponentIn (M.discCover ⁻¹' P) z.val) ⊆
      closure (fuchsianNielsenCore (originalHyperbolicDiscGroup (pantsNielsenExtensionModel M P z))
        (pantsNielsenStabilizer_nonElementary M P z hP)) := by
  let E := pantsBoundaryCoordinate
  let N := pantsNielsenExtensionModel M P z
  let y : M.halfPlaneCover ⁻¹' P := ⟨E.symm z.val, by
    change M.discCover (E (E.symm z.val)) ∈ P
    rw [E.apply_symm_apply]
    exact z.property⟩
  have himage : E '' connectedComponentIn (M.halfPlaneCover ⁻¹' P) y.val =
      connectedComponentIn (M.discCover ⁻¹' P) z.val := pantsHalfPlane_component_cayley_image M P z
  intro u hu
  have hyu : E.symm u ∈ frontier (connectedComponentIn (M.halfPlaneCover ⁻¹' P) y.val) := by
    apply E.injective.mem_set_image.mp
    rw [E.image_frontier, himage, E.apply_symm_apply]
    exact hu
  obtain ⟨A, hA, ht, hdeck, hC, haxis⟩ := hP.halfPlane_component_frontier_period M P y (E.symm u) hyu
  have hK := cayley_deck_mem_pantsStabilizer_of_component_image M P z A hdeck hC
  have hdeckN (w : ℍ) : N.halfPlaneCover (A • w) = N.halfPlaneCover w := by
    let k : pantsNielsenStabilizer M P z := ⟨_, hK⟩
    change mobiusDomainProjection (pantsNielsenExtensionDomain M P z) (E (A • w)) =
      mobiusDomainProjection (pantsNielsenExtensionDomain M P z) (E w)
    exact Quotient.sound ⟨k, Subtype.ext (pantsBoundaryCoordinate_smul A w)⟩
  have h := N.axis_discLift_mem_closedNielsenCore
    (pantsNielsenStabilizer_nonElementary M P z hP) A hdeckN hA ht haxis
  change E (E.symm u) ∈ _ at h
  rwa [E.apply_symm_apply] at h

end LowDimensionalTopology.Geometry.Surfaces
