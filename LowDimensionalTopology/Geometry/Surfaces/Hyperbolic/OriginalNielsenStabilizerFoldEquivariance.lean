module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenStabilizerRegion

/-!
# The actual lifted retraction and stabilizer deck equivariance

The native cover preimage of the same original S is the constructed K. The
fold lift descends pointwise to the actual inclusion and retraction. Every
actual stabilizer deck matrix preserves K; the two fold/deck compositions
agree at the true anchor and have the same projection to the original double,
so covering-lift uniqueness proves their global equality.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalGeodesicBoundaryInput U A)

/-- The whole native half-plane preimage of the actual original image is the
same constructed closed convex lift. -/
theorem OriginalGeodesicBoundaryInput.stabilizerHalfPlane_preimage :
    input.stabilizerModel.halfPlaneCover ⁻¹' range input.stabilizerInclusion =
      input.doubleOriginalLift := by
  let E := cayleyHomeomorph.trans discFiniteHomeomorph.symm
  ext z
  change E z ∈ input.stabilizerModel.discCover ⁻¹' range input.stabilizerInclusion ↔ _
  rw [input.stabilizerRegion_preimage, input.stabilizerRegion_eq_cayley_image]
  exact E.injective.mem_set_image

/-- The actual covering fold lift descends to the constructed inclusion and
retraction, at every whole-surface point. -/
theorem OriginalGeodesicBoundaryInput.stabilizerHalfPlaneCover_fold (z : ℍ) :
    input.stabilizerModel.halfPlaneCover (input.doubleFoldLift z) =
      input.stabilizerInclusion (input.stabilizerRetraction (input.stabilizerModel.halfPlaneCover z)) := by
  let u : input.doubleOriginalLift :=
    ⟨input.doubleFoldLift z, input.doubleFoldLift_range_subset_component ⟨z, rfl⟩⟩
  have hproj : input.doubleOriginalLiftProjection u =
      input.stabilizerRetraction (input.stabilizerModel.halfPlaneCover z) := by
    change boundaryDoubleBase (input.doubleHalfPlaneCover (input.doubleFoldLift z)) =
      boundaryDoubleBase (input.stabilizerProjection (input.stabilizerModel.halfPlaneCover z))
    rw [input.doubleFoldLift_commutes, input.stabilizerProjection_halfPlaneCover,
      input.doubleHyperbolicModel_halfPlaneCover]
    rfl
  exact (input.stabilizerInclusion_lift u).symm.trans (congrArg input.stabilizerInclusion hproj)

/-- Actual stabilizer-deck transformations preserve the same lifted original
region because it is precisely the full preimage of the original S image. -/
theorem OriginalGeodesicBoundaryInput.stabilizerDeck_preserves_originalLift
    (g : input.stabilizerModel.halfPlaneDeckGroup) {z : ℍ} (hz : z ∈ input.doubleOriginalLift) :
    g • z ∈ input.doubleOriginalLift := by
  rw [← input.stabilizerHalfPlane_preimage] at hz ⊢
  change input.stabilizerModel.halfPlaneCover (g • z) ∈ range input.stabilizerInclusion
  have h := (input.stabilizerModel.mem_halfPlaneDeckGroup g.val).mp g.property z
  exact h.symm ▸ hz

/-- The constructed fold lift genuinely commutes with every deck matrix of
the same actual stabilizer model. The two lifts are compared over the original
double, anchored where the fold fixes the whole original closed lift. -/
theorem OriginalGeodesicBoundaryInput.doubleFoldLift_stabilizerDeck
    (g : input.stabilizerModel.halfPlaneDeckGroup) (z : ℍ) :
    input.doubleFoldLift (g • z) = g • input.doubleFoldLift z := by
  have hP (w : ℍ) : input.doubleHalfPlaneCover (g • w) = input.doubleHalfPlaneCover w := by
    calc
      input.doubleHalfPlaneCover (g • w) = input.doubleHyperbolicModel.halfPlaneCover (g • w) :=
        (congrFun input.doubleHyperbolicModel_halfPlaneCover _).symm
      _ = input.stabilizerProjection (input.stabilizerModel.halfPlaneCover (g • w)) :=
        (input.stabilizerProjection_halfPlaneCover _).symm
      _ = input.stabilizerProjection (input.stabilizerModel.halfPlaneCover w) :=
        congrArg input.stabilizerProjection
          ((input.stabilizerModel.mem_halfPlaneDeckGroup g.val).mp g.property w)
      _ = input.doubleHyperbolicModel.halfPlaneCover w := input.stabilizerProjection_halfPlaneCover w
      _ = input.doubleHalfPlaneCover w := congrFun input.doubleHyperbolicModel_halfPlaneCover w
  have hgC : Continuous (fun w : ℍ => g • w) :=
    (isometry_smul ℍ g.val).continuous
  have ha : input.doubleFoldLiftAnchor ∈ input.doubleOriginalLift :=
    mem_connectedComponentIn input.doubleFoldLiftAnchor_positive
  have hfix : input.doubleFoldLift (g • input.doubleFoldLiftAnchor) =
      g • input.doubleFoldLift input.doubleFoldLiftAnchor := by
    rw [input.doubleFoldLift_anchor]
    exact input.doubleFoldLift_fixes_component _
      (input.stabilizerDeck_preserves_originalLift g ha)
  have heq : input.doubleFoldLift ∘ (fun w : ℍ => g • w) =
      (fun w : ℍ => g • w) ∘ input.doubleFoldLift := by
    refine input.doubleHalfPlaneCover_isCoveringMap.eq_of_comp_eq
      (input.doubleFoldLift.continuous.comp hgC) (hgC.comp input.doubleFoldLift.continuous)
      ?_ input.doubleFoldLiftAnchor hfix
    funext w
    exact (input.doubleFoldLift_commutes (g • w)).trans
        ((congrArg (originalBoundaryDoubleFold U) (hP w)).trans
          ((input.doubleFoldLift_commutes w).symm.trans (hP (input.doubleFoldLift w)).symm))
  exact congrFun heq z

end LowDimensionalTopology.Geometry.Surfaces
