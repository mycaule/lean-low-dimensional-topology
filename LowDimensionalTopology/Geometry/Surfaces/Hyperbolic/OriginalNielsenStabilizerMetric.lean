module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenStabilizerSurface

/-!
# The original metric in the actual stabilizer surface

The two native covering projections retain the same Cayley point. The actual
nearest-fiber theorem and the constructed nonexpanding fold lift identify the
whole original supplied metric with its image in the stabilizer quotient.
No region, quotient-distance, or Nielsen-extension certificate is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalGeodesicBoundaryInput U A)

/-- Both actual half-plane projections keep the same original Cayley point. -/
theorem OriginalGeodesicBoundaryInput.stabilizerProjection_halfPlaneCover (z : ℍ) :
    input.stabilizerProjection (input.stabilizerModel.halfPlaneCover z) =
      input.doubleHyperbolicModel.halfPlaneCover z := rfl

/-- An actual point of the closed convex original lift represents precisely
the included original S point in the same whole-disc stabilizer model. -/
theorem OriginalGeodesicBoundaryInput.stabilizerInclusion_lift
    (z : input.doubleOriginalLift) :
    input.stabilizerInclusion (input.doubleOriginalLiftProjection z) =
      input.stabilizerModel.halfPlaneCover z.val := by
  have hq : input.doubleOriginalStabilizerQuotientHomeomorph
      (Quotient.mk _ (input.doubleOriginalLiftSphereHomeomorph z)) =
        input.doubleOriginalLiftProjection z := by
    rw [input.doubleOriginalStabilizerQuotientHomeomorph_mk]
    change input.doubleOriginalLiftProjection
      (input.doubleOriginalLiftSphereHomeomorph.symm (input.doubleOriginalLiftSphereHomeomorph z)) = _
    rw [input.doubleOriginalLiftSphereHomeomorph.symm_apply_apply]
  change input.stabilizerQuotientInclusion
    (input.doubleOriginalStabilizerQuotientHomeomorph.symm (input.doubleOriginalLiftProjection z)) = _
  rw [← hq, input.doubleOriginalStabilizerQuotientHomeomorph.symm_apply_apply]
  change input.stabilizerModel.discCover
      ⟨(input.doubleOriginalLiftSphereHomeomorph z).val,
        input.doubleOriginalStableSubset.subset_domain (input.doubleOriginalLiftSphereHomeomorph z).property⟩ = _
  have hpoint :
      (⟨(input.doubleOriginalLiftSphereHomeomorph z).val,
        input.doubleOriginalStableSubset.subset_domain (input.doubleOriginalLiftSphereHomeomorph z).property⟩ :
          extendedUnitDisc) = (cayleyHomeomorph.trans discFiniteHomeomorph.symm) z.val :=
    Subtype.ext (input.doubleOriginalLiftSphereHomeomorph_apply z)
  rw [hpoint]
  rfl

/-- The subgroup-induced projection does not increase the actual model distance,
using the real nearest fiber for the stabilizer covering. -/
theorem OriginalGeodesicBoundaryInput.stabilizerProjection_distance_le
    (x y : input.stabilizerSurface) :
    input.doubleHyperbolicModel.distance (input.stabilizerProjection x) (input.stabilizerProjection y) ≤
      input.stabilizerModel.distance x y := by
  obtain ⟨z, hz⟩ := input.stabilizerModel.halfPlaneCover_surjective x
  obtain ⟨w, hw, hd⟩ := input.stabilizerModel.exists_distance_realizing_halfPlane_lift z y
  calc
    input.doubleHyperbolicModel.distance (input.stabilizerProjection x) (input.stabilizerProjection y) =
        input.doubleHyperbolicModel.distance
          (input.stabilizerProjection (input.stabilizerModel.halfPlaneCover z))
          (input.stabilizerProjection (input.stabilizerModel.halfPlaneCover w)) := by rw [hz, hw]
    _ = input.doubleHyperbolicModel.distance
        (input.doubleHyperbolicModel.halfPlaneCover z) (input.doubleHyperbolicModel.halfPlaneCover w) := by
      rw [input.stabilizerProjection_halfPlaneCover, input.stabilizerProjection_halfPlaneCover]
    _ ≤ dist z w := input.doubleHyperbolicModel.distance_halfPlaneCover_le z w
    _ = input.stabilizerModel.distance x y := by rw [← hd, hz]

/-- The included original S has exactly its supplied metric in the stabilizer
surface. Folding a true nearest full-group fiber into the same K proves the
upper bound; the actual subgroup projection proves the lower bound. -/
theorem OriginalGeodesicBoundaryInput.stabilizerInclusion_distance (s t : S) :
    letI := input.metric.replaceTopology input.topology_eq
    input.stabilizerModel.distance (input.stabilizerInclusion s) (input.stabilizerInclusion t) = dist s t := by
  let := input.metric.replaceTopology input.topology_eq
  let q : S → BoundaryDouble S (U : Set S)ᶜ :=
    fun x => Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (true, x)
  have hsame (a b : S) : input.doubleHyperbolicModel.distance (q a) (q b) = dist a b := by
    let := input.doubleHyperbolicModel.metricSpace
    exact (input.doubleSheet_model_isometry input.doubleHyperbolicModel
      input.doubleHyperbolicModel_halfPlaneCover true).dist_eq a b
  apply le_antisymm
  · obtain ⟨u, hu⟩ := input.doubleOriginalLiftProjection_isQuotientMap.surjective s
    have huLift : input.stabilizerInclusion s = input.stabilizerModel.halfPlaneCover u.val := by
      rw [← hu]
      exact input.stabilizerInclusion_lift u
    obtain ⟨w, hw, hd⟩ := input.doubleHyperbolicModel.exists_distance_realizing_halfPlane_lift u.val (q t)
    have hwP : input.doubleHalfPlaneCover w = q t := input.doubleHyperbolicModel_halfPlaneCover ▸ hw
    have hrt : input.doubleOriginalLiftProjection (input.doubleFoldToOriginalLift w) = t := by
      rw [input.doubleOriginalLiftProjection_fold, hwP]
      rfl
    have htLift : input.stabilizerInclusion t =
        input.stabilizerModel.halfPlaneCover (input.doubleFoldLift w) := by
      rw [← hrt]
      exact input.stabilizerInclusion_lift (input.doubleFoldToOriginalLift w)
    have huP : input.doubleHyperbolicModel.halfPlaneCover u.val = q s := by
      rw [input.doubleHyperbolicModel_halfPlaneCover, ← input.doubleOriginalLiftProjection_sheet u, hu]
    have hdS : dist u.val w = dist s t := hd.symm.trans (by rw [huP]; exact hsame s t)
    have hr : dist u.val (input.doubleFoldLift w) ≤ dist u.val w := by
      have h := input.doubleFoldLift_lipschitz.dist_le_mul u.val w
      rw [input.doubleFoldLift_fixes_component u.val u.property] at h
      simpa only [NNReal.coe_one, one_mul] using h
    calc
      input.stabilizerModel.distance (input.stabilizerInclusion s) (input.stabilizerInclusion t) =
          input.stabilizerModel.distance (input.stabilizerModel.halfPlaneCover u.val)
            (input.stabilizerModel.halfPlaneCover (input.doubleFoldLift w)) := by rw [huLift, htLift]
      _ ≤ dist u.val (input.doubleFoldLift w) := input.stabilizerModel.distance_halfPlaneCover_le _ _
      _ ≤ dist u.val w := hr
      _ = dist s t := hdS
  · have h := input.stabilizerProjection_distance_le (input.stabilizerInclusion s) (input.stabilizerInclusion t)
    rw [input.stabilizerInclusion_projection s, input.stabilizerInclusion_projection t] at h
    exact (hsame s t).symm.le.trans h

theorem OriginalGeodesicBoundaryInput.stabilizerInclusion_isometry :
    letI := input.metric.replaceTopology input.topology_eq
    letI := input.stabilizerModel.metricSpace
    Isometry (α := S) (β := input.stabilizerSurface) input.stabilizerInclusion := by
  let := input.metric.replaceTopology input.topology_eq
  let := input.stabilizerModel.metricSpace
  apply Isometry.of_dist_eq
  intro s t
  exact input.stabilizerInclusion_distance s t

end LowDimensionalTopology.Geometry.Surfaces
