module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteTypeGeodesicBoundary
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteTypeStabilizer
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalStabilizerCoreContainment
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNoFunnelRegionCore
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalModelCoreArea

/-! The actual retained region is the same-group closed Nielsen core under
the original finite conformal type and no-funnel conditions. Its finite
area follows from finite generation, rather than being an input. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Fuchsian

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalGeodesicBoundaryInput U A)

/-- No whole original funnel can remain outside the genuine core. The
original finite conformal presentation supplies the true boundary geodesics
and finite generation; minimality supplies the reverse inclusion. -/
theorem OriginalGeodesicBoundaryInput.stabilizerRegion_eq_closedCore_of_noFunnel
    (hfinite : HasFiniteRetainedConformalPresentation U A)
    (hNE : DiscreteGroups.IsNonElementary input.stabilizerModel.group)
    (hno : OriginalHasNoFunnelEnds input.toOriginalCompleteGeodesicBoundaryMetric) :
    input.stabilizerRegion =
      closure (fuchsianNielsenCore (originalHyperbolicDiscGroup input.stabilizerModel) hNE) := by
  apply subset_antisymm _ (input.stabilizerClosedCore_subset_region hNE)
  apply originalNoFunnel_region_subset_closedCore input.toOriginalCompleteGeodesicBoundaryMetric
    input.stabilizerModel input.stabilizerInclusion
    ⟨input.stabilizerInclusion_isEmbedding, input.isClosed_stabilizerInclusion_range⟩
    (fun s t => (input.stabilizerInclusion_distance s t).symm) hNE
    (input.stabilizerGroup_fg_of_finite_presentation hfinite) input.stabilizerRegion
  · rw [← input.stabilizerRegion_regular_closed]
    exact isClosed_closure
  · exact input.stabilizerFrontier_subset_closedCore_of_finite_presentation hfinite hNE
  · exact input.stabilizerRegion_image.subset
  · exact hno

/-- The image of every original point, including every retained boundary
point, is exactly the actual model's closed convex core. -/
theorem OriginalGeodesicBoundaryInput.stabilizerInclusion_range_eq_modelCore_of_noFunnel
    (hfinite : HasFiniteRetainedConformalPresentation U A)
    (hNE : DiscreteGroups.IsNonElementary input.stabilizerModel.group)
    (hno : OriginalHasNoFunnelEnds input.toOriginalCompleteGeodesicBoundaryMetric) :
    range input.stabilizerInclusion = originalModelConvexCore input.stabilizerModel hNE := by
  rw [← input.stabilizerRegion_image,
    input.stabilizerRegion_eq_closedCore_of_noFunnel hfinite hNE hno,
    ← input.stabilizerModel.preimage_modelConvexCore hNE]
  exact input.stabilizerModel.discCover_surjective.image_preimage _

/-- Finite actual quotient area of the original retained image is derived
from its finite conformal type and original absence of funnel ends. -/
theorem OriginalGeodesicBoundaryInput.stabilizerOriginalArea_finite_of_noFunnel
    (hfinite : HasFiniteRetainedConformalPresentation U A)
    (hNE : DiscreteGroups.IsNonElementary input.stabilizerModel.group)
    (hno : OriginalHasNoFunnelEnds input.toOriginalCompleteGeodesicBoundaryMetric) :
    letI : MeasurableSpace input.stabilizerSurface := borel _
    letI : BorelSpace input.stabilizerSurface := ⟨rfl⟩
    input.stabilizerModel.areaMeasure (range input.stabilizerInclusion) < ⊤ := by
  let : MeasurableSpace input.stabilizerSurface := borel _
  let : BorelSpace input.stabilizerSurface := ⟨rfl⟩
  rw [input.stabilizerInclusion_range_eq_modelCore_of_noFunnel hfinite hNE hno]
  exact input.stabilizerModel.areaMeasure_modelConvexCore_lt_top hNE
    (input.stabilizerGroup_fg_of_finite_presentation hfinite)

/-- The original negative-Betti, finite-type, no-funnel hypotheses produce
the actual finite-area geodesic boundary region. No finite-CW or area
certificate is requested from the original surface. -/
theorem OriginalGeodesicBoundaryInput.exists_stabilizerGeodesicRegion_of_noFunnel
    (hfinite : HasFiniteRetainedConformalPresentation U A)
    (hnegative : OriginalNegativeEulerBetti S)
    (hno : OriginalHasNoFunnelEnds input.toOriginalCompleteGeodesicBoundaryMetric) :
    ∃ D : OriginalGeodesicBoundaryRegion input.stabilizerModel,
      D.region = input.stabilizerRegion := by
  obtain ⟨C, hCfin, hCne, hCgeo, hCbd⟩ :=
    input.exists_stabilizerGeodesicBoundary_of_finite_presentation hfinite
  let hNE := input.stabilizerGroup_nonElementary_of_negative_betti hnegative
  refine ⟨{
    non_elementary := hNE
    finitely_generated := input.stabilizerGroup_fg_of_finite_presentation hfinite
    region := input.stabilizerRegion
    regular_closed := input.stabilizerRegion_regular_closed
    interior_nonempty := input.stabilizerRegion_interior_nonempty
    invariant := input.stabilizerRegion_invariant
    convex := input.stabilizerRegion_convex
    boundary := C
    boundary_finite := hCfin
    boundary_nonempty := hCne
    boundary_geodesic := hCgeo
    frontier_eq := ?_
    area_finite := ?_ }, rfl⟩
  · rw [hCbd]
    exact input.stabilizerRegion_frontier_preimage
  · rw [input.stabilizerRegion_image]
    exact input.stabilizerOriginalArea_finite_of_noFunnel hfinite hNE hno

end LowDimensionalTopology.Geometry.Surfaces
