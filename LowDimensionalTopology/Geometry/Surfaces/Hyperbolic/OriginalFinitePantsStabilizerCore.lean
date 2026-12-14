/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalModelCoreAreaCriterion
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFinitePantsData

/-! Identify the original retained region from a finite completed decomposition, without assuming finite conformal type. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

open Fuchsian MeasureTheory
open LowDimensionalTopology.Unproved.Teichmuller

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalGeodesicBoundaryInput U A)
  (P : OriginalFiniteCompletedPants input.toOriginalCompleteGeodesicBoundaryMetric)

include P in
/-- The unpaired cuffs in a finite decomposition enumerate precisely the
original retained circles. There are no repeated sides at the original boundary. -/
theorem OriginalGeodesicBoundaryInput.exists_boundary_circles_of_completedPants :
    ∃ n : ℕ, ∃ c : Fin n → C(Circle, S), (∀ i, Function.Injective (c i)) ∧
      Pairwise (fun i j => Disjoint (range (c i)) (range (c j))) ∧
      (U : Set S)ᶜ = ⋃ i, range (c i) := by
  classical
  let : Finite (HubbardPieceIndex P.curves) := P.finite_pieces
  let J := {b : OriginalPantsCuffIndex P.models // b ∉ range P.sides}
  let := Fintype.ofFinite J
  let c : J → C(Circle, S) := fun j =>
    (P.pieces j.val.1).project.comp (P.cuffs j.val.1 j.val.2)
  let e := (Fintype.equivFin J).symm
  refine ⟨_, c ∘ e, fun i => (P.projection_geodesic _ _).1, ?_, ?_⟩
  · intro i j hij
    exact P.original_boundary_disjoint (e i).property (e j).property
      (fun h => hij (e.injective (Subtype.ext h)))
  · exact P.original_boundary_cover.symm.trans
      (e.surjective.iUnion_comp (fun j => range (c j))).symm

include P in
/-- The remaining cuffs are pairwise disjoint actual geodesic circles in
the whole stabilizer surface, enumerating precisely the exposed frontier. -/
theorem OriginalGeodesicBoundaryInput.exists_stabilizer_circles_of_completedPants :
    ∃ (n : ℕ) (a : Fin n → EssentialSimpleCircle input.stabilizerSurface),
      Pairwise (fun i j => Disjoint (range (a i).val) (range (a j).val)) ∧
      input.stabilizerModel.discCover '' frontier input.stabilizerRegion =
        ⋃ i, range (a i).val ∧
      IsGeodesicMulticurve input.stabilizerModel (range a) := by
  obtain ⟨n, c, hinj, hd, hbd⟩ := input.exists_boundary_circles_of_completedPants P
  let b : Fin n → C(Circle, input.stabilizerSurface) := fun j => input.stabilizerInclusion.comp (c j)
  have hi (j : Fin n) : Function.Injective (b j) :=
    input.stabilizerInclusion_isEmbedding.injective.comp (hinj j)
  have hsub (j : Fin n) : range (b j) ⊆ input.stabilizerInclusion '' (U : Set S)ᶜ := by
    rintro _ ⟨z, rfl⟩
    refine ⟨c j z, ?_, rfl⟩
    rw [hbd]
    exact mem_iUnion.mpr ⟨j, mem_range_self z⟩
  let a : Fin n → EssentialSimpleCircle input.stabilizerSurface := fun j =>
    ⟨b j, hi j, input.stabilizerBoundary_circle_not_nullhomotopic (b j) (hi j) (hsub j)⟩
  have ha : Pairwise (fun i j => Disjoint (range (a i).val) (range (a j).val)) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    exact disjoint_left.mp (hd hij) (mem_range_self z)
      ⟨w, input.stabilizerInclusion_isEmbedding.injective hw⟩
  have hf : input.stabilizerModel.discCover '' frontier input.stabilizerRegion =
      ⋃ i, range (a i).val := by
    refine input.stabilizerRegion_frontier_image.trans ?_
    refine (congrArg (fun t : Set S => input.stabilizerInclusion '' t) hbd).trans ?_
    rw [image_iUnion]
    exact iUnion_congr fun i => (range_comp input.stabilizerInclusion (c i)).symm
  have hgeo := input.stabilizerBoundaryFamily_isGeodesicMulticurve a ha hf
  exact ⟨n, a, ha, hf, hgeo⟩

include P in
/-- The entire geometric frontier of the lifted original sheet lies in the
closed core. Only the true remaining cuffs are used. -/
theorem OriginalGeodesicBoundaryInput.stabilizerFrontier_subset_closedCore_of_completedPants
    (hNE : DiscreteGroups.IsNonElementary input.stabilizerModel.group) :
    frontier input.stabilizerRegion ⊆
      closure (fuchsianNielsenCore (originalHyperbolicDiscGroup input.stabilizerModel) hNE) := by
  obtain ⟨_, a, _, hf, hgeo⟩ := input.exists_stabilizer_circles_of_completedPants P
  intro z hz
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hf.subset (mem_image_of_mem _ hz))
  obtain ⟨q, hq⟩ := hgeo.2 (a j) (mem_range_self _)
  exact (Set.ext_iff.mp (input.stabilizerModel.preimage_modelConvexCore hNE) z).mp
    (q.trace_subset_modelConvexCore hNE (hq.symm ▸ hj))

include P in
/-- The region is exactly the original closed convex core once the
fundamental group is finitely generated and there is no original funnel. -/
theorem OriginalGeodesicBoundaryInput.stabilizerInclusion_range_eq_core_of_completedPants
    (hNE : DiscreteGroups.IsNonElementary input.stabilizerModel.group)
    (s : S) (hfg : Group.FG (FundamentalGroup S s))
    (hno : OriginalHasNoFunnelEnds input.toOriginalCompleteGeodesicBoundaryMetric) :
    range input.stabilizerInclusion = originalModelConvexCore input.stabilizerModel hNE := by
  let E := input.stabilizerFundamentalGroupEquiv s
  let := Group.fg_of_surjective (f := E.toMonoidHom) E.surjective
  have hFG := (input.stabilizerModel.fundamentalGroup_fg_iff (input.stabilizerInclusion s)).mp
    inferInstance
  have hc : input.stabilizerRegion =
      closure (fuchsianNielsenCore (originalHyperbolicDiscGroup input.stabilizerModel) hNE) := by
    apply subset_antisymm _ (input.stabilizerClosedCore_subset_region hNE)
    apply originalNoFunnel_region_subset_closedCore input.toOriginalCompleteGeodesicBoundaryMetric
      input.stabilizerModel input.stabilizerInclusion
      ⟨input.stabilizerInclusion_isEmbedding, input.isClosed_stabilizerInclusion_range⟩
      (fun a b => (input.stabilizerInclusion_distance a b).symm) hNE hFG input.stabilizerRegion
    · rw [← input.stabilizerRegion_regular_closed]
      exact isClosed_closure
    · exact input.stabilizerFrontier_subset_closedCore_of_completedPants P hNE
    · exact input.stabilizerRegion_image.subset
    · exact hno
  rw [← input.stabilizerRegion_image, hc, ← input.stabilizerModel.preimage_modelConvexCore hNE]
  exact input.stabilizerModel.discCover_surjective.image_preimage _


end LowDimensionalTopology.Geometry.Surfaces
