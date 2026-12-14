/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicShortArcClocks
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCompletedPantsLocalGeometry
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicNielsenCore
public import Mathlib.Algebra.Field.Periodic

/-! A genuine closed geodesic lies either entirely in the open Nielsen core or entirely on its frontier. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

open Fuchsian DiscreteGroups

/-- A full period between two lifts of any point of the curve stays in
the convex preimage. No simple parametrization is required. -/
theorem OriginalClosedGeodesic.trace_subset_of_meets_convex_preimage
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (S : Set X) (hS : HConvex (M.halfPlaneCover ⁻¹' S))
    (h : (range q.curve ∩ S).Nonempty) : range q.curve ⊆ S := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcov, hA, ht⟩ := q.exists_actual_hyperbolic_cover hp
  obtain ⟨η, κ, hη, _, _, hm, hproj, _⟩ :=
    q.exists_arclength_coordinate_of_covers hp A hAΓ hA ht hcov
  obtain ⟨_, ⟨t, rfl⟩, htS⟩ := h
  have hx : η (κ t) ∈ M.halfPlaneCover ⁻¹' S := by rwa [mem_preimage, hproj]
  have hy : η (κ (t + 1)) ∈ M.halfPlaneCover ⁻¹' S := by
    rw [mem_preimage, hproj, q.periodic t]
    exact htS
  have hseg := hS _ hx _ hy
  rw [closedHSegment_param_Icc hη (hm.monotone (by linarith : t ≤ t + 1))] at hseg
  rw [← q.periodic.image_Icc zero_lt_one t]
  rintro _ ⟨u, hu, rfl⟩
  rw [← hproj]
  exact hseg (mem_image_of_mem η ⟨hm.monotone hu.1, hm.monotone hu.2⟩)

/-- The original open core lifts to a convex set in the upper half-plane. -/
theorem threeBoundaryOpenCore_preimage_hConvex {H : Subgroup complexMobiusGroup}
    (P : UnitDiscFuchsianGroup H) (hNE : IsNonElementary H)
    (hno : ∀ f ∈ H, f ≠ 1 → ¬ MobiusElliptic f) :
    HConvex ((threeBoundaryQuotientModel P hno).halfPlaneCover ⁻¹' threeBoundaryOpenCore P hNE) := by
  let C := fuchsianNielsenCore P hNE
  let E : ℍ ≃ₜ extendedUnitDisc := cayleyHomeomorph.trans discFiniteHomeomorph.symm
  change HConvex (E ⁻¹' (mobiusDomainProjection P.domain ⁻¹' threeBoundaryOpenCore P hNE))
  have hpre : mobiusDomainProjection P.domain ⁻¹' threeBoundaryOpenCore P hNE = C :=
    preimage_threeBoundaryOpenCore P hNE
  refine (congrArg (fun B : Set extendedUnitDisc => HConvex (E ⁻¹' B)) hpre).mpr ?_
  apply (hConvex_iff_cayley_discHConvex _).mpr
  have hmap : (fun z : ℍ => discFiniteHomeomorph (E z)) = halfPlaneToDisc := by
    funext z
    exact discFiniteHomeomorph.apply_symm_apply _
  have him : halfPlaneToDisc '' (E ⁻¹' C) = discFiniteHomeomorph '' C := by
    have h := congrArg (Set.image discFiniteHomeomorph) (E.image_preimage C)
    erw [image_image] at h
    rwa [hmap] at h
  rw [him]
  exact fuchsianNielsenCore_convex P hNE

/-- The open-core and frontier alternatives are exhaustive on the
unchanged quotient, also in the presence of parabolic ends. -/
theorem OriginalClosedGeodesic.subset_openCore_or_frontier
    {H : Subgroup complexMobiusGroup} (P : UnitDiscFuchsianGroup H)
    (hNE : IsNonElementary H) (hno : ∀ f ∈ H, f ≠ 1 → ¬ MobiusElliptic f)
    (q : OriginalClosedGeodesic (threeBoundaryQuotientModel P hno)) :
    range q.curve ⊆ threeBoundaryOpenCore P hNE ∨
      range q.curve ⊆ frontier (threeBoundaryOpenCore P hNE) := by
  by_cases h : (range q.curve ∩ threeBoundaryOpenCore P hNE).Nonempty
  · exact Or.inl (q.trace_subset_of_meets_convex_preimage _
      (threeBoundaryOpenCore_preimage_hConvex P hNE hno) h)
  right
  intro y hy
  refine ⟨?_, fun hi => h ⟨y, hy, interior_subset hi⟩⟩
  rw [closure_threeBoundaryOpenCore]
  exact q.trace_subset_modelConvexCore hNE hy


end LowDimensionalTopology.Geometry.Surfaces
