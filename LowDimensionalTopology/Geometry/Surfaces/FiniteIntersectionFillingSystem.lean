module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicGeometricIntersection
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.GeodesicDecomposingSystemExistence
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.GeodesicDecompositionMaximality
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SimpleClosedGeodesicRepresentatives
public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibStandardPantsFiniteness

/-!
A finite maximal family of disjoint actual simple geodesics, together with
one genuine intersection partner of each member, fills the original simple
free classes in the geometric-intersection sense.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces
open Teichmuller

/-- Every actual simple geodesic meets a member of a maximal disjoint family.
Coincidence with that member is permitted in this preliminary assertion. -/
theorem IsGeodesicDecomposingSystem.exists_intersecting_member
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {L : Set (Set X)}
    (hL : IsGeodesicDecomposingSystem M L) (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) :
    ∃ C ∈ L, (range q.curve ∩ C).Nonempty := by
  by_contra hnone
  apply hL.not_simple_closed_geodesic_subset_complement q hq
  intro x hxq hxL
  obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp hxL
  exact hnone ⟨C, hC, x, hxq, hxC⟩

/-- A finite collection of original essential simple free classes detects
every such class by a strictly positive original geometric intersection. -/
theorem exists_finite_intersection_filling_system
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR) :
    ∃ S : Finset (EssentialSimpleFreeClass X),
      ∀ a : EssentialSimpleFreeClass X, ∃ b ∈ S,
        0 < geometricIntersectionNumber R hg hR hGeom a b := by
  classical
  let := R.compactSpace
  let := R.t2Space
  let M : HyperbolicSurfaceModel R.toRiemannSurface :=
    (R.hyperbolicOfGenusGeTwo hg hR).model
  obtain ⟨L, hL⟩ := M.exists_geodesicDecomposingSystem
  have hfinite := original_simpleGeodesicFamily_finite R hg hR hL.1
  let := hfinite.fintype
  choose q hq hqtrace using fun C : L => hL.exists_geodesic C.property
  choose c hctrace hcfree using fun C : L => (q C).exists_essentialSimpleCircle (hq C)
  have hcL (C : L) : range (c C).val = C.val := (hctrace C).trans (hqtrace C)
  choose dual hdual using fun C : L =>
    exists_geometricIntersectionNumber_pos R hg hR hGeom (c C).freeClass
  let S : Finset (EssentialSimpleFreeClass X) :=
    Finset.univ.image (fun C : L => (c C).freeClass) ∪ Finset.univ.image dual
  refine ⟨S, ?_⟩
  intro a
  obtain ⟨a0, ha0⟩ := Quotient.exists_rep a
  obtain ⟨r, har, hr⟩ := simpleClosedGeodesicRepresentatives R g M hg hR a0
  obtain ⟨d, hdtrace, hdfree⟩ := r.exists_essentialSimpleCircle hr
  have hdclass : d.freeClass = a := by
    refine Eq.trans ?_ ha0
    apply (EssentialSimpleCircle.freeClass_eq_iff d a0).mpr
    exact Or.inl ((circleRepresentativeLoop_freelyHomotopic_iff d.val a0.val).mp
      (LiZhongQC.s30b_fh_trans hdfree (LiZhongQC.s30b_fh_symm har)))
  obtain ⟨C, hC, hcross⟩ := hL.exists_intersecting_member r hr
  let j : L := ⟨C, hC⟩
  by_cases heq : range r.curve = C
  · have hclass : a = (c j).freeClass := by
      rw [← hdclass]
      exact d.freeClass_eq_of_range_eq (c j) (hdtrace.trans (heq.trans (hcL j).symm))
    refine ⟨dual j, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩), ?_⟩
    simpa only [hclass] using hdual j
  · refine ⟨(c j).freeClass,
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩), ?_⟩
    have hne : range r.curve ≠ range (q j).curve := by
      simpa only [hqtrace j] using heq
    have hcross' : (range r.curve ∩ range (q j).curve).Nonempty := by
      simpa only [hqtrace j] using hcross
    have hnumber := r.intersection_ncard_eq_geometricIntersectionNumber
      R hg hR hGeom (q j) hr (hq j) hne d (c j) hdtrace (hctrace j)
    rw [← hdclass, ← hnumber]
    exact (Set.ncard_pos (r.finite_inter_of_trace_ne (q j) hne)).mpr hcross'

end LowDimensionalTopology.Geometry.Surfaces
