module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FiniteGeodesicFillingGraph
public import LowDimensionalTopology.Geometry.Surfaces.ClosedCurveIntersectionOfCrossingPartners
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutLiftConvexity

/-! The actual complement of the finite geodesic filling graph has no essential simple circle. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Teichmuller Hyperbolic

/-- Geodesic filling detects every actual essential embedded circle, even
when its given parameter is only topological and its trace is not geodesic. -/
theorem not_essential_circle_subset_filling_complement
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) (L : Finset (Set X))
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (hfill : ∀ r : OriginalClosedGeodesic M,
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) →
      ∃ C ∈ L, range r.curve ≠ C ∧ (range r.curve ∩ C).Nonempty)
    (c : EssentialSimpleCircle X) :
    ¬ range c.val ⊆ (⋃ C ∈ (L : Set (Set X)), C)ᶜ := by
  let := R.compactSpace
  intro hsub
  obtain ⟨r, hcr, hr⟩ := simpleClosedGeodesicRepresentatives R g M hg hR c
  obtain ⟨C, hC, hne, hcross⟩ := hfill r hr
  obtain ⟨q, hq, hqtrace⟩ := hgeo C hC
  obtain ⟨d, hdtrace, hdq⟩ := q.exists_essentialSimpleCircle hq
  have hne' : range r.curve ≠ range q.curve := by simpa only [hqtrace] using hne
  have hcross' : (range r.curve ∩ range q.curve).Nonempty := by
    simpa only [hqtrace] using hcross
  obtain ⟨x, hxc, hxd⟩ := r.representatives_inter_nonempty_of_crossing q c d hcr hdq
    hne' hcross' c d rfl rfl
  apply hsub hxc
  exact mem_iUnion₂.mpr ⟨C, hC, (hdtrace.trans hqtrace) ▸ hxd⟩

/-- There is an actual finite closed geodesic graph with finitely many
crossings, no essential original circle in its complement, and convex
actual lifted complementary chambers. No boundedness is asserted here. -/
theorem exists_finite_geodesic_circle_filling_graph
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) :
    ∃ L : Finset (Set X),
      (∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
        Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C) ∧
      IsClosed (⋃ C ∈ (L : Set (Set X)), C) ∧
      (geodesicCrossingVertices L).Finite ∧
      (∀ c : EssentialSimpleCircle X,
        ¬ range c.val ⊆ (⋃ C ∈ (L : Set (Set X)), C)ᶜ) ∧
      ∀ z : M.halfPlaneCover ⁻¹' (⋃₀ (L : Set (Set X)))ᶜ,
        HConvex (connectedComponentIn
          (M.halfPlaneCover ⁻¹' (⋃₀ (L : Set (Set X)))ᶜ) z.val) := by
  obtain ⟨L, hgeo, hclosed, hvertices, _hunique, hfill⟩ :=
    exists_finite_geodesic_filling_graph R hg hR hGeom M
  refine ⟨L, hgeo, hclosed, hvertices,
    not_essential_circle_subset_filling_complement R hg hR M L hgeo hfill, ?_⟩
  intro z
  exact M.halfPlane_geodesicCut_component_hConvex (L : Set (Set X))
    (fun C hC => by
      obtain ⟨q, _hq, htrace⟩ := hgeo C hC
      exact ⟨q, htrace⟩) z

end LowDimensionalTopology.Geometry.Surfaces
