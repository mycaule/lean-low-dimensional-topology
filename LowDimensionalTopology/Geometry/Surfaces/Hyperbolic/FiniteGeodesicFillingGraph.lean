module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FiniteGeodesicFillingSystem

/-! Finite crossing vertices and unique branches of an actual geodesic filling graph. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces

/-- Actual points shared by distinct traces of the finite curve family. -/
def geodesicCrossingVertices {X : Type} (L : Finset (Set X)) : Set X :=
  ⋃ C ∈ (L : Set (Set X)), ⋃ D ∈ (L : Set (Set X)),
    if C = D then ∅ else C ∩ D

/-- Distinct actual closed-geodesic traces have finite intersections, hence
the whole finite family has only finitely many crossing vertices. -/
theorem finite_geodesicCrossingVertices
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (L : Finset (Set X))
    (hL : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C) :
    (geodesicCrossingVertices L).Finite := by
  classical
  apply L.finite_toSet.biUnion
  intro C hC
  apply L.finite_toSet.biUnion
  intro D hD
  by_cases heq : C = D
  · simp only [heq, ite_true]
    exact finite_empty
  · simp only [heq, ite_false]
    obtain ⟨q, rfl⟩ := hL C hC
    obtain ⟨r, rfl⟩ := hL D hD
    exact q.finite_inter_of_trace_ne r heq

/-- Away from the actual crossing vertices, a point of the curve union
belongs to exactly one of its original geometric traces. -/
theorem unique_geodesicTrace_off_crossingVertices
    {X : Type} (L : Finset (Set X)) {x : X}
    (hx : x ∈ ⋃ C ∈ (L : Set (Set X)), C)
    (hvertex : x ∉ geodesicCrossingVertices L) :
    ∃! C : Set X, C ∈ L ∧ x ∈ C := by
  classical
  obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp hx
  refine ⟨C, ⟨hC, hxC⟩, ?_⟩
  intro D hD
  by_contra hne
  apply hvertex
  apply mem_iUnion₂.mpr
  refine ⟨C, hC, mem_iUnion₂.mpr ⟨D, hD.1, ?_⟩⟩
  simpa only [Ne.symm hne, ite_false, mem_inter_iff] using And.intro hxC hD.2

/-- The finite filling system is an actual closed finite union of simple
geodesic traces, with finitely many crossings and unique traces elsewhere.
Every original simple geodesic crosses this graph in a distinct trace. -/
theorem exists_finite_geodesic_filling_graph
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) :
    ∃ L : Finset (Set X),
      (∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
        Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C) ∧
      IsClosed (⋃ C ∈ (L : Set (Set X)), C) ∧
      (geodesicCrossingVertices L).Finite ∧
      (∀ x ∈ (⋃ C ∈ (L : Set (Set X)), C) \ geodesicCrossingVertices L,
        ∃! C : Set X, C ∈ L ∧ x ∈ C) ∧
      ∀ r : OriginalClosedGeodesic M,
        Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) →
        ∃ C ∈ L, range r.curve ≠ C ∧ (range r.curve ∩ C).Nonempty := by
  classical
  let := R.t2Space
  obtain ⟨Q, hsimple, hfill⟩ := exists_finite_geodesic_filling_system R hg hR hGeom M
  let L := Q.image (fun q : OriginalClosedGeodesic M => range q.curve)
  have hL : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C := by
    intro C hC
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨q, hsimple q hq, rfl⟩
  refine ⟨L, hL, ?_, ?_, ?_, ?_⟩
  · apply L.finite_toSet.isClosed_biUnion
    intro C hC
    obtain ⟨q, hq, rfl⟩ := hL C hC
    let := R.compactSpace
    obtain ⟨c, hc, _⟩ := q.exists_essentialSimpleCircle hq
    rw [← hc]
    exact (isCompact_range c.val.continuous).isClosed
  · exact finite_geodesicCrossingVertices M L (fun C hC => by
      obtain ⟨q, _hq, ht⟩ := hL C hC
      exact ⟨q, ht⟩)
  · intro x hx
    exact unique_geodesicTrace_off_crossingVertices L hx.1 hx.2
  · intro r hr
    obtain ⟨q, hq, hne, hcross⟩ := hfill r hr
    exact ⟨range q.curve, Finset.mem_image.mpr ⟨q, hq, rfl⟩, hne, hcross⟩

end LowDimensionalTopology.Geometry.Surfaces
