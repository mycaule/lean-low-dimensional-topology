module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.GeodesicIntersectionLengthUpper
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicGeometricIntersection
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SimpleClosedGeodesicRepresentatives

/-! Every fixed original simple class has geometric intersection bounded by length. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces
open Teichmuller

/-- For any fixed essential simple original free class, its geometric
intersection with every actual simple geodesic is bounded by a constant
times the full original geodesic length, independently of its clock. -/
theorem exists_geometricIntersectionNumber_le_geodesic_length
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) (b : EssentialSimpleFreeClass X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) →
      ∀ c : EssentialSimpleCircle X, range c.val = range q.curve →
        (geometricIntersectionNumber R hg hR hGeom c.freeClass b : ℝ) ≤ C * q.length.toReal := by
  let := R.compactSpace
  let := R.t2Space
  obtain ⟨b₀, hb₀⟩ := Quotient.exists_rep b
  obtain ⟨r, hbr, hr⟩ := simpleClosedGeodesicRepresentatives R g M hg hR b₀
  obtain ⟨d, hdtrace, hdfree⟩ := r.exists_essentialSimpleCircle hr
  have hdclass : d.freeClass = b := by
    refine Eq.trans ?_ hb₀
    apply (EssentialSimpleCircle.freeClass_eq_iff d b₀).mpr
    exact Or.inl ((circleRepresentativeLoop_freelyHomotopic_iff d.val b₀.val).mp
      (LiZhongQC.s30b_fh_trans hdfree (LiZhongQC.s30b_fh_symm hbr)))
  obtain ⟨C, hC, hbound⟩ := r.exists_intersection_count_length_bound R hr
  refine ⟨C, hC, ?_⟩
  intro q hq c hc
  by_cases htrace : range q.curve = range r.curve
  · have hclass : c.freeClass = b :=
      (c.freeClass_eq_of_range_eq d (hc.trans (htrace.trans hdtrace.symm))).trans hdclass
    rw [hclass, geometricIntersectionNumber_self R hg hR hGeom, Nat.cast_zero]
    exact mul_nonneg hC ENNReal.toReal_nonneg
  · have hcount := q.intersection_ncard_eq_geometricIntersectionNumber R hg hR hGeom
      r hq hr htrace c d hc hdtrace
    rw [hdclass] at hcount
    rw [← hcount]
    exact hbound q hq htrace

end LowDimensionalTopology.Geometry.Surfaces
