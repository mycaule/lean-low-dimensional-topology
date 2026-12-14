module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicIntersectionLowerBound
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicFiniteIntersection

/-!
Actual distinct simple closed geodesics realize the geometric intersection
minimum taken over all original topological-circle representatives.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces

/-- Distinct simple original geodesics realize the extended intersection
infimum over every actual embedded-circle representative of the two classes. -/
theorem OriginalClosedGeodesic.intersection_encard_eq_geometricIntersectionNumberENat
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} (q r : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X))
    (hneq : range q.curve ≠ range r.curve)
    (c d : EssentialSimpleCircle X)
    (hc : range c.val = range q.curve) (hd : range d.val = range r.curve) :
    (range q.curve ∩ range r.curve).encard =
      geometricIntersectionNumberENat c.freeClass d.freeClass := by
  let := R.compactSpace
  let := R.t2Space
  obtain ⟨c0, hc0param, hc0range, _hc0free⟩ := q.exists_essentialSimpleCircle_parameter hq
  obtain ⟨d0, hd0param, hd0range, _hd0free⟩ := r.exists_essentialSimpleCircle_parameter hr
  have hc0class : c0.freeClass = c.freeClass :=
    c0.freeClass_eq_of_range_eq c (hc0range.trans hc.symm)
  have hd0class : d0.freeClass = d.freeClass :=
    d0.freeClass_eq_of_range_eq d (hd0range.trans hd.symm)
  apply le_antisymm
  · apply le_geometricIntersectionNumberENat
    intro c' d' hc' hd'
    exact q.intersection_encard_le_of_simple_circles R hg hR r hneq c0 d0
      hc0param hd0param c' d' (hc0class.trans hc'.symm) (hd0class.trans hd'.symm)
  · have h := geometricIntersectionNumberENat_le c.freeClass d.freeClass c d rfl rfl
    simpa only [hc, hd] using h

/-- The actual finite number of intersection points of distinct simple
closed geodesics is the original natural geometric intersection number.
The supplied intersection-geometry proof only fixes that existing API's
conversion from the already proved finite extended minimum. -/
theorem OriginalClosedGeodesic.intersection_ncard_eq_geometricIntersectionNumber
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} (q r : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X))
    (hneq : range q.curve ≠ range r.curve)
    (c d : EssentialSimpleCircle X)
    (hc : range c.val = range q.curve) (hd : range d.val = range r.curve) :
    (range q.curve ∩ range r.curve).ncard =
      geometricIntersectionNumber R hg hR hGeom c.freeClass d.freeClass := by
  apply ENat.natCast_inj.mp
  calc
    ((range q.curve ∩ range r.curve).ncard : ℕ∞) =
        (range q.curve ∩ range r.curve).encard :=
      (q.finite_inter_of_trace_ne r hneq).cast_ncard_eq
    _ = geometricIntersectionNumberENat c.freeClass d.freeClass :=
      q.intersection_encard_eq_geometricIntersectionNumberENat R hg hR r hq hr hneq c d hc hd
    _ = (geometricIntersectionNumber R hg hR hGeom c.freeClass d.freeClass : ℕ∞) :=
      (natCast_geometricIntersectionNumber R hg hR hGeom c.freeClass d.freeClass).symm

/-- Any choice of actual circle parameterizations of the two distinct
geodesic traces gives the same exact original intersection count. -/
theorem OriginalClosedGeodesic.exists_circle_geometricIntersectionNumber
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} (q r : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X))
    (hneq : range q.curve ≠ range r.curve) :
    ∃ c d : EssentialSimpleCircle X,
      range c.val = range q.curve ∧ range d.val = range r.curve ∧
      (range q.curve ∩ range r.curve).ncard =
        geometricIntersectionNumber R hg hR hGeom c.freeClass d.freeClass := by
  let := R.compactSpace
  obtain ⟨c, hc, _⟩ := q.exists_essentialSimpleCircle hq
  obtain ⟨d, hd, _⟩ := r.exists_essentialSimpleCircle hr
  exact ⟨c, d, hc, hd,
    q.intersection_ncard_eq_geometricIntersectionNumber R hg hR hGeom r hq hr hneq c d hc hd⟩

end LowDimensionalTopology.Geometry.Surfaces
