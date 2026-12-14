module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SimpleGeodesicClassLengthFiniteness
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SimpleClosedGeodesicRepresentatives
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicCircle
public import LowDimensionalTopology.Geometry.Surfaces.GeometricIntersectionNumber

/-!
A genuine uniform geometric length estimate implies properness of the
finite intersection coordinates on the original simple free classes.
The length estimate remains an explicit premise of this reduction.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces
open Teichmuller

/-- Once actual geodesic length is controlled by the finite intersection
sum, every fixed bound on that sum leaves finitely many original simple
classes. The required geometric estimate is explicit, with the same model. -/
theorem finite_intersection_sublevel_of_geodesic_length_bound
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (S : Finset (EssentialSimpleFreeClass X)) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) →
      ∀ c : EssentialSimpleCircle X, range c.val = range q.curve →
        q.length.toReal ≤ C *
          ((∑ b ∈ S, geometricIntersectionNumber R hg hR hGeom c.freeClass b : ℕ) : ℝ))
    (N : ℕ) :
    {a : EssentialSimpleFreeClass X |
      ∑ b ∈ S, geometricIntersectionNumber R hg hR hGeom a b ≤ N}.Finite := by
  classical
  let := R.compactSpace
  let := R.t2Space
  apply (R.bounded_simpleGeodesicFreeClasses_finite M (C * N)).subset
  intro a ha
  obtain ⟨c0, hc0⟩ := Quotient.exists_rep a
  obtain ⟨q, hfree, hq⟩ := simpleClosedGeodesicRepresentatives R g M hg hR c0
  obtain ⟨c, hctrace, hcfree⟩ := q.exists_essentialSimpleCircle hq
  have hcclass : c.freeClass = a := by
    refine Eq.trans ?_ hc0
    apply (EssentialSimpleCircle.freeClass_eq_iff c c0).mpr
    exact Or.inl ((circleRepresentativeLoop_freelyHomotopic_iff c.val c0.val).mp
      (LiZhongQC.s30b_fh_trans hcfree (LiZhongQC.s30b_fh_symm hfree)))
  refine ⟨q, hq, ?_, c, hctrace, hcclass⟩
  apply (hbound q hq c hctrace).trans
  apply mul_le_mul_of_nonneg_left _ hC
  rw [hcclass]
  exact_mod_cast ha

/-- A common bound on every coordinate of a finite filling family is also
a finite-class condition under the same actual geometric length estimate. -/
theorem finite_coordinate_box_of_geodesic_length_bound
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (S : Finset (EssentialSimpleFreeClass X)) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) →
      ∀ c : EssentialSimpleCircle X, range c.val = range q.curve →
        q.length.toReal ≤ C *
          ((∑ b ∈ S, geometricIntersectionNumber R hg hR hGeom c.freeClass b : ℕ) : ℝ))
    (N : ℕ) :
    {a : EssentialSimpleFreeClass X |
      ∀ b ∈ S, geometricIntersectionNumber R hg hR hGeom a b ≤ N}.Finite := by
  classical
  apply (finite_intersection_sublevel_of_geodesic_length_bound
    R hg hR hGeom M S C hC hbound (S.card * N)).subset
  intro a ha
  calc
    ∑ b ∈ S, geometricIntersectionNumber R hg hR hGeom a b ≤ ∑ _b ∈ S, N :=
      Finset.sum_le_sum (fun b hb => ha b hb)
    _ = S.card * N := by simp

end LowDimensionalTopology.Geometry.Surfaces
