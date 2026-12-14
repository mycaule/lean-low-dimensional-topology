module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FiniteFillingIntersectionLength
public import LowDimensionalTopology.Geometry.Surfaces.IntersectionLengthFiniteness

/-! Finite filling intersection coordinates are proper on original simple free classes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators

namespace LowDimensionalTopology.Geometry.Surfaces

/-- Some finite filling family of original essential simple free classes
has finite bounded intersection-coordinate sets. Both a bound on the sum
and a common bound on the separate coordinates give finite class sets. -/
theorem exists_finite_filling_intersection_proper_coordinates
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) :
    ∃ S : Finset (EssentialSimpleFreeClass X),
      (∀ a : EssentialSimpleFreeClass X, ∃ b ∈ S,
        0 < geometricIntersectionNumber R hg hR hGeom a b) ∧
      (∀ N : ℕ, {a : EssentialSimpleFreeClass X |
        ∑ b ∈ S, geometricIntersectionNumber R hg hR hGeom a b ≤ N}.Finite) ∧
      ∀ N : ℕ, {a : EssentialSimpleFreeClass X |
        ∀ b ∈ S, geometricIntersectionNumber R hg hR hGeom a b ≤ N}.Finite := by
  classical
  obtain ⟨F, _hgeoF, K, hK, hbound⟩ :=
    exists_finite_geodesic_intersection_length_bound R hg hR hGeom M
  obtain ⟨S₀, hS₀⟩ := exists_finite_intersection_filling_system R hg hR hGeom
  let S := F.image EssentialSimpleCircle.freeClass ∪ S₀
  let C : ℝ := K * F.card
  have hC : 0 ≤ C := mul_nonneg hK (Nat.cast_nonneg _)
  have hlength : ∀ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) →
      ∀ c : EssentialSimpleCircle X, range c.val = range q.curve →
        q.length.toReal ≤ C *
          ((∑ b ∈ S, geometricIntersectionNumber R hg hR hGeom c.freeClass b : ℕ) : ℝ) := by
    intro q hq c hc
    have hsum : (∑ b ∈ F, geometricIntersectionNumber R hg hR hGeom c.freeClass b.freeClass : ℕ) ≤
        F.card * ∑ b ∈ S, geometricIntersectionNumber R hg hR hGeom c.freeClass b := by
      calc
        (∑ b ∈ F, geometricIntersectionNumber R hg hR hGeom c.freeClass b.freeClass : ℕ) ≤
            ∑ _b ∈ F, ∑ d ∈ S, geometricIntersectionNumber R hg hR hGeom c.freeClass d := by
          apply Finset.sum_le_sum
          intro b hb
          apply Finset.single_le_sum (fun d _ => Nat.zero_le
            (geometricIntersectionNumber R hg hR hGeom c.freeClass d))
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
        _ = F.card * ∑ b ∈ S, geometricIntersectionNumber R hg hR hGeom c.freeClass b := by simp
    have hsumR :
        ((∑ b ∈ F, geometricIntersectionNumber R hg hR hGeom c.freeClass b.freeClass : ℕ) : ℝ) ≤
        (F.card : ℝ) *
          ((∑ b ∈ S, geometricIntersectionNumber R hg hR hGeom c.freeClass b : ℕ) : ℝ) := by
      exact_mod_cast hsum
    apply (hbound q hq c hc).trans
    simpa only [C, mul_assoc] using mul_le_mul_of_nonneg_left hsumR hK
  refine ⟨S, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨b, hb, hpos⟩ := hS₀ a
    exact ⟨b, Finset.mem_union_right _ hb, hpos⟩
  · exact finite_intersection_sublevel_of_geodesic_length_bound R hg hR hGeom M S C hC hlength
  · exact finite_coordinate_box_of_geodesic_length_bound R hg hR hGeom M S C hC hlength

end LowDimensionalTopology.Geometry.Surfaces
