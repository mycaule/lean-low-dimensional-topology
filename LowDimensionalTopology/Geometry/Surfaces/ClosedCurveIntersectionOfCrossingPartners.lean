module

public import LowDimensionalTopology.Geometry.Surfaces.ClosedCurveIntersectionDisjointRepresentatives
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalDisjointCircleGeodesics

/-!
# The remaining crossing-partner input for original intersection geometry

An actual pair of distinct crossing geodesics forces every pair of circle
representatives in their original unoriented classes to intersect. The full
original intersection-geometry proposition therefore follows conditionally
from existence of simple crossing partners. That existence remains an
explicit inline hypothesis; no proof of it is asserted here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces
open LowDimensionalTopology.Geometry.Teichmuller

private theorem circle_exists_oriented_homotopy_of_freeClass_eq
    {X : Type} [TopologicalSpace X] (c d : EssentialSimpleCircle X)
    (h : c.freeClass = d.freeClass) :
    ∃ c' : EssentialSimpleCircle X,
      range c'.val = range c.val ∧ c'.val.Homotopic d.val := by
  rcases (EssentialSimpleCircle.freeClass_eq_iff c d).mp h with hforward | hreverse
  · exact ⟨c, rfl, hforward⟩
  · refine ⟨c.reverse, ?_, ?_⟩
    · ext x
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨z⁻¹, rfl⟩
      · rintro ⟨z, rfl⟩
        refine ⟨z⁻¹, ?_⟩
        change c.val (z⁻¹)⁻¹ = c.val z
        rw [inv_inv]
    · have hh := hreverse.comp (ContinuousMap.Homotopic.refl circleReversal)
      simpa only [EssentialSimpleCircle.reverse, comp_circleReversal_twice] using hh

/-- Distinct crossing original geodesics force intersection for every pair
of actual representatives in the specified original unoriented class fibres. -/
theorem OriginalClosedGeodesic.representatives_inter_nonempty_of_crossing
    {X : Type} [TopologicalSpace X] [CompactSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q r : OriginalClosedGeodesic M)
    (c₀ d₀ : EssentialSimpleCircle X)
    (hc₀ : LiZhongQC.FreelyHomotopic (circleRepresentativeLoop c₀.val) q.toLoop)
    (hd₀ : LiZhongQC.FreelyHomotopic (circleRepresentativeLoop d₀.val) r.toLoop)
    (hne : range q.curve ≠ range r.curve)
    (hcross : (range q.curve ∩ range r.curve).Nonempty)
    (c d : EssentialSimpleCircle X)
    (hc : c.freeClass = c₀.freeClass) (hd : d.freeClass = d₀.freeClass) :
    (range c.val ∩ range d.val).Nonempty := by
  obtain ⟨c', hc'range, hc'hom⟩ := circle_exists_oriented_homotopy_of_freeClass_eq c c₀ hc
  obtain ⟨d', hd'range, hd'hom⟩ := circle_exists_oriented_homotopy_of_freeClass_eq d d₀ hd
  have hc'q : LiZhongQC.FreelyHomotopic (circleRepresentativeLoop c'.val) q.toLoop :=
    LiZhongQC.s30b_fh_trans (circleRepresentativeLoop_homotopic hc'hom) hc₀
  have hd'r : LiZhongQC.FreelyHomotopic (circleRepresentativeLoop d'.val) r.toLoop :=
    LiZhongQC.s30b_fh_trans (circleRepresentativeLoop_homotopic hd'hom) hd₀
  by_contra hnone
  have hdis : Disjoint (range c.val) (range d.val) :=
    Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hnone)
  have hdis' : Disjoint (range c'.val) (range d'.val) := by
    rw [hc'range, hd'range]
    exact hdis
  rcases q.trace_eq_or_disjoint_of_disjoint_circle_representatives r c' d' hc'q hd'r hdis' with
    heq | hsep
  · exact hne heq
  · obtain ⟨x, hxq, hxr⟩ := hcross
    exact Set.disjoint_left.mp hsep hxq hxr

/-- Conditional reduction of the unchanged original intersection-geometry
contract to existence of a distinct crossing simple partner for every actual
original single-traversal closed geodesic. The remaining input is explicit. -/
theorem closedCurveIntersectionGeometry_of_simple_crossing_partners
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (hpartners : ∀ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) →
        ∃ r : OriginalClosedGeodesic M,
          Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) ∧
          range q.curve ≠ range r.curve ∧ (range q.curve ∩ range r.curve).Nonempty) :
    (∀ a b : EssentialSimpleFreeClass X,
      ∃ c d : EssentialSimpleCircle X,
        c.freeClass = a ∧ d.freeClass = b ∧
          (Set.range c.val ∩ Set.range d.val).Finite) ∧
    (∀ a : EssentialSimpleFreeClass X,
      ∃ c d : EssentialSimpleCircle X,
        c.freeClass = a ∧ d.freeClass = a ∧
          Disjoint (Set.range c.val) (Set.range d.val)) ∧
    ∀ a : EssentialSimpleFreeClass X,
      ∃ b : EssentialSimpleFreeClass X,
        ∀ c d : EssentialSimpleCircle X,
          c.freeClass = a → d.freeClass = b →
            (Set.range c.val ∩ Set.range d.val).Nonempty := by
  let := R.compactSpace
  apply (closedCurveIntersectionGeometry_iff_unavoidable_duals R hg hgenus).mpr
  intro a
  obtain ⟨c₀, hc₀⟩ := Quotient.exists_rep a
  obtain ⟨q, hcq, hq⟩ := simpleClosedGeodesicRepresentatives R g M hg hgenus c₀
  obtain ⟨r, hr, hne, hcross⟩ := hpartners q hq
  obtain ⟨d₀, _hd₀range, hdr⟩ := r.exists_essentialSimpleCircle hr
  refine ⟨d₀.freeClass, ?_⟩
  intro c d hc hd
  exact q.representatives_inter_nonempty_of_crossing r c₀ d₀ hcq hdr hne hcross c d
    (hc.trans hc₀.symm) hd

end LowDimensionalTopology.Geometry.Surfaces
