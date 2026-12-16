module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SimpleClosedGeodesicRepresentatives
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicCircle
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicFiniteIntersection
public import LowDimensionalTopology.Geometry.Surfaces.EssentialSimpleCircleRangeClassUnconditional
public import LowDimensionalTopology.Geometry.Surfaces.GeometricIntersectionCounts

/-!
# Finite intersections in distinct original simple free classes

Actual simple geodesic representatives in distinct classes have distinct
geometric images and therefore finite point intersection. For equal classes,
the original disjoint-representatives clause supplies the finite pair.
The unchanged full intersection-geometry proposition is consequently
equivalent to its disjoint-same-class and unavoidable-dual clauses together;
neither remaining clause is asserted here without a proof.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces
open LowDimensionalTopology.Geometry.Teichmuller

/-- Distinct original unoriented classes have actual finitely intersecting
essential embedded-circle representatives in their exact class fibres. -/
theorem exists_finite_intersection_representatives_of_ne
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (a b : EssentialSimpleFreeClass X) (hne : a ≠ b) :
    ∃ c d : EssentialSimpleCircle X,
      c.freeClass = a ∧ d.freeClass = b ∧ (range c.val ∩ range d.val).Finite := by
  let := R.compactSpace
  let := R.t2Space
  let M : HyperbolicSurfaceModel R.toRiemannSurface :=
    (R.hyperbolicOfGenusGeTwo hg hgenus).model
  obtain ⟨c₀, hc₀⟩ := Quotient.exists_rep a
  obtain ⟨d₀, hd₀⟩ := Quotient.exists_rep b
  obtain ⟨q, hcq, hq⟩ := simpleClosedGeodesicRepresentatives R g M hg hgenus c₀
  obtain ⟨r, hdr, hr⟩ := simpleClosedGeodesicRepresentatives R g M hg hgenus d₀
  obtain ⟨c, hcrange, hcfree⟩ := q.exists_essentialSimpleCircle hq
  obtain ⟨d, hdrange, hdfree⟩ := r.exists_essentialSimpleCircle hr
  have hc : c.freeClass = a := by
    refine Eq.trans ?_ hc₀
    apply (EssentialSimpleCircle.freeClass_eq_iff c c₀).mpr
    exact Or.inl ((circleRepresentativeLoop_freelyHomotopic_iff c.val c₀.val).mp
      (LiZhongQC.s30b_fh_trans hcfree (LiZhongQC.s30b_fh_symm hcq)))
  have hd : d.freeClass = b := by
    refine Eq.trans ?_ hd₀
    apply (EssentialSimpleCircle.freeClass_eq_iff d d₀).mpr
    exact Or.inl ((circleRepresentativeLoop_freelyHomotopic_iff d.val d₀.val).mp
      (LiZhongQC.s30b_fh_trans hdfree (LiZhongQC.s30b_fh_symm hdr)))
  have htrace : range q.curve ≠ range r.curve := by
    intro he
    have hcd := c.freeClass_eq_of_range_eq d (hcrange.trans (he.trans hdrange.symm))
    exact hne (hc.symm.trans (hcd.trans hd))
  refine ⟨c, d, hc, hd, ?_⟩
  rw [hcrange, hdrange]
  exact q.finite_inter_of_trace_ne r htrace

/-- The actual all-representative extended intersection infimum is finite
for distinct original classes, without the full intersection-geometry input. -/
theorem geometricIntersectionNumberENat_lt_top_of_ne
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (a b : EssentialSimpleFreeClass X) (hne : a ≠ b) :
    geometricIntersectionNumberENat a b < ⊤ := by
  obtain ⟨c, d, hc, hd, hfinite⟩ :=
    exists_finite_intersection_representatives_of_ne R hg hgenus a b hne
  exact (geometricIntersectionNumberENat_le a b c d hc hd).trans_lt hfinite.encard_lt_top

/-- The full original proposition is exactly its two remaining geometric
clauses: same-class disjoint representatives and unavoidable dual classes.
The finite-pair clause is proved from the former on the diagonal and from
actual simple geodesics off the diagonal. -/
theorem closedCurveIntersectionGeometry_iff_disjoint_and_duals
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g) :
    ((∀ a b : EssentialSimpleFreeClass X,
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
            (Set.range c.val ∩ Set.range d.val).Nonempty) ↔
      (∀ a : EssentialSimpleFreeClass X,
        ∃ c d : EssentialSimpleCircle X,
          c.freeClass = a ∧ d.freeClass = a ∧ Disjoint (range c.val) (range d.val)) ∧
      ∀ a : EssentialSimpleFreeClass X,
        ∃ b : EssentialSimpleFreeClass X,
          ∀ c d : EssentialSimpleCircle X,
            c.freeClass = a → d.freeClass = b → (range c.val ∩ range d.val).Nonempty := by
  constructor
  · intro h
    exact h.2
  · rintro ⟨hself, hdual⟩
    refine ⟨?_, hself, hdual⟩
    intro a b
    by_cases heq : a = b
    · subst b
      obtain ⟨c, d, hc, hd, hdis⟩ := hself a
      refine ⟨c, d, hc, hd, ?_⟩
      rw [Set.disjoint_iff_inter_eq_empty.mp hdis]
      exact Set.finite_empty
    · exact exists_finite_intersection_representatives_of_ne R hg hgenus a b heq

end LowDimensionalTopology.Geometry.Surfaces
