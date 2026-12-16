module

public import LowDimensionalTopology.Geometry.Surfaces.ClosedCurveIntersectionFiniteRepresentatives
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicParallelCircles

/-!
# Same-class disjoint representatives on the original closed surface

A proved simple geodesic representative and its actual metric collar supply
two disjoint circles in the exact original free-class fibre. Together with
off-diagonal geodesic finiteness this proves the original finite-pair clause.
The full unchanged intersection-geometry proposition is reduced precisely to
its original unavoidable-dual clause, which remains an explicit obligation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces
open LowDimensionalTopology.Geometry.Teichmuller

/-- Every original simple free class has two actual disjoint representatives
in its exact original class fibre, obtained from a proved metric collar. -/
theorem exists_disjoint_representatives_same_freeClass
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g) (a : EssentialSimpleFreeClass X) :
    ∃ c d : EssentialSimpleCircle X,
      c.freeClass = a ∧ d.freeClass = a ∧ Disjoint (range c.val) (range d.val) := by
  let := R.compactSpace
  let M : HyperbolicSurfaceModel R.toRiemannSurface :=
    (R.hyperbolicOfGenusGeTwo hg hgenus).model
  obtain ⟨c₀, hc₀⟩ := Quotient.exists_rep a
  obtain ⟨q, hcq, hq⟩ := simpleClosedGeodesicRepresentatives R g M hg hgenus c₀
  obtain ⟨c, d, hc, hd, hdis⟩ := q.exists_disjoint_essentialSimpleCircles hq
  have hclass (b : EssentialSimpleCircle X)
      (hb : LiZhongQC.FreelyHomotopic (circleRepresentativeLoop b.val) q.toLoop) :
      b.freeClass = a := by
    refine Eq.trans ?_ hc₀
    apply (EssentialSimpleCircle.freeClass_eq_iff b c₀).mpr
    exact Or.inl ((circleRepresentativeLoop_freelyHomotopic_iff b.val c₀.val).mp
      (LiZhongQC.s30b_fh_trans hb (LiZhongQC.s30b_fh_symm hcq)))
  exact ⟨c, d, hclass c hc, hclass d hd, hdis⟩

/-- Every pair, including equal original classes, has finitely intersecting
actual essential simple representatives in the exact prescribed fibres. -/
theorem exists_finite_intersection_representatives
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (a b : EssentialSimpleFreeClass X) :
    ∃ c d : EssentialSimpleCircle X,
      c.freeClass = a ∧ d.freeClass = b ∧ (range c.val ∩ range d.val).Finite := by
  by_cases heq : a = b
  · subst b
    obtain ⟨c, d, hc, hd, hdis⟩ := exists_disjoint_representatives_same_freeClass R hg hgenus a
    refine ⟨c, d, hc, hd, ?_⟩
    rw [Set.disjoint_iff_inter_eq_empty.mp hdis]
    exact Set.finite_empty
  · exact exists_finite_intersection_representatives_of_ne R hg hgenus a b heq

/-- The literal all-representative extended intersection minimum is finite
for all original classes, without any unavoidable-dual assumption. -/
theorem geometricIntersectionNumberENat_lt_top_of_genus
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g) (a b : EssentialSimpleFreeClass X) :
    geometricIntersectionNumberENat a b < ⊤ := by
  obtain ⟨c, d, hc, hd, hfinite⟩ := exists_finite_intersection_representatives R hg hgenus a b
  exact (geometricIntersectionNumberENat_le a b c d hc hd).trans_lt hfinite.encard_lt_top

/-- The literal all-representative extended intersection minimum has zero
diagonal on the same original class quotient. -/
theorem geometricIntersectionNumberENat_self_of_genus
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g) (a : EssentialSimpleFreeClass X) :
    geometricIntersectionNumberENat a a = 0 := by
  obtain ⟨c, d, hc, hd, hdis⟩ := exists_disjoint_representatives_same_freeClass R hg hgenus a
  apply le_antisymm
  · calc
      geometricIntersectionNumberENat a a ≤ (range c.val ∩ range d.val).encard :=
        geometricIntersectionNumberENat_le a a c d hc hd
      _ = 0 := by rw [Set.disjoint_iff_inter_eq_empty.mp hdis, Set.encard_empty]
  · exact bot_le

/-- The full unchanged original intersection-geometry proposition is
equivalent to its original unavoidable-dual clause. The two representative
existence clauses are supplied by the proved geodesic and metric-collar APIs. -/
theorem closedCurveIntersectionGeometry_iff_unavoidable_duals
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
      ∀ a : EssentialSimpleFreeClass X,
        ∃ b : EssentialSimpleFreeClass X,
          ∀ c d : EssentialSimpleCircle X,
            c.freeClass = a → d.freeClass = b → (range c.val ∩ range d.val).Nonempty := by
  constructor
  · intro h
    exact h.2.2
  · intro hdual
    exact (closedCurveIntersectionGeometry_iff_disjoint_and_duals R hg hgenus).mpr
      ⟨exists_disjoint_representatives_same_freeClass R hg hgenus, hdual⟩

end LowDimensionalTopology.Geometry.Surfaces
