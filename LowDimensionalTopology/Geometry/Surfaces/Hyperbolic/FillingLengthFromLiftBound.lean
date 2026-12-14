module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.BoundedLiftComplementLength
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicGeometricIntersection
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicTraceLength

/-!
The full geometric length estimate follows from a genuine uniform bound on
the actual lifted complementary chambers. The same original geodesics and
all original topological-circle representatives are retained.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators

namespace LowDimensionalTopology.Geometry.Surfaces

/-- Counting a finite union of cuts never exceeds the sum of its actual
intersection counts. No disjointness of the cutting curves is required. -/
theorem ncard_inter_finset_union_le_sum
    {X I : Type*} (s : Set X) (F : Finset I) (A : I → Set X) :
    (s ∩ ⋃ i ∈ (F : Set I), A i).ncard ≤ ∑ i ∈ F, (s ∩ A i).ncard := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
    have he : s ∩ (⋃ j ∈ ((insert i F : Finset I) : Set I), A j) =
        (s ∩ A i) ∪ (s ∩ ⋃ j ∈ (F : Set I), A j) := by
      ext x
      simp only [Finset.coe_insert, Set.biUnion_insert, mem_inter_iff, mem_union]
      tauto
    rw [he, Finset.sum_insert hi]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- A positive-intersection finite geodesic family with uniformly bounded
actual lifted complementary chambers controls every actual simple geodesic
length by its original finite geometric-intersection coordinates. -/
theorem exists_intersection_length_bound_of_uniform_lift_complement_bound
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (F : Finset (EssentialSimpleCircle X))
    (hgeo : ∀ b ∈ F, ∃ r : OriginalClosedGeodesic M,
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) ∧
        range r.curve = range b.val)
    (hfill : ∀ a : EssentialSimpleFreeClass X, ∃ b ∈ F,
      0 < geometricIntersectionNumber R hg hR hGeom a b.freeClass)
    (D : ℝ) (hD : 0 ≤ D)
    (hbound : UniformLiftComplementBound M
      (⋃ b ∈ (F : Set (EssentialSimpleCircle X)), range b.val) D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) →
      ∀ c : EssentialSimpleCircle X, range c.val = range q.curve →
        q.length.toReal ≤ K *
          ((∑ b ∈ F, geometricIntersectionNumber R hg hR hGeom c.freeClass b.freeClass : ℕ) : ℝ) := by
  classical
  let := R.compactSpace
  choose r hr htrace using fun b : F => hgeo b.val b.property
  let A : ℝ := ∑ b : F, (r b).length.toReal
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  refine ⟨2 * D + A, by positivity, ?_⟩
  intro q hq c hc
  let n : ℕ := ∑ b ∈ F, geometricIntersectionNumber R hg hR hGeom c.freeClass b.freeClass
  have hn : 1 ≤ n := by
    obtain ⟨b, hb, hpos⟩ := hfill c.freeClass
    change 1 ≤ ∑ d ∈ F, geometricIntersectionNumber R hg hR hGeom c.freeClass d.freeClass
    exact (Nat.succ_le_of_lt hpos).trans
      (Finset.single_le_sum (fun d _ => Nat.zero_le
        (geometricIntersectionNumber R hg hR hGeom c.freeClass d.freeClass)) hb)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases he : ∃ b ∈ F, range q.curve = range b.val
  · obtain ⟨b, hb, hqb⟩ := he
    let j : F := ⟨b, hb⟩
    have hlen : q.length.toReal = (r j).length.toReal := by
      rw [q.length_eq_of_simple_trace_eq (r j) hq (hr j) (hqb.trans (htrace j).symm)]
    have hle : (r j).length.toReal ≤ A :=
      Finset.single_le_sum (fun i _ =>
        (show 0 ≤ (r i).length.toReal from ENNReal.toReal_nonneg)) (Finset.mem_univ j)
    change q.length.toReal ≤ (2 * D + A) * n
    rw [hlen]
    nlinarith
  · have hne (b : F) : range q.curve ≠ range (r b).curve := by
      intro ht
      exact he ⟨b.val, b.property, ht.trans (htrace b)⟩
    have hf (b : EssentialSimpleCircle X) (hb : b ∈ F) :
        (range q.curve ∩ range b.val).Finite := by
      let j : F := ⟨b, hb⟩
      rw [← htrace j]
      exact q.finite_inter_of_trace_ne (r j) (hne j)
    have hfinite : (range q.curve ∩
        ⋃ b ∈ (F : Set (EssentialSimpleCircle X)), range b.val).Finite := by
      have h := F.finite_toSet.biUnion hf
      apply h.subset
      rintro x ⟨hxq, hx⟩
      obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨b, hb, hxq, hxb⟩
    have hcount (b : EssentialSimpleCircle X) (hb : b ∈ F) :
        (range q.curve ∩ range b.val).ncard =
          geometricIntersectionNumber R hg hR hGeom c.freeClass b.freeClass := by
      let j : F := ⟨b, hb⟩
      simpa only [htrace j] using
        q.intersection_ncard_eq_geometricIntersectionNumber R hg hR hGeom
          (r j) hq (hr j) (hne j) c b hc (htrace j).symm
    have hcard : (range q.curve ∩
        ⋃ b ∈ (F : Set (EssentialSimpleCircle X)), range b.val).ncard ≤ n := by
      apply (ncard_inter_finset_union_le_sum (range q.curve) F (fun b => range b.val)).trans
      exact Finset.sum_le_sum (fun b hb => (hcount b hb).le)
    have hlen := q.length_le_of_uniform_lift_complement_bound hq _ hfinite D hD hbound
    have hcardR : ((range q.curve ∩
        ⋃ b ∈ (F : Set (EssentialSimpleCircle X)), range b.val).ncard : ℝ) ≤ n := by
      exact_mod_cast hcard
    change q.length.toReal ≤ (2 * D + A) * n
    nlinarith

end LowDimensionalTopology.Geometry.Surfaces
