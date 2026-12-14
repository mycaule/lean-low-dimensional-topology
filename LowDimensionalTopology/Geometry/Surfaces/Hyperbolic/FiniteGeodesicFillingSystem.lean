module

public import LowDimensionalTopology.Geometry.Surfaces.FiniteIntersectionFillingSystem

/-! A finite filling system retaining its actual original simple geodesics. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces
open Teichmuller

/-- On any supplied actual hyperbolic model, finitely many actual simple
closed geodesics cross every actual simple closed geodesic transversely.
The selected curves themselves and their same original metric are retained. -/
theorem exists_finite_geodesic_filling_system
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) :
    ∃ Q : Finset (OriginalClosedGeodesic M),
      (∀ q ∈ Q, Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) ∧
      ∀ r : OriginalClosedGeodesic M,
        Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) →
        ∃ q ∈ Q, range r.curve ≠ range q.curve ∧
          (range r.curve ∩ range q.curve).Nonempty := by
  classical
  let := R.compactSpace
  let := R.t2Space
  obtain ⟨S, hS⟩ := exists_finite_intersection_filling_system R hg hR hGeom
  choose c hc using fun b : S => Quotient.exists_rep b.val
  choose q hcfree hq using fun b : S => simpleClosedGeodesicRepresentatives R g M hg hR (c b)
  choose d hdtrace hdfree using fun b : S => (q b).exists_essentialSimpleCircle (hq b)
  have hdclass (b : S) : (d b).freeClass = b.val := by
    refine Eq.trans ?_ (hc b)
    apply (EssentialSimpleCircle.freeClass_eq_iff (d b) (c b)).mpr
    exact Or.inl ((circleRepresentativeLoop_freelyHomotopic_iff (d b).val (c b).val).mp
      (LiZhongQC.s30b_fh_trans (hdfree b) (LiZhongQC.s30b_fh_symm (hcfree b))))
  let Q := Finset.univ.image q
  refine ⟨Q, ?_, ?_⟩
  · intro t ht
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ht
    exact hq b
  · intro r hr
    obtain ⟨a, hatrace, _hafree⟩ := r.exists_essentialSimpleCircle hr
    obtain ⟨b, hb, hpos⟩ := hS a.freeClass
    let j : S := ⟨b, hb⟩
    have hne : range r.curve ≠ range (q j).curve := by
      intro he
      have hab : a.freeClass = b :=
        (a.freeClass_eq_of_range_eq (d j) (hatrace.trans (he.trans (hdtrace j).symm))).trans
          (hdclass j)
      rw [hab, geometricIntersectionNumber_self R hg hR hGeom] at hpos
      exact (Nat.lt_irrefl 0) hpos
    refine ⟨q j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hne, ?_⟩
    have hcount := r.intersection_ncard_eq_geometricIntersectionNumber
      R hg hR hGeom (q j) hr (hq j) hne a (d j) hatrace (hdtrace j)
    rw [hdclass j] at hcount
    exact (Set.ncard_pos (r.finite_inter_of_trace_ne (q j) hne)).mp
      (by simpa only [hcount] using hpos)

end LowDimensionalTopology.Geometry.Surfaces
