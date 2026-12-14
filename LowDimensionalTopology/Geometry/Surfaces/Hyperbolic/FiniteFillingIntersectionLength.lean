module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FiniteFillingUniformLiftBound
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FillingLengthFromLiftBound
public import LowDimensionalTopology.Geometry.Surfaces.FiniteIntersectionFillingSystem

/-! Finite actual geodesic intersection coordinates control original simple lengths. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators

namespace LowDimensionalTopology.Geometry.Surfaces
open Teichmuller

/-- There is a finite family of actual original simple geodesic circles
whose geometric intersection coordinates bound every original simple geodesic
length. No chamber bound or length comparison is assumed. -/
theorem exists_finite_geodesic_intersection_length_bound
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) :
    ∃ F : Finset (EssentialSimpleCircle X),
      (∀ b ∈ F, ∃ r : OriginalClosedGeodesic M,
        Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range r.curve = range b.val) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ q : OriginalClosedGeodesic M,
        Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) →
        ∀ c : EssentialSimpleCircle X, range c.val = range q.curve →
          q.length.toReal ≤ K *
            ((∑ b ∈ F, geometricIntersectionNumber R hg hR hGeom c.freeClass b.freeClass : ℕ) : ℝ) := by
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
  let F := Finset.univ.image d
  have hgeoF : ∀ b ∈ F, ∃ r : OriginalClosedGeodesic M,
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range r.curve = range b.val := by
    intro b hb
    obtain ⟨a, _ha, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨q a, hq a, (hdtrace a).symm⟩
  have hfill : ∀ a : EssentialSimpleFreeClass X, ∃ b ∈ F,
      0 < geometricIntersectionNumber R hg hR hGeom a b.freeClass := by
    intro a
    obtain ⟨b, hb, hpos⟩ := hS a
    let j : S := ⟨b, hb⟩
    refine ⟨d j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, ?_⟩
    simpa only [hdclass j] using hpos
  let L := F.image (fun b => range b.val)
  have hgeoL : ∀ C ∈ L, ∃ r : OriginalClosedGeodesic M,
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range r.curve = C := by
    intro C hC
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hC
    exact hgeoF b hb
  have hno : ∀ a : EssentialSimpleCircle X, ¬ range a.val ⊆ (⋃₀ (L : Set (Set X)))ᶜ := by
    intro a ha
    obtain ⟨b, hb, hpos⟩ := hfill a.freeClass
    have hdis : range a.val ∩ range b.val = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hxa, hxb⟩
      exact ha hxa (mem_sUnion.mpr
        ⟨range b.val, Finset.mem_image.mpr ⟨b, hb, rfl⟩, hxb⟩)
    have hfinite : (range a.val ∩ range b.val).Finite := hdis.symm ▸ finite_empty
    have hle := geometricIntersectionNumber_le R hg hR hGeom
      a.freeClass b.freeClass a b rfl rfl hfinite
    rw [hdis, ncard_empty] at hle
    exact (Nat.not_lt_of_ge hle) hpos
  obtain ⟨D, hD, hbound⟩ := M.exists_uniform_filling_lift_bound R L hgeoL hno
  have hZ : ⋃₀ (L : Set (Set X)) = ⋃ b ∈ (F : Set (EssentialSimpleCircle X)), range b.val := by
    ext x
    simp only [L, mem_sUnion, Finset.mem_coe, Finset.mem_image, mem_iUnion]
    aesop
  have hboundF : UniformLiftComplementBound M
      (⋃ b ∈ (F : Set (EssentialSimpleCircle X)), range b.val) D := hZ ▸ hbound
  exact ⟨F, hgeoF, exists_intersection_length_bound_of_uniform_lift_complement_bound
    R hg hR hGeom M F hgeoF hfill D hD hboundF⟩

end LowDimensionalTopology.Geometry.Surfaces
