module

public import LowDimensionalTopology.Geometry.Surfaces.PositivePantsTwistData
public import LowDimensionalTopology.Geometry.Surfaces.EssentialSimpleClassAction
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicDehnSmooth

/-! A finite succession of actual Dehn twists makes prescribed original
simple classes positive simultaneously. Every move is represented by a
positive smooth automorphism of the same original closed surface. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Teichmuller Teichmuller.AngularTwist

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- One actual twist move makes all crossing members positive and preserves
every member already positive, including those disjoint from its core. -/
theorem exists_oriented_smooth_twist_making_finite_positive
    (f : NonzeroNonnegativeSpectrum X)
    (hfixed : ZeroIntersectionDehnClassesFixed R hg hR hGeom)
    (hgrowth : PositiveBoundaryDehnGrowth R hg hR hGeom f)
    (a₀ : EssentialSimpleFreeClass X) (ha₀ : 0 < (f.val a₀ : ℝ))
    (F : Finset (EssentialSimpleFreeClass X))
    (hF : ∀ b ∈ F, 0 < (f.val b : ℝ) ∨
      0 < geometricIntersectionNumber R hg hR hGeom a₀ b) :
    ∃ φ : OrientedSurfaceAut R, ∀ b ∈ F,
      0 < (f.val (essentialSimpleFreeClassEquiv φ.toHomeomorph b) : ℝ) := by
  classical
  let := R.compactSpace
  let := R.t2Space
  let M := (R.hyperbolicOfGenusGeTwo hg hR).model
  obtain ⟨d, rfl⟩ := Quotient.exists_rep a₀
  obtain ⟨q, hqfree, hq⟩ := simpleClosedGeodesicRepresentatives R g M hg hR d
  obtain ⟨c, hc, hcfree⟩ := q.exists_essentialSimpleCircle hq
  have hclass : c.freeClass = d.freeClass :=
    (c.freeClass_eq_iff d).mpr (Or.inl ((circleRepresentativeLoop_freelyHomotopic_iff _ _).mp
      (LiZhongQC.s30b_fh_trans hcfree (LiZhongQC.s30b_fh_symm hqfree))))
  have hfc : 0 < (f.val c.freeClass : ℝ) := by rwa [hclass]
  obtain ⟨A, hA, hAo, hcore⟩ := q.exists_closed_annulus_circleParam hq
  have hAc : range (fun z => A (z, angularCoreHeight)) = range c.val := by
    have hEq : (fun z => A (z, angularCoreHeight)) = q.circleParam := funext hcore
    rw [hEq, q.circleParam_range, hc]
  have ha : 0 < (angularCoreHeight : ℝ) ∧ (angularCoreHeight : ℝ) < 1 := by
    constructor <;> norm_num [angularCoreHeight]
  let N (b : EssentialSimpleFreeClass X) : ℕ :=
    if hb : 0 < geometricIntersectionNumber R hg hR hGeom c.freeClass b then
      Classical.choose (hgrowth c A hA hAo angularCoreHeight ha hAc b hb hfc)
    else 0
  let n : ℕ := max 1 (F.sup N)
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hpositive (b : EssentialSimpleFreeClass X) (hb : b ∈ F) :
      0 < (f.val (essentialSimpleFreeClassEquiv ((dehnAmbientHomeomorph A hA hAo) ^ n) b) : ℝ) := by
    by_cases hbi : 0 < geometricIntersectionNumber R hg hR hGeom c.freeClass b
    · have hN := Classical.choose_spec (hgrowth c A hA hAo angularCoreHeight ha hAc b hbi hfc)
      have hbn : N b ≤ n := (Finset.le_sup hb).trans (le_max_right _ _)
      dsimp only [N] at hbn
      rw [dite_eq_left hbi] at hbn
      exact hN.2 n hbn
    · have hzero := Nat.eq_zero_of_not_pos hbi
      rw [hfixed c A hA hAo angularCoreHeight ha hAc b hzero n]
      rcases hF b hb with hp | hi
      · exact hp
      · exact False.elim (hbi (hclass ▸ hi))
  obtain ⟨φ, hφ⟩ := q.exists_oriented_smooth_dehn_pow R hg hR hq A hA hAo angularCoreHeight ha
    (hAc.trans hc) n
  refine ⟨φ, fun b hb => ?_⟩
  rw [← essentialSimpleFreeClassEquiv_apply_eq_of_homotopic hφ b]
  exact hpositive b hb

set_option backward.isDefEq.respectTransparency false in
/-- Every prescribed finite set of original simple free classes can be
made positive by one actual positive smooth automorphism, provided the
three separate geometric twist inputs hold. -/
theorem exists_oriented_smooth_making_finite_positive
    (f : NonzeroNonnegativeSpectrum X)
    (hpartner : HasPositiveCrossingPartners R hg hR hGeom f)
    (hfixed : ZeroIntersectionDehnClassesFixed R hg hR hGeom)
    (hgrowth : PositiveBoundaryDehnGrowth R hg hR hGeom f)
    (F : Finset (EssentialSimpleFreeClass X)) :
    ∃ φ : OrientedSurfaceAut R, ∀ b ∈ F,
      0 < (f.val (essentialSimpleFreeClassEquiv φ.toHomeomorph b) : ℝ) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      exact ⟨1, by simp⟩
  | @insert a F ha ih =>
      obtain ⟨φ, hφ⟩ := ih
      obtain ⟨c, hc, hca⟩ := hpartner (essentialSimpleFreeClassEquiv φ.toHomeomorph a)
      let F' := (insert a F).image (essentialSimpleFreeClassEquiv φ.toHomeomorph)
      have hF' : ∀ b ∈ F', 0 < (f.val b : ℝ) ∨
          0 < geometricIntersectionNumber R hg hR hGeom c b := by
        intro b hb
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hb
        rcases Finset.mem_insert.mp hd with rfl | hd
        · exact Or.inr hca
        · exact Or.inl (hφ d hd)
      obtain ⟨ψ, hψ⟩ := exists_oriented_smooth_twist_making_finite_positive
        R hg hR hGeom f hfixed hgrowth c hc F' hF'
      refine ⟨ψ * φ, fun b hb => ?_⟩
      change 0 < (f.val (essentialSimpleFreeClassEquiv (φ.toHomeomorph.trans ψ.toHomeomorph) b) : ℝ)
      rw [essentialSimpleFreeClassEquiv_trans_apply]
      exact hψ _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩)

/-- The same genuine smooth automorphism works on every member of an
actual finite indexed circle family. -/
theorem exists_oriented_smooth_making_finite_circles_positive
    (f : NonzeroNonnegativeSpectrum X)
    (hpartner : HasPositiveCrossingPartners R hg hR hGeom f)
    (hfixed : ZeroIntersectionDehnClassesFixed R hg hR hGeom)
    (hgrowth : PositiveBoundaryDehnGrowth R hg hR hGeom f)
    {κ : Type*} [Fintype κ] (L : κ → EssentialSimpleCircle X) :
    ∃ φ : OrientedSurfaceAut R, ∀ j : κ,
      0 < (f.val ((L j).mapHomeomorph φ.toHomeomorph).freeClass : ℝ) := by
  classical
  obtain ⟨φ, hφ⟩ := exists_oriented_smooth_making_finite_positive R hg hR hGeom f
    hpartner hfixed hgrowth (Finset.univ.image fun j => (L j).freeClass)
  exact ⟨φ, fun j => hφ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)⟩

end LowDimensionalTopology.Geometry.Surfaces
