module
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.RectifiableIsometryLength
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.RectifiableCurves
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CoveringIsometryC1Transport

/-! Actual covering isometries preserve original-atlas rectifiability and
the full weighted BV length, in both orientations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic
namespace HyperbolicSurfaceModel
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {R : RiemannSurface X} {S : RiemannSurface Y}
  (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S)

/-- The actual source lift transforms to a genuine target lift with the
same parameter and full length, also for orientation-reversing isometries. -/
theorem exists_rectifiable_lift_image_of_covering_isometry
    (e : X → Y) (f : ℍ → ℍ) (hf : Isometry f)
    (hcover : ∀ u : ℍ, N.halfPlaneCover (f u) = e (M.halfPlaneCover u))
    (q : RiemannSurfaceRectifiableCurvePiece R) :
    ∃ d : RectifiableCurve, d.a = 0 ∧ d.b = 1 ∧
      (∃ hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (d.curve t).im,
        ∀ t : I, N.halfPlaneCover ⟨d.curve t, hpos t t.property⟩ = e (q.curve t)) ∧
      d.weightedLength (fun ζ : ℂ => ENNReal.ofReal (1 / ζ.im)) = M.rectifiableCurveLength q := by
  let c := M.rectifiableCurveLift q
  obtain ⟨ha, hb, hpos, hp⟩ := M.rectifiableCurveLift_spec q
  have hcpos : ∀ t ∈ Icc c.a c.b, 0 < (c.curve t).im := by
    intro t ht
    exact hpos t (by simpa only [c, ha, hb] using ht)
  obtain ⟨d, hda, hdb, ⟨hdpos, hd⟩, hlen⟩ := c.exists_halfPlane_isometry_image hcpos f hf
  have h0 : d.a = 0 := hda.trans ha
  have h1 : d.b = 1 := hdb.trans hb
  have hdpos' : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (d.curve t).im := by
    intro t ht
    exact hdpos t (by simpa only [h0, h1] using ht)
  refine ⟨d, h0, h1, ⟨hdpos', ?_⟩, hlen⟩
  intro t
  have he : (⟨d.curve t, hdpos' t t.property⟩ : ℍ) =
      f ⟨c.curve t, hpos t t.property⟩ := by
    apply UpperHalfPlane.ext
    exact hd t (by simpa only [c, ha, hb] using t.property)
  rw [he, hcover, hp]

/-- Every pair of actual original rectifiable curves related by the whole
covering square has equal full BV length, without assumptions on its clock. -/
theorem rectifiableCurveLength_eq_of_covering_isometry
    (e : X → Y) (f : ℍ → ℍ) (hf : Isometry f)
    (hcover : ∀ u : ℍ, N.halfPlaneCover (f u) = e (M.halfPlaneCover u))
    (q : RiemannSurfaceRectifiableCurvePiece R) (r : RiemannSurfaceRectifiableCurvePiece S)
    (hcurve : ∀ t : I, r.curve t = e (q.curve t)) :
    N.rectifiableCurveLength r = M.rectifiableCurveLength q := by
  obtain ⟨d, ha, hb, ⟨hpos, hp⟩, hlen⟩ :=
    M.exists_rectifiable_lift_image_of_covering_isometry N e f hf hcover q
  exact (N.rectifiableCurveLength_eq_of_lift r d ha hb hpos
    (fun t => (hp t).trans (hcurve t).symm)).trans hlen

/-- The actual transported curve is rectifiable in the target's original
analytic atlas. The original compact-parameter path is unchanged. -/
theorem exists_rectifiable_image_of_covering_isometry
    (e : C(X, Y)) (f : ℍ → ℍ) (hf : Isometry f)
    (hcover : ∀ u : ℍ, N.halfPlaneCover (f u) = e (M.halfPlaneCover u))
    (q : RiemannSurfaceRectifiableCurvePiece R) :
    ∃ r : RiemannSurfaceRectifiableCurvePiece S,
      (∀ t : I, r.curve t = e (q.curve t)) ∧
      N.rectifiableCurveLength r = M.rectifiableCurveLength q := by
  obtain ⟨d, ha, hb, ⟨hpos, hp⟩, hlen⟩ :=
    M.exists_rectifiable_lift_image_of_covering_isometry N e f hf hcover q
  let r : RiemannSurfaceRectifiableCurvePiece S :=
    { curve := e.comp q.curve
      rectifiable := (N.chartwiseRectifiable_iff_exists_rectifiable_lift _).mpr
        ⟨d, ha, hb, hpos, hp⟩ }
  refine ⟨r, fun _ => rfl, ?_⟩
  exact (N.rectifiableCurveLength_eq_of_lift r d ha hb hpos hp).trans hlen

/-- The actual C1 seam retains minimality against every original target
rectifiable competitor, including singular parametrizations. Competitors are
pulled back through the same genuine inverse covering isometry. -/
theorem exists_c1_shortest_image_of_covering_isometry
    (e : X ≃ₜ Y) (ι : ℍ ≃ᵢ ℍ)
    (hcover : ∀ u : ℍ, N.halfPlaneCover (ι u) = e (M.halfPlaneCover u))
    (C A B : Set X) (q : HyperbolicSurfaceC1CurvePiece M)
    (hmin : ∀ p : RiemannSurfaceRectifiableCurvePiece R,
      range p.curve ⊆ closure C → p.curve 0 ∈ A → p.curve 1 ∈ B →
        ENNReal.ofReal q.length ≤ M.rectifiableCurveLength p) :
    ∃ r : HyperbolicSurfaceC1CurvePiece N,
      (∀ t : I, r.curve t = e (q.curve t)) ∧ r.length = q.length ∧
      ∀ p : RiemannSurfaceRectifiableCurvePiece S,
        range p.curve ⊆ closure (e '' C) → p.curve 0 ∈ e '' A → p.curve 1 ∈ e '' B →
          ENNReal.ofReal r.length ≤ N.rectifiableCurveLength p := by
  obtain ⟨r, hr, hlen⟩ := M.exists_c1_image_of_covering_isometry N e ι ι.isometry hcover q
  have hc' (v : ℍ) : M.halfPlaneCover (ι.symm v) = e.symm (N.halfPlaneCover v) := by
    apply e.injective
    rw [← hcover, ι.apply_symm_apply, e.apply_symm_apply]
  refine ⟨r, hr, hlen, ?_⟩
  intro p hpC hpA hpB
  obtain ⟨s, hs, hslen⟩ := N.exists_rectifiable_image_of_covering_isometry M
    (⟨e.symm, e.symm.continuous⟩ : C(Y, X)) ι.symm ι.symm.isometry hc' p
  change ∀ t : I, s.curve t = e.symm (p.curve t) at hs
  have hsC : range s.curve ⊆ closure C := by
    rintro y ⟨t, rfl⟩
    rw [hs]
    have h := hpC (mem_range_self t)
    rw [← e.image_closure] at h
    obtain ⟨x, hx, hxe⟩ := h
    simpa only [← hxe, e.symm_apply_apply] using hx
  have hsA : s.curve 0 ∈ A := by
    obtain ⟨a, ha, hpa⟩ := hpA
    rw [hs, ← hpa, e.symm_apply_apply]
    exact ha
  have hsB : s.curve 1 ∈ B := by
    obtain ⟨b, hb, hpb⟩ := hpB
    rw [hs, ← hpb, e.symm_apply_apply]
    exact hb
  rw [hlen, ← hslen]
  exact hmin s hsC hsA hsB

end HyperbolicSurfaceModel
end LowDimensionalTopology.Geometry.Surfaces
