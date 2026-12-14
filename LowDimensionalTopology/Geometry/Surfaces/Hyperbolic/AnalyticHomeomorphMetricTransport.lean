module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AnalyticModelTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.UniformizationCoveringIsometry

/-! An actual analytic homeomorphism between specified hyperbolic models
has a genuine SL lift. It preserves the actual point metric and every original
rectifiable full BV length, with no regularity assumption on the curve clock. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

namespace HyperbolicSurfaceModel
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : RiemannSurface X} {S : RiemannSurface Y}
  (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S)

/-- The analytic comparison has an actual SL lift through both specified
whole native covers. The target model need not be a chosen image presentation. -/
theorem exists_analyticHomeomorph_realSL
    (e : X ≃ₜ Y) (he : RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas e) :
    ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      ∀ u : ℍ, N.halfPlaneCover (A • u) = e (M.halfPlaneCover u) := by
  let B := M.mapAnalyticHomeomorph e he
  obtain ⟨Γ, _hΓ, hp⟩ := B.exists_halfPlaneCover_uniformization
  obtain ⟨Δ, _hΔ, hq⟩ := N.exists_halfPlaneCover_uniformization
  exact S.exists_covering_realSL hp hq

/-- A genuine native covering isometry and an injective original map
preserve both original quotient distances, using their actual nearest fibers. -/
theorem distance_eq_of_covering_isometry (e : X → Y) (he : Function.Injective e)
    (ι : ℍ ≃ᵢ ℍ) (hcover : ∀ u : ℍ, N.halfPlaneCover (ι u) = e (M.halfPlaneCover u))
    (x y : X) : N.distance (e x) (e y) = M.distance x y := by
  obtain ⟨u, hu⟩ := M.halfPlaneCover_surjective x
  apply le_antisymm
  · obtain ⟨v, hv, hd⟩ := M.exists_distance_realizing_halfPlane_lift u y
    have h := N.distance_halfPlaneCover_le (ι u) (ι v)
    rw [hcover, hcover, hu, hv, ι.dist_eq] at h
    rw [← hd, hu] at h
    exact h
  · obtain ⟨v, hv, hd⟩ := N.exists_distance_realizing_halfPlane_lift (ι u) (e y)
    have hvM : M.halfPlaneCover (ι.symm v) = y := by
      apply he
      rw [← hcover, ι.apply_symm_apply, hv]
    have h := M.distance_halfPlaneCover_le u (ι.symm v)
    rw [hu, hvM] at h
    have hd' : dist u (ι.symm v) = N.distance (e x) (e y) := by
      rw [← ι.dist_eq u (ι.symm v), ι.apply_symm_apply, ← hd, hcover, hu]
    exact h.trans_eq hd'

theorem analyticHomeomorph_distance
    (e : X ≃ₜ Y) (he : RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas e) (x y : X) :
    N.distance (e x) (e y) = M.distance x y := by
  obtain ⟨A, hA⟩ := M.exists_analyticHomeomorph_realSL N e he
  exact M.distance_eq_of_covering_isometry N e e.injective (hSLIsometry A) hA x y

include M in
/-- Every original chartwise rectifiable curve remains so through the
actual analytic homeomorphism, with its entire parameter unchanged. -/
theorem analyticHomeomorph_rectifiable_iff
    (e : X ≃ₜ Y) (he : RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas e) (α : C(I, X)) :
    R.toRiemannAtlas.IsRectifiableCurve α ↔
      S.toRiemannAtlas.IsRectifiableCurve ((⟨e, e.continuous⟩ : C(X, Y)).comp α) :=
  rectifiable_iff_of_halfPlaneCover_square (M.mapAnalyticHomeomorph e he) M
    (⟨e, e.continuous⟩ : C(X, Y)) (fun _ => rfl) α

/-- The complete weighted BV integral is preserved by an actual SL cover
square, including singular clocks, pauses, and repeated traversals. -/
theorem rectifiableCurveLength_eq_of_realSL_cover_square
    (e : X → Y) (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hcover : ∀ u : ℍ, N.halfPlaneCover (A • u) = e (M.halfPlaneCover u))
    (q : RiemannSurfaceRectifiableCurvePiece R) (r : RiemannSurfaceRectifiableCurvePiece S)
    (hcurve : ∀ t : I, r.curve t = e (q.curve t)) :
    N.rectifiableCurveLength r = M.rectifiableCurveLength q := by
  let c := M.rectifiableCurveLift q
  obtain ⟨ha, hb, hpos, hp⟩ := M.rectifiableCurveLift_spec q
  have hcpos : ∀ t ∈ Icc c.a c.b, 0 < (c.curve t).im := by
    intro t ht
    exact hpos t (by simpa only [c, ha, hb] using ht)
  let d := c.mapHalfPlaneSL2 A hcpos
  have hdpos (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) : 0 < (d.curve t).im :=
    (A • UpperHalfPlane.ofComplex (c.curve t)).im_pos
  have hdproj (t : I) : N.halfPlaneCover ⟨d.curve t, hdpos t t.property⟩ = r.curve t := by
    have hd : (⟨d.curve t, hdpos t t.property⟩ : ℍ) = A • ⟨c.curve t, hpos t t.property⟩ := by
      apply UpperHalfPlane.ext
      change ((A • UpperHalfPlane.ofComplex ((⟨c.curve t, hpos t t.property⟩ : ℍ) : ℂ) : ℍ) : ℂ) = _
      rw [UpperHalfPlane.ofComplex_apply]
    rw [hd, hcover, hp, hcurve]
  calc
    N.rectifiableCurveLength r = d.weightedLength (fun ζ : ℂ => ENNReal.ofReal (1 / ζ.im)) :=
      N.rectifiableCurveLength_eq_of_lift r d ha hb hdpos hdproj
    _ = M.rectifiableCurveLength q := c.mapHalfPlaneSL2_weightedLength A hcpos

/-- Actual analytic whole-surface comparisons preserve full original BV
lengths for every given rectifiable parameterized curve. -/
theorem analyticHomeomorph_rectifiableCurveLength
    (e : X ≃ₜ Y) (he : RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas e)
    (q : RiemannSurfaceRectifiableCurvePiece R) (r : RiemannSurfaceRectifiableCurvePiece S)
    (hcurve : ∀ t : I, r.curve t = e (q.curve t)) :
    N.rectifiableCurveLength r = M.rectifiableCurveLength q := by
  obtain ⟨A, hA⟩ := M.exists_analyticHomeomorph_realSL N e he
  exact M.rectifiableCurveLength_eq_of_realSL_cover_square N e A hA q r hcurve

end HyperbolicSurfaceModel
end LowDimensionalTopology.Geometry.Surfaces
