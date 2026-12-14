module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AnalyticHomeomorphMetricTransport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsReflectedSeams

/-! Actual analytic comparisons retain the specified original seam clock,
full BV length, and minimality against every original rectifiable competitor.
The destination hyperbolic model is prescribed rather than replaced. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : RiemannSurface X} {S : RiemannSurface Y}

/-- Construct the image of every original rectifiable curve in the
prescribed destination atlas, retaining its actual parameter and full length. -/
theorem HyperbolicSurfaceModel.exists_analyticHomeomorph_rectifiable_image
    (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S)
    (e : X ≃ₜ Y) (he : RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas e)
    (q : RiemannSurfaceRectifiableCurvePiece R) :
    ∃ r : RiemannSurfaceRectifiableCurvePiece S,
      (∀ t : I, r.curve t = e (q.curve t)) ∧
      N.rectifiableCurveLength r = M.rectifiableCurveLength q := by
  let r : RiemannSurfaceRectifiableCurvePiece S :=
    ⟨(⟨e, e.continuous⟩ : C(X, Y)).comp q.curve,
      (M.analyticHomeomorph_rectifiable_iff e he q.curve).mp q.rectifiable⟩
  exact ⟨r, fun _ => rfl, M.analyticHomeomorph_rectifiableCurveLength N e he q r (fun _ => rfl)⟩

/-- The same actual original finite geodesic arc is geodesic in any
specified destination model, via the genuine SL covering comparison. -/
theorem IsOriginalGeodesicArc.map_analyticHomeomorph
    {M : HyperbolicSurfaceModel R} (N : HyperbolicSurfaceModel S)
    (e : X ≃ₜ Y) (he : RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas e)
    {p : I → X} (hp : IsOriginalGeodesicArc M p) :
    IsOriginalGeodesicArc N (e ∘ p) := by
  obtain ⟨A, hA⟩ := M.exists_analyticHomeomorph_realSL N e he
  exact hp.map_covering_isometry e (hSLIsometry A) hA

/-- All-rectifiable shortestness is transported to all actual competitors
in the target closed core. No preferred lift or new shortest-path certificate
is supplied; competitors are pulled back through the same analytic inverse. -/
theorem HyperbolicSurfaceModel.exists_analyticHomeomorph_shortest_image
    (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S)
    (e : X ≃ₜ Y) (he : RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas e)
    (C A B : Set X) (q : RiemannSurfaceRectifiableCurvePiece R)
    (hmin : ∀ p : RiemannSurfaceRectifiableCurvePiece R,
      range p.curve ⊆ closure C → p.curve 0 ∈ A → p.curve 1 ∈ B →
        M.rectifiableCurveLength q ≤ M.rectifiableCurveLength p) :
    ∃ r : RiemannSurfaceRectifiableCurvePiece S,
      (∀ t : I, r.curve t = e (q.curve t)) ∧
      N.rectifiableCurveLength r = M.rectifiableCurveLength q ∧
      ∀ p : RiemannSurfaceRectifiableCurvePiece S,
        range p.curve ⊆ closure (e '' C) → p.curve 0 ∈ e '' A → p.curve 1 ∈ e '' B →
          N.rectifiableCurveLength r ≤ N.rectifiableCurveLength p := by
  obtain ⟨r, hr, hlen⟩ := M.exists_analyticHomeomorph_rectifiable_image N e he q
  refine ⟨r, hr, hlen, ?_⟩
  intro p hpC hpA hpB
  obtain ⟨s, hs, hslen⟩ := N.exists_analyticHomeomorph_rectifiable_image M e.symm
    (riemannAnalyticMap_homeomorph_symm e he) p
  have hsC : range s.curve ⊆ closure C := by
    rintro y ⟨t, rfl⟩
    rw [hs]
    have h := hpC (mem_range_self t)
    rw [← e.image_closure] at h
    obtain ⟨x, hx, hxe⟩ := h
    rw [← hxe, e.symm_apply_apply]
    exact hx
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

end LowDimensionalTopology.Geometry.Surfaces
