/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CoveringIsometryRectifiableTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AntianalyticHomeomorphCurveGerms
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsReflectedSeams
/-! Transport the given complete original seam record through a genuine
antianalytic covering isometry. The target C1 curve retains its literal
clock, full length, all-rectifiable minimality, geodesic extension, actual
interior and both regular inward orthogonal endpoint germs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

theorem HyperbolicSurfaceModel.exists_antianalytic_shortest_orthogonal_seam_image
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S)
    (e : X ≃ₜ Y) (ι : ℍ ≃ᵢ ℍ)
    (hcover : ∀ u, N.halfPlaneCover (ι u) = e (M.halfPlaneCover u))
    (he : RiemannAntianalyticMap R.toRiemannAtlas S.toRiemannAtlas e)
    (C A B : Set X) (q : HyperbolicSurfaceC1CurvePiece M)
    (hgeo : IsOriginalGeodesicArc M q.curve)
    (hclosed : range q.curve ⊆ closure C)
    (hinterior : ∀ t ∈ Ioo (0 : I) 1, q.curve t ∈ C)
    (hstart : q.curve 0 ∈ A) (hend : q.curve 1 ∈ B)
    (hstartorth : HasRegularOrthogonalInwardGerms R (range q.curve ∩ C) A (q.curve 0))
    (hendorth : HasRegularOrthogonalInwardGerms R (range q.curve ∩ C) B (q.curve 1))
    (hmin : ∀ p : RiemannSurfaceRectifiableCurvePiece R,
      range p.curve ⊆ closure C → p.curve 0 ∈ A → p.curve 1 ∈ B →
        ENNReal.ofReal q.length ≤ M.rectifiableCurveLength p) :
    ∃ r : HyperbolicSurfaceC1CurvePiece N,
      (∀ t : I, r.curve t = e (q.curve t)) ∧ r.length = q.length ∧
      IsOriginalGeodesicArc N r.curve ∧
      range r.curve ⊆ closure (e '' C) ∧
      (∀ t ∈ Ioo (0 : I) 1, r.curve t ∈ e '' C) ∧
      r.curve 0 ∈ e '' A ∧ r.curve 1 ∈ e '' B ∧
      HasRegularOrthogonalInwardGerms S (range r.curve ∩ e '' C) (e '' A) (r.curve 0) ∧
      HasRegularOrthogonalInwardGerms S (range r.curve ∩ e '' C) (e '' B) (r.curve 1) ∧
      ∀ p : RiemannSurfaceRectifiableCurvePiece S,
        range p.curve ⊆ closure (e '' C) → p.curve 0 ∈ e '' A → p.curve 1 ∈ e '' B →
          ENNReal.ofReal r.length ≤ N.rectifiableCurveLength p := by
  obtain ⟨r, hr, hlen, hrmin⟩ :=
    M.exists_c1_shortest_image_of_covering_isometry N e ι hcover C A B q hmin
  have hcurve : (r.curve : I → Y) = e ∘ q.curve := funext hr
  have hrange : range r.curve = e '' range q.curve := by
    rw [hcurve, range_comp]
  have hinner : e '' (range q.curve ∩ C) = range r.curve ∩ e '' C := by
    rw [Set.image_inter e.injective, hrange]
  refine ⟨r, hr, hlen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrmin⟩
  · rw [hcurve]
    exact hgeo.map_covering_isometry e ι hcover
  · rw [hrange, ← e.image_closure]
    exact image_mono hclosed
  · intro t ht
    rw [hr]
    exact mem_image_of_mem e (hinterior t ht)
  · rw [hr]
    exact mem_image_of_mem e hstart
  · rw [hr]
    exact mem_image_of_mem e hend
  · have h := hstartorth.map_antianalyticHomeomorph e he
    rwa [hinner, ← hr 0] at h
  · have h := hendorth.map_antianalyticHomeomorph e he
    rwa [hinner, ← hr 1] at h

end LowDimensionalTopology.Geometry.Surfaces
