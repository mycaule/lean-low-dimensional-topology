/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CoveringIsometryRectifiableTransport

/-! Actual isometry squares over a specified subset transport all original
rectifiable curves supported there. The subset map has no ambient extension,
and the curve's full parameter and weighted BV length are retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces.HyperbolicSurfaceModel
open Hyperbolic
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : RiemannSurface X} {S : RiemannSurface Y}
variable (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S)

/-- The actual BV lift of a curve in the specified source subset has an
isometric target lift using only the covering square over that subset. -/
theorem exists_rectifiable_lift_image_of_restricted_covering_isometry
    {A : Set X} (e : A → Y) (f : ℍ → ℍ) (hf : Isometry f)
    (hcover : ∀ u (hu : M.halfPlaneCover u ∈ A),
      N.halfPlaneCover (f u) = e ⟨M.halfPlaneCover u, hu⟩)
    (q : RiemannSurfaceRectifiableCurvePiece R) (hqA : range q.curve ⊆ A) :
    ∃ d : RectifiableCurve, d.a = 0 ∧ d.b = 1 ∧
      (∃ hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (d.curve t).im,
        ∀ t : I, N.halfPlaneCover ⟨d.curve t, hpos t t.property⟩ =
          e ⟨q.curve t, hqA (mem_range_self t)⟩) ∧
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
  have hu : M.halfPlaneCover ⟨c.curve t, hpos t t.property⟩ ∈ A := by
    rw [hp]
    exact hqA (mem_range_self t)
  rw [he, hcover _ hu]
  exact congrArg e (Subtype.ext (hp t))

/-- Any two actual original rectifiable curves related by the restricted
covering square have equal full BV length, with arbitrary clocks. -/
theorem rectifiableCurveLength_eq_of_restricted_covering_isometry
    {A : Set X} (e : A → Y) (f : ℍ → ℍ) (hf : Isometry f)
    (hcover : ∀ u (hu : M.halfPlaneCover u ∈ A),
      N.halfPlaneCover (f u) = e ⟨M.halfPlaneCover u, hu⟩)
    (q : RiemannSurfaceRectifiableCurvePiece R) (hqA : range q.curve ⊆ A)
    (r : RiemannSurfaceRectifiableCurvePiece S)
    (hcurve : ∀ t : I, r.curve t = e ⟨q.curve t, hqA (mem_range_self t)⟩) :
    N.rectifiableCurveLength r = M.rectifiableCurveLength q := by
  obtain ⟨d, ha, hb, ⟨hpos, hp⟩, hlen⟩ :=
    M.exists_rectifiable_lift_image_of_restricted_covering_isometry N e f hf hcover q hqA
  exact (N.rectifiableCurveLength_eq_of_lift r d ha hb hpos
    (fun t => (hp t).trans (hcurve t).symm)).trans hlen

/-- A continuous map of the actual source subset has a target original-
atlas rectifiable image for every curve in the subset. No map outside it
is used, and the entire weighted BV length is proved equal. -/
theorem exists_rectifiable_image_of_restricted_covering_isometry
    {A : Set X} (e : C(A, Y)) (f : ℍ → ℍ) (hf : Isometry f)
    (hcover : ∀ u (hu : M.halfPlaneCover u ∈ A),
      N.halfPlaneCover (f u) = e ⟨M.halfPlaneCover u, hu⟩)
    (q : RiemannSurfaceRectifiableCurvePiece R) (hqA : range q.curve ⊆ A) :
    ∃ r : RiemannSurfaceRectifiableCurvePiece S,
      (∀ t : I, r.curve t = e ⟨q.curve t, hqA (mem_range_self t)⟩) ∧
      N.rectifiableCurveLength r = M.rectifiableCurveLength q := by
  obtain ⟨d, ha, hb, ⟨hpos, hp⟩, hlen⟩ :=
    M.exists_rectifiable_lift_image_of_restricted_covering_isometry N e f hf hcover q hqA
  let c : C(I, A) :=
    ⟨fun t => ⟨q.curve t, hqA (mem_range_self t)⟩, q.curve.continuous.subtype_mk _⟩
  let r : RiemannSurfaceRectifiableCurvePiece S :=
    { curve := e.comp c
      rectifiable := (N.chartwiseRectifiable_iff_exists_rectifiable_lift _).mpr
        ⟨d, ha, hb, hpos, hp⟩ }
  refine ⟨r, fun _ => rfl, ?_⟩
  exact (N.rectifiableCurveLength_eq_of_lift r d ha hb hpos hp).trans hlen

end LowDimensionalTopology.Geometry.Surfaces.HyperbolicSurfaceModel
