/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.LocalGeodesicLength
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.RectifiableC1Compatibility
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.RectifiableLiftBounds
public import LowDimensionalTopology.Geometry.Fuchsian.TriangleGroup.DiscreteTriangleArea
/-! A genuine separating mirror gives a strictly shorter competitor for
an actual original globally shortest curve. The competitor lies in the
same closed convex lift and keeps its target on the same original cuff;
no preferred lift or extra regularity of the given curve is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- Reflecting the other endpoint across a genuine separating mirror
strictly shortens the native distance. -/
theorem HalfPlaneLine.reflection_dist_lt_of_normal_mul_neg
    (L : HalfPlaneLine) (u v : ℍ) (hneg : L.normalTimeAt u * L.normalTimeAt v < 0) :
    dist u (L.reflection v) < dist u v := by
  have hc : Real.cosh (dist u (L.reflection v)) < Real.cosh (dist u v) := by
    have he := Fuchsian.triangleArea_reflection_cosh L u v
    nlinarith only [he, hneg]
  simpa only [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg] using hc

end LowDimensionalTopology.Geometry.Hyperbolic
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- A native convex set gives an actual original rectifiable competitor
between its given projected endpoints, of exactly the native distance. -/
theorem HyperbolicSurfaceModel.exists_rectifiable_join_in_convex_lift
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (S : Set ℍ) (hS : HConvex S)
    (u v : ℍ) (hu : u ∈ S) (hv : v ∈ S) :
    ∃ p : RiemannSurfaceRectifiableCurvePiece R,
      p.curve 0 = M.halfPlaneCover u ∧ p.curve 1 = M.halfPlaneCover v ∧
      range p.curve ⊆ M.halfPlaneCover '' S ∧
      M.rectifiableCurveLength p = ENNReal.ofReal (dist u v) := by
  classical
  have hparam : ∃ (γ : ℝ → ℍ) (s t : ℝ),
      IsHGeodesicParam γ ∧ s ≤ t ∧ γ s = u ∧ γ t = v := by
    by_cases huv : u = v
    · let L := HalfPlaneLine.vertical u.re
      obtain ⟨γ, hγiso, hγrange⟩ := L.exists_isometric_param
      have huL : u ∈ L.carrier := rfl
      obtain ⟨s, hs⟩ := hγrange.symm ▸ huL
      exact ⟨γ, s, s, ⟨hγiso, hγrange.symm ▸ L.isHLine⟩, le_rfl, hs, hs.trans huv⟩
    · obtain ⟨_a, _b, γ, s, t, _ha, _hb, _hab, hγ, hline, hst, hs, ht, _hrest⟩ :=
        exists_ordered_geodesic_distance_crossRatio u v huv
      exact ⟨γ, s, t, ⟨hγ, hline⟩, hst.le, hs, ht⟩
  obtain ⟨γ, s, t, hγ, hst, hs, ht⟩ := hparam
  obtain ⟨p, hp, hlen⟩ := M.exists_projected_geodesic_c1_piece hγ s t hst
  have hγS (a : I) : γ (s + (t - s) * (a : ℝ)) ∈ S := by
    by_cases hst' : s < t
    · apply hS u hu v hv
      rw [← hs, ← ht, closedHSegment_eq_image_Icc hγ hst']
      refine ⟨s + (t - s) * (a : ℝ), ?_, rfl⟩
      have hlow := mul_nonneg (sub_nonneg.mpr hst) a.property.1
      have hupp := mul_le_of_le_one_right (sub_nonneg.mpr hst) a.property.2
      constructor <;> linarith
    · have he : s = t := le_antisymm hst (le_of_not_gt hst')
      rw [← he, sub_self, zero_mul, add_zero, hs]
      exact hu
  have hp0 : p.curve 0 = M.halfPlaneCover u := by simpa only [Set.Icc.coe_zero, mul_zero, add_zero, hs] using hp 0
  have hp1 : p.curve 1 = M.halfPlaneCover v := by
    have he : s + (t - s) = t := by ring
    simpa only [Set.Icc.coe_one, mul_one, he, ht] using hp 1
  have hd : t - s = dist u v := by
    rw [← hs, ← ht, hγ.1.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
  refine ⟨p.toRectifiable, hp0, hp1, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨γ (s + (t - s) * (a : ℝ)), hγS a, (hp a).symm⟩
  · rw [p.toRectifiable_length, hlen, hd]

/-- All-rectifiable global minimality forbids opposite mirror sides for
the endpoints of the given actual lift. The reflected endpoint remains on
the same target boundary and the convex original closed lift supplies the
strictly shorter competitor; the given path is never replaced in the input. -/
theorem shortest_original_seam_normal_mul_nonneg
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (C A B : Set X) (S : Set ℍ)
    (hpre : M.halfPlaneCover ⁻¹' closure C = S) (hS : HConvex S)
    (L : HalfPlaneLine) (J : X → X)
    (hcover : ∀ w : ℍ, M.halfPlaneCover (L.reflection w) = J (M.halfPlaneCover w))
    (hJC : ∀ x ∈ closure C, J x ∈ closure C) (hJB : ∀ x ∈ B, J x ∈ B)
    (p : RiemannSurfaceRectifiableCurvePiece R)
    (hpC : range p.curve ⊆ closure C) (hpA : p.curve 0 ∈ A) (hpB : p.curve 1 ∈ B)
    (hmin : ∀ q : RiemannSurfaceRectifiableCurvePiece R,
      range q.curve ⊆ closure C → q.curve 0 ∈ A → q.curve 1 ∈ B →
        M.rectifiableCurveLength p ≤ M.rectifiableCurveLength q)
    (f : C(I, ℍ)) (hf : ∀ t : I, M.halfPlaneCover (f t) = p.curve t) :
    0 ≤ L.normalTimeAt (f 0) * L.normalTimeAt (f 1) := by
  by_contra hn
  have hshort := L.reflection_dist_lt_of_normal_mul_neg (f 0) (f 1) (lt_of_not_ge hn)
  have h0 : f 0 ∈ S := by
    rw [← hpre]
    change M.halfPlaneCover (f 0) ∈ closure C
    rw [hf]
    exact hpC (mem_range_self 0)
  have h1 : L.reflection (f 1) ∈ S := by
    rw [← hpre]
    change M.halfPlaneCover (L.reflection (f 1)) ∈ closure C
    rw [hcover, hf]
    exact hJC _ (hpC (mem_range_self 1))
  obtain ⟨q, hq0, hq1, hqC, hqLen⟩ := M.exists_rectifiable_join_in_convex_lift S hS
    (f 0) (L.reflection (f 1)) h0 h1
  have hqClosed : range q.curve ⊆ closure C := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := hqC hx
    change w ∈ M.halfPlaneCover ⁻¹' closure C
    rw [hpre]
    exact hw
  have hqA : q.curve 0 ∈ A := by rw [hq0, hf]; exact hpA
  have hqB : q.curve 1 ∈ B := by rw [hq1, hcover, hf]; exact hJB _ hpB
  have hbound := M.dist_le_rectifiable_length_of_continuous_lift p f hf
  have hcomp := hmin q hqClosed hqA hqB
  rw [hqLen] at hcomp
  have hreal := ENNReal.toReal_mono (by simp) (hbound.trans hcomp)
  rw [ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_ofReal dist_nonneg] at hreal
  exact (not_le_of_gt hshort) hreal

end LowDimensionalTopology.Geometry.Surfaces
