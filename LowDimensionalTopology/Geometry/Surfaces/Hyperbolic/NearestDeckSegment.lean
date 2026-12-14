module

public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.LocalExtension
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.IsometryClassification

/-! A nearest nontrivial deck displacement has an embedded open-period segment.
The geometric argument uses only actual hyperbolic distances and a fixed-point-free
isometry; no classification of the quotient surface is required. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

private theorem geodesic_comp_real_isometry
    {γ : ℝ → ℍ} (hγ : IsHGeodesicParam γ) (θ : ℝ → ℝ)
    (hθ : Isometry θ) (hsur : Function.Surjective θ) :
    IsHGeodesicParam (γ ∘ θ) := by
  refine ⟨hγ.1.comp hθ, ?_⟩
  have hr : range (γ ∘ θ) = range γ := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact mem_range_self _
    · rintro ⟨t, rfl⟩
      obtain ⟨u, rfl⟩ := hsur t
      exact mem_range_self _
  exact hr ▸ hγ.2

private theorem geodesic_isometry_comp
    {γ : ℝ → ℍ} (hγ : IsHGeodesicParam γ) {f : ℍ → ℍ}
    (hf : Isometry f) : IsHGeodesicParam (f ∘ γ) := by
  obtain ⟨L, hL⟩ := exists_halfPlaneLine_of_isHLine hγ.2
  obtain ⟨N, hN⟩ := Hyperbolic.Isometry.halfPlane_image_hLine hf L
  refine ⟨hf.comp hγ.1, ?_⟩
  have hr : range (f ∘ γ) = N.carrier := by
    rw [range_comp, ← hL, hN]
  exact hr.symm ▸ N.isHLine

/-- A positive point on a unit-speed ray and equality in the triangle
inequality uniquely determine the further endpoint on that same ray. -/
theorem geodesic_endpoint_eq_of_triangle_equality
    {γ : ℝ → ℍ} (hγ : IsHGeodesicParam γ) {T t : ℝ}
    (ht : 0 < t) (htT : t ≤ T) (w : ℍ)
    (hw : dist (γ 0) w = T)
    (heq : dist (γ 0) (γ t) + dist (γ t) w = T) : w = γ T := by
  have hT : 0 < T := ht.trans_le htT
  have hne : γ 0 ≠ w := by
    intro he
    rw [← he, dist_self] at hw
    linarith
  obtain ⟨δ, hδ, a, b, hab, ha, hb, u, hu, hδu⟩ :=
    mem_closedHSegment_of_dist_triangle_eq hne (heq.trans hw.symm)
  have hba : b - a = T := by
    have hd := hδ.1.dist_eq a b
    rw [ha, hb, hw, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab)] at hd
    linarith
  have hua : u - a = t := by
    have hd := hδ.1.dist_eq a u
    rw [ha, hδu, hγ.1.dist_eq, Real.dist_eq, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr hu.1),
      abs_of_nonpos (by linarith : 0 - t ≤ 0)] at hd
    linarith
  let θ : ℝ → ℝ := fun v => a + v
  have hθ : Isometry θ := Isometry.of_dist_eq (by
    intro v v'
    simp only [θ, Real.dist_eq, add_sub_add_left_eq_sub])
  have hsur : Function.Surjective θ := fun v => ⟨v - a, by dsimp only [θ]; ring⟩
  have hδ' := geodesic_comp_real_isometry hδ θ hθ hsur
  have hagree : γ = δ ∘ θ := hγ.eq_of_eq_two_times hδ' ht.ne
    (by simpa only [Function.comp_apply, θ, add_zero] using ha.symm)
    (by simpa only [Function.comp_apply, θ, show a + t = u by linarith] using hδu.symm)
  calc
    w = δ b := hb.symm
    _ = δ (θ T) := congrArg δ (by dsimp only [θ]; linarith)
    _ = γ T := (congrFun hagree T).symm

/-- If both endpoint displacements are at least the segment length, a
fixed-point-free isometry cannot identify two distinct half-open segment
points. These are exactly the two bounds supplied by a nearest deck orbit. -/
theorem nearest_deck_segment_no_identification
    {γ : ℝ → ℍ} (hγ : IsHGeodesicParam γ) {T : ℝ}
    (h : ℍ ≃ᵢ ℍ) (hfree : ∀ x : ℍ, h x ≠ x)
    (hmin₀ : T ≤ dist (γ 0) (h (γ 0)))
    (hminT : T ≤ dist (γ T) (h (γ T)))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t < T)
    (he : h (γ s) = γ t) : False := by
  have hsT : s < T := hst.trans ht
  have ht₀ : 0 < t := hs.trans_lt hst
  have hd₀ : dist (γ 0) (h (γ 0)) ≤ s + t := by
    have hd := dist_triangle (γ 0) (γ t) (h (γ 0))
    have hdt : dist (γ t) (h (γ 0)) = s := by
      rw [← he, h.isometry.dist_eq, hγ.1.dist_eq, Real.dist_eq,
        sub_zero, abs_of_nonneg hs]
    rw [hdt, hγ.1.dist_eq, Real.dist_eq,
      abs_of_nonpos (by linarith : 0 - t ≤ 0)] at hd
    linarith
  have hdT : dist (γ T) (h (γ T)) ≤ 2 * T - s - t := by
    have hd := dist_triangle (γ T) (γ t) (h (γ T))
    have hdt : dist (γ t) (h (γ T)) = T - s := by
      rw [← he, h.isometry.dist_eq, hγ.1.dist_eq, Real.dist_eq,
        abs_of_neg (sub_neg.mpr hsT)]
      ring
    rw [hdt, hγ.1.dist_eq, Real.dist_eq,
      abs_of_pos (sub_pos.mpr ht)] at hd
    linarith
  have hsum : s + t = T := by linarith
  have hspos : 0 < s := by
    by_contra hnot
    have hs0 : s = 0 := le_antisymm (le_of_not_gt hnot) hs
    subst s
    linarith
  have hd₀eq : dist (γ 0) (h (γ 0)) = T := by linarith
  have hreverse : h (γ 0) = γ T := by
    apply geodesic_endpoint_eq_of_triangle_equality hγ ht₀ ht.le _ hd₀eq
    rw [hγ.1.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith : 0 - t ≤ 0),
      ← he, h.isometry.dist_eq, hγ.1.dist_eq, Real.dist_eq,
      sub_zero, abs_of_nonneg hs]
    linarith
  let θ : ℝ → ℝ := fun u => T - u
  have hθ : Isometry θ := Isometry.of_dist_eq (by
    intro u v
    simp only [θ, Real.dist_eq]
    rw [show T - u - (T - v) = -(u - v) by ring, abs_neg])
  have hsur : Function.Surjective θ := fun u => ⟨T - u, by dsimp only [θ]; ring⟩
  have hδ := geodesic_isometry_comp
    (geodesic_comp_real_isometry hγ θ hθ hsur) h.isometry
  have hagree : γ = h ∘ γ ∘ θ := hγ.eq_of_eq_two_times hδ
    (show T ≠ t by linarith)
    (by simpa only [Function.comp_apply, θ, sub_self] using hreverse.symm)
    (by simpa only [Function.comp_apply, θ, show T - t = s by linarith] using he.symm)
  apply hfree (γ (T / 2))
  simpa only [Function.comp_apply, θ, show T - T / 2 = T / 2 by ring]
    using (congrFun hagree (T / 2)).symm

end LowDimensionalTopology.Geometry.Surfaces
