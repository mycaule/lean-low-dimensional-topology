/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FrontierProjectionSeparation

/-! A crossing of two boundary lifts avoids every third boundary, even at the ideal endpoints. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian


local notation "O₁" => HalfPlaneLine.vertical 0
variable {U : Set ℍ} (hu : IsOpen U) (hc : IsPreconnected U) (hO : (O₁).carrier ⊆ frontier U)

theorem vertical_hDisjoint_of_radius_sq_lt {c r : ℝ} (hr : 0 < r)
    (h : r ^ 2 < c ^ 2) : (O₁).HDisjoint (HalfPlaneLine.circle c r hr) := by
  refine ⟨by simp, ?_, ?_⟩
  · have hl : c - r ≠ 0 := by intro he; nlinarith [sub_eq_zero.mp he]
    have hu : c + r ≠ 0 := by intro he; nlinarith [show c = -r by linarith]
    rw [vertical_idealEndpoints, circle_idealEndpoints]
    rw [disjoint_left]
    rintro _ (rfl | hy) hx
    · simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with h' | h'
      · exact hl (Complex.ofReal_injective (by
          simpa only [Complex.ofReal_zero] using (OnePoint.coe_injective h').symm))
      · exact hu (Complex.ofReal_injective (by
          simpa only [Complex.ofReal_zero] using (OnePoint.coe_injective h').symm))
    · obtain rfl := mem_singleton_iff.mp hy
      simp at hx
  · apply disjoint_left.mpr
    intro z hz hz'
    change z.re = 0 at hz
    change ‖(z : ℂ) - (c : ℂ)‖ = r at hz'
    have he := norm_sub_real_sq c z
    rw [hz, hz'] at he
    nlinarith [sq_nonneg z.im]

include hu hc hO in
private theorem exterior_of_supported_circle {c r : ℝ} (hr : 0 < r) (h : r ^ 2 ≤ c ^ 2)
    (hfront : (HalfPlaneLine.circle c r hr).carrier ⊆ frontier U)
    {y : ℍ} (hy : y ∈ closure U) (hy' : y ∉ (HalfPlaneLine.circle c r hr).carrier) :
    r ^ 2 < (y.re - c) ^ 2 + y.im ^ 2 := by
  let p := imaginaryAxisParam 0
  have hp : p ∈ (O₁).carrier := by
    change p.re = 0
    simp [p, ← UpperHalfPlane.coe_re, imaginaryAxisParam_coe]
  have hp' : (HalfPlaneLine.circle c r hr).normalTimeAt p < 0 := by
    rw [HalfPlaneLine.normalTimeAt_circle]
    apply div_neg_of_neg_of_pos _ (by positivity)
    change p.re = 0 at hp
    rw [hp]
    nlinarith [sq_pos_of_pos p.im_pos]
  have hp₀ := (HalfPlaneLine.circle c r hr).normalTimeAt_mul_pos_of_closure hu hc hfront
    (frontier_subset_closure (hO hp)) hy
    (fun h' => hp'.ne ((HalfPlaneLine.normalTimeAt_eq_zero_iff _ _).mpr h')) hy'
  have hneg := neg_of_mul_pos_right hp₀ hp'.le
  rw [HalfPlaneLine.normalTimeAt_circle, div_lt_iff₀ (by positivity)] at hneg
  linarith

private theorem circle_mem_sq {x : ℍ} {c r : ℝ} {hr : 0 < r}
    (hx : x ∈ (HalfPlaneLine.circle c r hr).carrier) :
    (x.re - c) ^ 2 + x.im ^ 2 = r ^ 2 := by
  change ‖(x : ℂ) - (c : ℂ)‖ = r at hx
  rw [← norm_sub_real_sq, hx]

private theorem chord_radius_aux (a r c R : ℝ) (x y : ℍ)
    (hne : x.re ≠ 0) (ha : r ^ 2 ≤ a ^ 2) (h : c ^ 2 ≤ R ^ 2)
    (hx : (x.re - c) ^ 2 + x.im ^ 2 = R ^ 2)
    (hy : (y.re - c) ^ 2 + y.im ^ 2 = R ^ 2)
    (hx' : (x.re - a) ^ 2 + x.im ^ 2 = r ^ 2)
    (hy' : r ^ 2 < (y.re - a) ^ 2 + y.im ^ 2) :
    x.re * (y.re - x.re) < 0 := by
  have h₁ : 0 < (c - a) * (y.re - x.re) := by nlinarith
  have h₂ : (c - a) * x.re < 0 :=
    lt_of_le_of_ne (by nlinarith) (mul_ne_zero (left_ne_zero_of_mul h₁.ne') hne)
  have h₃ := mul_neg_of_neg_of_pos h₂ h₁
  rw [mul_mul_mul_comm, ← sq] at h₃
  exact neg_of_mul_neg_right h₃ (sq_nonneg _)


private theorem circle_sq_le_of_disjoint (c r : ℝ) (hr : 0 < r)
    (hd : Disjoint (O₁).carrier (HalfPlaneLine.circle c r hr).carrier) :
    r ^ 2 ≤ c ^ 2 := by
  by_contra! h
  let z := metricProbe 0 (Real.sqrt (r ^ 2 - c ^ 2)) (Real.sqrt_pos.mpr (sub_pos.mpr h))
  apply disjoint_left.mp hd (show z ∈ (O₁).carrier by rfl)
  change ‖(z : ℂ) - (c : ℂ)‖ = r
  apply (sq_eq_sq₀ (norm_nonneg _) hr.le).mp
  rw [norm_sub_real_sq]
  change (0 - c) ^ 2 + Real.sqrt (r ^ 2 - c ^ 2) ^ 2 = r ^ 2
  rw [Real.sq_sqrt (sub_pos.mpr h).le]
  ring

include hu hc hO in
private theorem strict_frontier_slope
    (A : HalfPlaneLine) (hA : A.carrier ⊆ frontier U)
    (hdA : Disjoint (O₁).carrier A.carrier)
    {x y : ℍ} (hx : x ∈ A.carrier) (hy : y ∈ closure U) (hy' : y ∉ A.carrier) :
    x.re * (y.re - x.re) < 0 ∨
    ∃ a r : ℝ, r ^ 2 ≤ a ^ 2 ∧ (x.re - a) ^ 2 + x.im ^ 2 = r ^ 2 ∧
      r ^ 2 < (y.re - a) ^ 2 + y.im ^ 2 := by
  cases A with
  | vertical a =>
    let p := metricProbe 0 1 zero_lt_one
    have hp : p ∈ (O₁).carrier := by rfl
    have h := (HalfPlaneLine.vertical a).normalTimeAt_mul_pos_of_closure hu hc hA
      (frontier_subset_closure (hO hp)) hy (disjoint_left.mp hdA hp) hy'
    change x.re = a at hx
    rw [HalfPlaneLine.normalTimeAt_vertical, HalfPlaneLine.normalTimeAt_vertical, div_mul_div_comm,
      div_pos_iff_of_pos_right (mul_pos p.im_pos y.im_pos), show p.re = 0 by rfl] at h
    left
    rw [hx]
    nlinarith
  | circle a r hr =>
    have ha := circle_sq_le_of_disjoint a r hr hdA
    exact Or.inr ⟨a,r,ha,circle_mem_sq hx,exterior_of_supported_circle hu hc hO hr ha hA hy hy'⟩

include hu hc hO in
/-- The full line through two different boundary components misses a
third component. Both parallel and intersecting configurations are excluded. -/
theorem vertical_hDisjoint_of_boundary_chord
    (A B L : HalfPlaneLine) (hA : A.carrier ⊆ frontier U) (hB : B.carrier ⊆ frontier U)
    (hdA : Disjoint (O₁).carrier A.carrier) (hdB : Disjoint (O₁).carrier B.carrier)
    (hd : Disjoint A.carrier B.carrier)
    {x y : ℍ} (hx : x ∈ A.carrier) (hy : y ∈ B.carrier)
    (hxL : x ∈ L.carrier) (hyL : y ∈ L.carrier) : (O₁).HDisjoint L := by
  have hx' := frontier_subset_closure (hA hx)
  have hy' := frontier_subset_closure (hB hy)
  have hs := re_mul_pos_of_vertical_support hu hc hO hx' hy'
    (disjoint_right.mp hdA hx) (disjoint_right.mp hdB hy)
  have hxy := strict_frontier_slope hu hc hO A hA hdA hx hy' (disjoint_right.mp hd hy)
  have hyx := strict_frontier_slope hu hc hO B hB hdB hy hx' (disjoint_left.mp hd hx)
  cases L with
  | vertical c =>
    change x.re = c at hxL
    change y.re = c at hyL
    rw [hxL, hyL, sub_self, mul_zero] at hxy hyx
    obtain ⟨a,r,_,hxa,hya⟩ := hxy.resolve_left (lt_irrefl _)
    obtain ⟨b,s,_,hyb,hxb⟩ := hyx.resolve_left (lt_irrefl _)
    linarith
  | circle c R hR =>
    apply vertical_hDisjoint_of_radius_sq_lt hR
    by_contra! he
    have hxR := circle_mem_sq hxL
    have hyR := circle_mem_sq hyL
    have h₁ : x.re * (y.re - x.re) < 0 := by
      rcases hxy with h | ⟨a,r,ha,hxa,hya⟩
      · exact h
      exact chord_radius_aux _ _ _ _ x y (left_ne_zero_of_mul hs.ne') ha he hxR hyR hxa hya
    have h₂ : y.re * (x.re - y.re) < 0 := by
      rcases hyx with h | ⟨b,s,hb,hyb,hxb⟩
      · exact h
      exact chord_radius_aux _ _ _ _ y x (right_ne_zero_of_mul hs.ne') hb he hyR hxR hyb hxb
    have h₃ := mul_pos_of_neg_of_neg h₁ h₂
    rw [mul_mul_mul_comm] at h₃
    nlinarith [pos_of_mul_pos_right h₃ hs.le, sq_nonneg (x.re - y.re)]

end LowDimensionalTopology.Geometry.Hyperbolic
