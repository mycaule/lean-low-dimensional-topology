/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.CanonicalBandProjectionWidth
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalNielsenClips
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.HalfPlaneLorentzReflections

/-! Distinct supporting lifts of a pants boundary have disjoint projections to any third supporting lift. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian


local notation "O₁" => HalfPlaneLine.vertical 0

variable {U : Set ℍ} (hu : IsOpen U) (hc : IsPreconnected U)

include hu hc in
/-- Any two points of the closure off a complete supporting geodesic
are strictly on the same side, even when both lie in the frontier. -/
theorem HalfPlaneLine.normalTimeAt_mul_pos_of_closure (A : HalfPlaneLine)
    (hA : A.carrier ⊆ frontier U) {x y : ℍ} (hx : x ∈ closure U) (hy : y ∈ closure U)
    (hxA : x ∉ A.carrier) (hyA : y ∉ A.carrier) :
    0 < A.normalTimeAt x * A.normalTimeAt y := by
  obtain ⟨p, hp⟩ := (closure_nonempty_iff.mp ⟨x, hx⟩)
  have h := mul_pos (A.normalTimeAt_mul_pos_of_frontier hu hc hA hp hx hxA)
    (A.normalTimeAt_mul_pos_of_frontier hu hc hA hp hy hyA)
  rw [mul_mul_mul_comm, ← sq] at h
  exact pos_of_mul_pos_right h (sq_nonneg _)

include hu hc in
theorem re_mul_pos_of_vertical_support
    (hO : (O₁).carrier ⊆ frontier U) {x y : ℍ} (hx : x ∈ closure U) (hy : y ∈ closure U)
    (hxO : x ∉ (O₁).carrier) (hyO : y ∉ (O₁).carrier) : 0 < x.re * y.re := by
  have h := (O₁).normalTimeAt_mul_pos_of_closure hu hc hO hx hy hxO hyO
  rw [HalfPlaneLine.normalTimeAt_vertical, HalfPlaneLine.normalTimeAt_vertical, zero_sub, zero_sub,
    div_mul_div_comm, neg_mul_neg, div_pos_iff_of_pos_right (mul_pos x.im_pos y.im_pos)] at h
  exact h

private theorem normal_affine_on_fixed_radius
    (L : HalfPlaneLine) (x y p : ℍ) (hp : p.re = 0) (hx : x ∈ L.carrier)
    (hxy : ‖(x : ℂ)‖ = ‖(y : ℂ)‖) (hxp : ‖(x : ℂ)‖ = ‖(p : ℂ)‖) :
    L.normalTimeAt y * y.im * x.re = L.normalTimeAt p * p.im * (x.re - y.re) := by
  have he (z w : ℍ) (h : ‖(z : ℂ)‖ = ‖(w : ℂ)‖) :
      z.re ^ 2 + z.im ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    have hh := congrArg (· ^ 2) h
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] at hh
    simpa only [Complex.normSq_apply, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im, pow_two] using hh
  have hz := (L.normalTimeAt_eq_zero_iff _).mpr hx
  cases L with
  | vertical a =>
    simp only [HalfPlaneLine.normalTimeAt_vertical, hp] at hz ⊢
    field_simp at hz ⊢
    rw [mul_zero] at hz
    rw [sub_eq_zero.mp hz]
    ring
  | circle c r hr =>
    have hy := he x y hxy
    have hp' := he x p hxp
    rw [hp] at hp'
    simp only [HalfPlaneLine.normalTimeAt_circle, hp] at hz ⊢
    field_simp at hz ⊢
    linear_combination (y.re - x.re) * hp' + x.re * hy + y.re * hz

private theorem radius_slope_sign {x y m n : ℝ} (hx : x ≠ 0)
    (hmn : 0 < m * n) (he : m * x = n * (x - y)) : 0 < x * (x - y) := by
  have he' : m * n * x ^ 2 = n ^ 2 * (x * (x - y)) := by linear_combination n * x * he
  have h := mul_pos hmn (sq_pos_of_ne_zero hx)
  rw [he'] at h
  exact pos_of_mul_pos_right h (sq_nonneg n)

include hu hc in
private theorem re_strict_radius (hO : (O₁).carrier ⊆ frontier U)
    (A : HalfPlaneLine) (hA : A.carrier ⊆ frontier U)
    (hd : Disjoint (O₁).carrier A.carrier)
    {x y : ℍ} (hx : x ∈ A.carrier) (hy : y ∈ closure U) (hyA : y ∉ A.carrier)
    (hxy : ‖(x : ℂ)‖ = ‖(y : ℂ)‖) : 0 < x.re * (x.re - y.re) := by
  let p := imaginaryAxisParam (verticalAxisProjectionCoordinate x)
  have hp : p ∈ (O₁).carrier := by
    change p.re = 0
    simp [p, ← UpperHalfPlane.coe_re, imaginaryAxisParam_coe]
  have hxp : ‖(x : ℂ)‖ = ‖(p : ℂ)‖ := by
    simp only [p, imaginaryAxisParam_coe, Complex.norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Complex.norm_I, mul_one,
      verticalAxisProjectionCoordinate, Real.exp_log (norm_coe_halfPlane_pos x)]
  have hpos := A.normalTimeAt_mul_pos_of_closure hu hc hA hy (frontier_subset_closure (hO hp))
    hyA (disjoint_left.mp hd hp)
  exact radius_slope_sign (show x.re ≠ 0 from fun h => disjoint_left.mp hd h hx)
    (show 0 < A.normalTimeAt y * y.im * (A.normalTimeAt p * p.im) by
      rw [mul_mul_mul_comm]
      exact mul_pos hpos (mul_pos y.im_pos p.im_pos))
    (normal_affine_on_fixed_radius A x y p hp hx hxy hxp)

include hu hc in
/-- No radius about the base endpoint of a vertical boundary can hit
two different boundary lifts on the same side. -/
theorem frontier_projection_ne (hO : (O₁).carrier ⊆ frontier U)
    (A B : HalfPlaneLine) (hA : A.carrier ⊆ frontier U) (hB : B.carrier ⊆ frontier U)
    (hdA : Disjoint (O₁).carrier A.carrier) (hdB : Disjoint (O₁).carrier B.carrier)
    (hd : Disjoint A.carrier B.carrier) {x y : ℍ} (hx : x ∈ A.carrier) (hy : y ∈ B.carrier) :
    verticalAxisProjectionCoordinate x ≠ verticalAxisProjectionCoordinate y := by
  intro h
  have hxy : ‖(x : ℂ)‖ = ‖(y : ℂ)‖ :=
    Real.log_injOn_pos (norm_coe_halfPlane_pos x) (norm_coe_halfPlane_pos y) h
  have hx' := frontier_subset_closure (hA hx)
  have hy' := frontier_subset_closure (hB hy)
  have hx₁ := re_strict_radius hu hc hO A hA hdA hx hy' (disjoint_right.mp hd hy) hxy
  have hy₁ := re_strict_radius hu hc hO B hB hdB hy hx' (disjoint_left.mp hd hx) hxy.symm
  have hs := re_mul_pos_of_vertical_support hu hc hO hx' hy'
    (disjoint_right.mp hdA hx) (disjoint_right.mp hdB hy)
  have hmul := mul_pos hx₁ hy₁
  rw [mul_mul_mul_comm] at hmul
  nlinarith [pos_of_mul_pos_right hmul hs.le, sq_nonneg (x.re - y.re)]

end LowDimensionalTopology.Geometry.Hyperbolic
