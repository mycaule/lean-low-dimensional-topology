/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.HalfPlaneLorentzReflections
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! Actual half-plane points and complete unit clocks from normalized Lorentz
frames, retaining the literal signed mirror normals. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane InnerProductSpace
namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- The future unit Lorentz sheet in the same complex spatial coordinates
used by the actual half-plane mirror normals. -/
abbrev HalfPlaneLorentzPoint : Type := {v : ℝ × ℂ // 0 < v.1 ∧ v.1 ^ 2 - ‖v.2‖ ^ 2 = 1}

theorem HalfPlaneLorentzPoint.den_pos (v : HalfPlaneLorentzPoint) :
    0 < v.val.1 - v.val.2.re := by
  have hunit := v.property.2
  rw [Complex.sq_norm, Complex.normSq_apply] at hunit
  nlinarith [v.property.1, sq_nonneg v.val.2.im]

/-- The actual inverse Lorentz coordinates, with its genuine positive height. -/
def HalfPlaneLorentzPoint.toHalfPlane (v : HalfPlaneLorentzPoint) : ℍ :=
  ⟨⟨-v.val.2.im / (v.val.1 - v.val.2.re), 1 / (v.val.1 - v.val.2.re)⟩,
    one_div_pos.mpr (HalfPlaneLorentzPoint.den_pos v)⟩

theorem HalfPlaneLorentzPoint.height (v : HalfPlaneLorentzPoint) :
    halfPlaneKleinHeight v.toHalfPlane = v.val.1 := by
  have hunit := v.property.2
  have hd := HalfPlaneLorentzPoint.den_pos v
  rw [Complex.sq_norm, Complex.normSq_apply] at hunit
  change ((-v.val.2.im / (v.val.1 - v.val.2.re)) ^ 2 +
    (1 / (v.val.1 - v.val.2.re)) ^ 2 + 1) /
      (2 * (1 / (v.val.1 - v.val.2.re))) = v.val.1
  apply (div_eq_iff (by positivity : 2 * (1 / (v.val.1 - v.val.2.re)) ≠ 0)).mpr
  field_simp [(HalfPlaneLorentzPoint.den_pos v).ne']
  nlinarith

theorem HalfPlaneLorentzPoint.spatial (v : HalfPlaneLorentzPoint) :
    halfPlanePointSpatial v.toHalfPlane = v.val.2 := by
  have hunit := v.property.2
  have hd := HalfPlaneLorentzPoint.den_pos v
  rw [Complex.sq_norm, Complex.normSq_apply] at hunit
  rw [halfPlanePointSpatial_explicit]
  apply Complex.ext
  · change (((-v.val.2.im / (v.val.1 - v.val.2.re)) ^ 2 +
      (1 / (v.val.1 - v.val.2.re)) ^ 2 - 1) /
        (2 * (1 / (v.val.1 - v.val.2.re)))) = v.val.2.re
    apply (div_eq_iff (by positivity : 2 * (1 / (v.val.1 - v.val.2.re)) ≠ 0)).mpr
    field_simp [(HalfPlaneLorentzPoint.den_pos v).ne']
    nlinarith
  · change -(-v.val.2.im / (v.val.1 - v.val.2.re)) / (1 / (v.val.1 - v.val.2.re)) = v.val.2.im
    field_simp [(HalfPlaneLorentzPoint.den_pos v).ne']

/-- A literal Lorentz frame: one future unit point and a unit spacelike
normal perpendicular to it. -/
structure HalfPlaneLorentzFrame where
  point : HalfPlaneLorentzPoint
  normal : ℂ
  offset : ℝ
  unit : ‖normal‖ ^ 2 - offset ^ 2 = 1
  orthogonal : point.val.1 * offset - inner ℝ point.val.2 normal = 0

namespace HalfPlaneLorentzFrame

private theorem offset_lt_time (v : HalfPlaneLorentzFrame) : |v.offset| < v.point.val.1 := by
  have hcs := real_inner_mul_inner_self_le v.point.val.2 v.normal
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcs
  have ho : inner ℝ v.point.val.2 v.normal = v.point.val.1 * v.offset := by
    linarith [v.orthogonal]
  rw [ho] at hcs
  have hpu := v.point.property.2
  have hnu := v.unit
  have hsq : v.offset ^ 2 < v.point.val.1 ^ 2 := by nlinarith
  exact (sq_lt_sq₀ (abs_nonneg _) v.point.property.1.le).mp (by simpa only [sq_abs] using hsq)

/-- The literal future unit point at signed arclength x in the actual frame. -/
def pointAt (v : HalfPlaneLorentzFrame) (x : ℝ) : HalfPlaneLorentzPoint :=
  ⟨(Real.cosh x * v.point.val.1 + Real.sinh x * v.offset,
    Real.cosh x • v.point.val.2 + Real.sinh x • v.normal), by
    constructor
    · have h0 := v.offset_lt_time
      have hc := Real.cosh_pos x
      have hs : |Real.sinh x| ≤ Real.cosh x := by
        have he := Real.cosh_sq_sub_sinh_sq x
        nlinarith [sq_abs (Real.sinh x), abs_nonneg (Real.sinh x)]
      have hprod := neg_abs_le (Real.sinh x * v.offset)
      rw [abs_mul] at hprod
      have hmul := mul_le_mul_of_nonneg_left hs (abs_nonneg v.offset)
      have hpos := mul_pos hc (sub_pos.mpr h0)
      nlinarith
    · rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, inner_smul_right]
      have hpu := v.point.property.2
      have hnu := v.unit
      have ho : inner ℝ v.point.val.2 v.normal = v.point.val.1 * v.offset := by
        linarith [v.orthogonal]
      rw [ho]
      nlinarith [Real.cosh_sq_sub_sinh_sq x]⟩

/-- A complete actual signed clock in the given Lorentz frame. -/
def clock (v : HalfPlaneLorentzFrame) (x : ℝ) : ℍ := (v.pointAt x).toHalfPlane

theorem clock_height (v : HalfPlaneLorentzFrame) (x : ℝ) :
    halfPlaneKleinHeight (v.clock x) = Real.cosh x * v.point.val.1 + Real.sinh x * v.offset :=
  (v.pointAt x).height

theorem clock_spatial (v : HalfPlaneLorentzFrame) (x : ℝ) :
    halfPlanePointSpatial (v.clock x) = Real.cosh x • v.point.val.2 + Real.sinh x • v.normal :=
  (v.pointAt x).spatial

theorem normalTimeAt_clock (v : HalfPlaneLorentzFrame) (N : HalfPlaneLine) (x : ℝ) :
    N.normalTimeAt (v.clock x) =
      Real.cosh x * (v.point.val.1 * N.incenterOffset - inner ℝ N.incenterNormal v.point.val.2) +
      Real.sinh x * (v.offset * N.incenterOffset - inner ℝ N.incenterNormal v.normal) := by
  rw [HalfPlaneLine.normalTimeAt, v.clock_height, v.clock_spatial, inner_add_right,
    inner_smul_right, inner_smul_right]
  ring

theorem clock_isometry (v : HalfPlaneLorentzFrame) : Isometry v.clock := by
  apply Isometry.of_dist_eq
  intro x y
  rw [Real.dist_eq]
  apply Real.cosh_strictMonoOn.injOn dist_nonneg (abs_nonneg _)
  rw [Real.cosh_abs, ← halfPlanePoint_cosh_distance, v.clock_height, v.clock_height,
    v.clock_spatial, v.clock_spatial, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    Real.cosh_sub]
  have hpu := v.point.property.2
  have hnu := v.unit
  have ho : inner ℝ v.point.val.2 v.normal = v.point.val.1 * v.offset := by
    linarith [v.orthogonal]
  have ho' : inner ℝ v.normal v.point.val.2 = v.point.val.1 * v.offset :=
    (real_inner_comm _ _).trans ho
  have hpn : ‖v.point.val.2‖ ^ 2 = v.point.val.1 ^ 2 - 1 := by linarith
  have hnn : ‖v.normal‖ ^ 2 = 1 + v.offset ^ 2 := by linarith
  rw [ho, ho', hpn, hnn]
  ring

end HalfPlaneLorentzFrame
end LowDimensionalTopology.Geometry.Hyperbolic
