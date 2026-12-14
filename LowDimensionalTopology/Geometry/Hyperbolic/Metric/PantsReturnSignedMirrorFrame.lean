/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.PantsReturnMirrorFrame

/-! The same actual mirror frame with either choice of its third signed
normal, and the literal ordinary feet at times zero and a. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane InnerProductSpace
namespace LowDimensionalTopology.Geometry.Hyperbolic

variable (n₀ n₁ : ℂ) (t₀ t₁ a : ℝ) (ha : 0 < a)
  (h₀ : ‖n₀‖ ^ 2 - t₀ ^ 2 = 1) (h₁ : ‖n₁‖ ^ 2 - t₁ ^ 2 = 1)
  (hpair : inner ℝ n₁ n₀ - t₁ * t₀ = Real.cosh a)
  (htime : 0 < t₁ - Real.cosh a * t₀)
local notation "V" => pantsReturnMirrorFrame n₀ n₁ t₀ t₁ a ha h₀ h₁ hpair htime

/-- The ordinary first mirror has zero signed coordinate at clock zero. -/
theorem pantsReturnMirrorFrame_first_foot :
    halfPlaneKleinHeight ((V).clock 0) * t₀ - inner ℝ n₀ (halfPlanePointSpatial ((V).clock 0)) = 0 := by
  rw [(V).clock_height, (V).clock_spatial]
  simp only [Real.cosh_zero, Real.sinh_zero, one_mul, zero_mul, add_zero, one_smul, zero_smul]
  have horth := (V).orthogonal
  change (V).point.val.1 * t₀ - inner ℝ (V).point.val.2 n₀ = 0 at horth
  rw [real_inner_comm]
  exact horth

/-- The ordinary second mirror has zero signed coordinate at clock a. -/
theorem pantsReturnMirrorFrame_second_foot :
    halfPlaneKleinHeight ((V).clock a) * t₁ - inner ℝ n₁ (halfPlanePointSpatial ((V).clock a)) = 0 := by
  rw [(V).clock_height, (V).clock_spatial, inner_add_right, inner_smul_right, inner_smul_right]
  have hA : (V).point.val.1 * t₁ - inner ℝ n₁ (V).point.val.2 = Real.sinh a := by
    change ((t₁ - Real.cosh a * t₀) / Real.sinh a) * t₁ -
      inner ℝ n₁ ((Real.sinh a)⁻¹ • (n₁ - Real.cosh a • n₀)) = _
    rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hi : inner ℝ n₁ n₀ = Real.cosh a + t₁ * t₀ := by linarith
    have hn : ‖n₁‖ ^ 2 = 1 + t₁ ^ 2 := by linarith
    rw [hi, hn]
    field_simp [(Real.sinh_pos_iff.mpr ha).ne']
    nlinarith [Real.cosh_sq_sub_sinh_sq a]
  have hi : inner ℝ n₁ n₀ = Real.cosh a + t₁ * t₀ := by linarith
  change (Real.cosh a * (V).point.val.1 + Real.sinh a * t₀) * t₁ -
    (Real.cosh a * inner ℝ n₁ (V).point.val.2 + Real.sinh a * inner ℝ n₁ n₀) = 0
  have hAi : inner ℝ n₁ (V).point.val.2 = (V).point.val.1 * t₁ - Real.sinh a := by linarith
  rw [hi, hAi]
  ring

/-- Changing the third signed normal only changes the profile's sign. -/
theorem pantsReturnMirrorFrame_normal_profile_signed (N : HalfPlaneLine) (b c σ : ℝ)
    (hN₀ : inner ℝ N.incenterNormal n₀ - N.incenterOffset * t₀ = -σ * Real.cosh b)
    (hN₁ : inner ℝ N.incenterNormal n₁ - N.incenterOffset * t₁ = σ * Real.cosh c)
    (x : ℝ) : N.normalTimeAt ((V).clock x) = -σ * pantsReturnProfile a b c x := by
  rw [(V).normalTimeAt_clock]
  have hA : (V).point.val.1 * N.incenterOffset - inner ℝ N.incenterNormal (V).point.val.2 =
      -σ * (Real.cosh c + Real.cosh a * Real.cosh b) / Real.sinh a := by
    change ((t₁ - Real.cosh a * t₀) / Real.sinh a) * N.incenterOffset -
      inner ℝ N.incenterNormal ((Real.sinh a)⁻¹ • (n₁ - Real.cosh a • n₀)) = _
    rw [inner_smul_right, inner_sub_right, inner_smul_right]
    have hi₀ : inner ℝ N.incenterNormal n₀ = N.incenterOffset * t₀ - σ * Real.cosh b := by linarith
    have hi₁ : inner ℝ N.incenterNormal n₁ = N.incenterOffset * t₁ + σ * Real.cosh c := by linarith
    rw [hi₀, hi₁]
    field_simp [(Real.sinh_pos_iff.mpr ha).ne']
    ring
  have hB : (V).offset * N.incenterOffset - inner ℝ N.incenterNormal (V).normal = σ * Real.cosh b := by
    change t₀ * N.incenterOffset - inner ℝ N.incenterNormal n₀ = _
    nlinarith
  rw [hA, hB, pantsReturnProfile_eq_cosh_sinh ha]
  ring

/-- The exact return distance is independent of the third normal sign. -/
theorem pantsReturnMirrorFrame_cosh_dist_signed (N : HalfPlaneLine) (b c σ : ℝ)
    (hσ : σ ^ 2 = 1)
    (hN₀ : inner ℝ N.incenterNormal n₀ - N.incenterOffset * t₀ = -σ * Real.cosh b)
    (hN₁ : inner ℝ N.incenterNormal n₁ - N.incenterOffset * t₁ = σ * Real.cosh c)
    (x y : ℝ) : Real.cosh (dist ((V).clock x) (N.reflection ((V).clock y))) =
      Real.cosh (x - y) + 2 * pantsReturnProfile a b c x * pantsReturnProfile a b c y := by
  have he := Fuchsian.triangleArea_reflection_cosh N ((V).clock x) ((V).clock y)
  rw [pantsReturnMirrorFrame_normal_profile_signed n₀ n₁ t₀ t₁ a ha h₀ h₁ hpair htime N b c σ hN₀ hN₁,
    pantsReturnMirrorFrame_normal_profile_signed n₀ n₁ t₀ t₁ a ha h₀ h₁ hpair htime N b c σ hN₀ hN₁,
    (V).clock_isometry.dist_eq, Real.dist_eq, Real.cosh_abs] at he
  have hprod : 2 * (-σ * pantsReturnProfile a b c x) * (-σ * pantsReturnProfile a b c y) =
      2 * pantsReturnProfile a b c x * pantsReturnProfile a b c y := by
    calc
      _ = σ ^ 2 * (2 * pantsReturnProfile a b c x * pantsReturnProfile a b c y) := by ring
      _ = _ := by rw [hσ, one_mul]
  rw [hprod] at he
  linarith

end LowDimensionalTopology.Geometry.Hyperbolic
