/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.PantsReturnCoefficient
public import LowDimensionalTopology.Geometry.Fuchsian.TriangleGroup.DiscreteTriangleArea
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.HalfPlaneLorentzReflections

/-! Exact signed returning-cuff clocks, based at an ordinary seam foot. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Hyperbolic

private theorem kleinHeight_imaginary_clock (x : ℝ) :
    halfPlaneKleinHeight (imaginaryAxisParam x) = Real.cosh x := by
  change (0 ^ 2 + (Real.exp x) ^ 2 + 1) / (2 * Real.exp x) = _
  rw [Real.cosh_eq, Real.exp_neg]
  field_simp
  ring

private theorem spatial_imaginary_clock (x : ℝ) :
    halfPlanePointSpatial (imaginaryAxisParam x) = (Real.sinh x : ℂ) := by
  rw [halfPlanePointSpatial_explicit]
  apply Complex.ext
  · change (0 ^ 2 + (Real.exp x) ^ 2 - 1) / (2 * Real.exp x) = Real.sinh x
    rw [Real.sinh_eq, Real.exp_neg]
    field_simp
    ring
  · change -0 / Real.exp x = 0
    simp

/-- Every genuine mirror normal has its exact signed cosh/sinh profile along
the unchanged unit-speed vertical clock. -/
theorem HalfPlaneLine.normalTimeAt_imaginary_clock (N : HalfPlaneLine) (x : ℝ) :
    N.normalTimeAt (imaginaryAxisParam x) =
      Real.cosh x * N.incenterOffset - Real.sinh x * N.incenterNormal.re := by
  rw [HalfPlaneLine.normalTimeAt, kleinHeight_imaginary_clock, spatial_imaginary_clock,
    LowDimensionalTopology.Geometry.Euclidean.complex_real_inner_coordinates]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero]
  ring

/-- The positive exponential form equals the signed Lorentz profile. -/
theorem pantsReturnProfile_eq_cosh_sinh {a : ℝ} (ha : 0 < a) (b c x : ℝ) :
    pantsReturnProfile a b c x =
      ((Real.cosh c + Real.cosh a * Real.cosh b) / Real.sinh a) * Real.cosh x -
        Real.cosh b * Real.sinh x := by
  unfold pantsReturnProfile pantsReturnWeight
  field_simp [(Real.sinh_pos_iff.mpr ha).ne']
  rw [Real.cosh_eq a, Real.sinh_eq a, Real.cosh_eq x, Real.sinh_eq x]
  ring

private theorem normalPairing_unit_circle (N : HalfPlaneLine) :
    (HalfPlaneLine.circle 0 1 zero_lt_one).normalPairing N = N.incenterNormal.re := by
  simp [HalfPlaneLine.normalPairing, HalfPlaneLine.incenterNormal, HalfPlaneLine.incenterOffset]

private theorem normalPairing_exp_circle (N : HalfPlaneLine) (a : ℝ) :
    (HalfPlaneLine.circle 0 (Real.exp a) (Real.exp_pos a)).normalPairing N =
      Real.cosh a * N.incenterNormal.re - Real.sinh a * N.incenterOffset := by
  change inner ℝ (⟨(1 - 0 ^ 2 + (Real.exp a) ^ 2) / (2 * Real.exp a),
      0 / Real.exp a⟩ : ℂ) N.incenterNormal -
      (-(1 + 0 ^ 2 - (Real.exp a) ^ 2) / (2 * Real.exp a)) * N.incenterOffset = _
  rw [LowDimensionalTopology.Geometry.Euclidean.complex_real_inner_coordinates]
  rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
  field_simp
  ring

/-- The actual signed mirror pairings determine its returning-cuff profile
without replacing its line, its reflection, or either signed clock. -/
theorem HalfPlaneLine.normalTimeAt_eq_neg_pantsReturnProfile
    (N : HalfPlaneLine) {a b c : ℝ} (ha : 0 < a)
    (h₀ : (HalfPlaneLine.circle 0 1 zero_lt_one).normalPairing N = -Real.cosh b)
    (h₁ : (HalfPlaneLine.circle 0 (Real.exp a) (Real.exp_pos a)).normalPairing N = Real.cosh c)
    (x : ℝ) : N.normalTimeAt (imaginaryAxisParam x) = -pantsReturnProfile a b c x := by
  rw [normalPairing_unit_circle] at h₀
  rw [normalPairing_exp_circle, h₀] at h₁
  have hoff : N.incenterOffset = -(Real.cosh c + Real.cosh a * Real.cosh b) / Real.sinh a := by
    apply (eq_div_iff (Real.sinh_pos_iff.mpr ha).ne').mpr
    nlinarith
  rw [N.normalTimeAt_imaginary_clock, h₀, hoff, pantsReturnProfile_eq_cosh_sinh ha]
  ring

/-- The precise returning distance law at the original ordinary seam foot.
The second clock is the actual reflection of the first in the third mirror. -/
theorem cosh_dist_pantsReturn_reflection
    (N : HalfPlaneLine) {a b c : ℝ} (ha : 0 < a)
    (h₀ : (HalfPlaneLine.circle 0 1 zero_lt_one).normalPairing N = -Real.cosh b)
    (h₁ : (HalfPlaneLine.circle 0 (Real.exp a) (Real.exp_pos a)).normalPairing N = Real.cosh c)
    (x y : ℝ) :
    Real.cosh (dist (imaginaryAxisParam x) (N.reflection (imaginaryAxisParam y))) =
      Real.cosh (x - y) + 2 * pantsReturnProfile a b c x * pantsReturnProfile a b c y := by
  have he := Fuchsian.triangleArea_reflection_cosh N (imaginaryAxisParam x) (imaginaryAxisParam y)
  rw [N.normalTimeAt_eq_neg_pantsReturnProfile ha h₀ h₁ x,
    N.normalTimeAt_eq_neg_pantsReturnProfile ha h₀ h₁ y,
    imaginaryAxisParam_isometry.dist_eq, Real.dist_eq, Real.cosh_abs] at he
  nlinarith

end LowDimensionalTopology.Geometry.Hyperbolic
