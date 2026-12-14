/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.CommonOrthogonals
public import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! Genuine unit-speed clocks on concentric boundary lines, based at their
common perpendicular and oriented in the same direction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- The same left-to-right unit clock on a genuine semicircle, based at its
intersection with the positive imaginary axis. -/
def semicircleSeamClock (r : ℝ) (hr : 0 < r) (x : ℝ) : ℍ :=
  ⟨⟨r * Real.sinh x / Real.cosh x, r / Real.cosh x⟩, div_pos hr (Real.cosh_pos x)⟩

theorem semicircleSeamClock_re (r : ℝ) (hr : 0 < r) (x : ℝ) :
    (semicircleSeamClock r hr x).re = r * Real.sinh x / Real.cosh x := rfl

theorem semicircleSeamClock_im (r : ℝ) (hr : 0 < r) (x : ℝ) :
    (semicircleSeamClock r hr x).im = r / Real.cosh x := rfl

private theorem semicircleSeamClock_norm_sq (r : ℝ) (hr : 0 < r) (x : ℝ) :
    (semicircleSeamClock r hr x).re ^ 2 + (semicircleSeamClock r hr x).im ^ 2 = r ^ 2 := by
  rw [semicircleSeamClock_re, semicircleSeamClock_im]
  field_simp [(Real.cosh_pos x).ne']
  nlinarith [Real.cosh_sq_sub_sinh_sq x]

/-- The foot is the actual imaginary-axis point of height r. -/
theorem semicircleSeamClock_zero (r : ℝ) (hr : 0 < r) :
    semicircleSeamClock r hr 0 = UpperHalfPlane.mk ⟨0, r⟩ hr := by
  apply UpperHalfPlane.ext_re_im <;> simp [semicircleSeamClock]

/-- The exact signed distance law for the two actual concentric clocks. -/
theorem cosh_dist_semicircleSeamClocks (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (x y : ℝ) :
    Real.cosh (dist (semicircleSeamClock r hr x) (semicircleSeamClock s hs y)) =
      Real.cosh (x - y) +
        (Real.cosh (dist (semicircleSeamClock r hr 0) (semicircleSeamClock s hs 0)) - 1) *
          Real.cosh x * Real.cosh y := by
  have hx := semicircleSeamClock_norm_sq r hr x
  have hy := semicircleSeamClock_norm_sq s hs y
  have hnum :
      ((semicircleSeamClock r hr x).re - (semicircleSeamClock s hs y).re) ^ 2 +
        (semicircleSeamClock r hr x).im ^ 2 + (semicircleSeamClock s hs y).im ^ 2 =
      r ^ 2 + s ^ 2 - 2 * (r * Real.sinh x / Real.cosh x) * (s * Real.sinh y / Real.cosh y) := by
    rw [← semicircleSeamClock_re r hr x, ← semicircleSeamClock_re s hs y]
    nlinarith
  rw [UpperHalfPlane.cosh_dist', hnum, UpperHalfPlane.cosh_dist', semicircleSeamClock_im,
    semicircleSeamClock_im, semicircleSeamClock_re, semicircleSeamClock_re,
    semicircleSeamClock_im, semicircleSeamClock_im, Real.cosh_sub]
  simp only [Real.sinh_zero, Real.cosh_zero, mul_zero, div_one, sub_self]
  field_simp [hr.ne', hs.ne', (Real.cosh_pos x).ne', (Real.cosh_pos y).ne']
  ring

/-- The clocks measure signed hyperbolic arclength exactly. -/
theorem semicircleSeamClock_isometry (r : ℝ) (hr : 0 < r) : Isometry (semicircleSeamClock r hr) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [Real.dist_eq]
  apply Real.cosh_strictMonoOn.injOn dist_nonneg (abs_nonneg _)
  simpa only [dist_self, Real.cosh_zero, sub_self, zero_mul, add_zero, Real.cosh_abs] using
    cosh_dist_semicircleSeamClocks r r hr hr x y

/-- Every point on the entire original semicircle occurs in this clock. -/
theorem semicircleSeamClock_range (r : ℝ) (hr : 0 < r) :
    range (semicircleSeamClock r hr) = (HalfPlaneLine.circle 0 r hr).carrier := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    apply norm_sub_real_eq_of_sq hr
    simpa only [sub_zero] using semicircleSeamClock_norm_sq r hr x
  · intro hz
    have hrad := norm_sub_real_eq_radius_sq hz
    simp only [sub_zero] at hrad
    let t := Real.arsinh (z.re / z.im)
    have hsin : Real.sinh t = z.re / z.im := Real.sinh_arsinh _
    have hsq : Real.cosh t ^ 2 = (r / z.im) ^ 2 := by
      have hc := Real.cosh_sq_sub_sinh_sq t
      rw [hsin] at hc
      apply (mul_right_cancel₀ (pow_ne_zero 2 z.im_ne_zero))
      field_simp [z.im_ne_zero] at hc ⊢
      nlinarith
    have hcos : Real.cosh t = r / z.im := by
      nlinarith [Real.cosh_pos t, div_pos hr z.im_pos]
    refine ⟨t, ?_⟩
    apply UpperHalfPlane.ext_re_im
    · rw [semicircleSeamClock_re, hsin, hcos]
      field_simp [z.im_ne_zero, hr.ne']
    · rw [semicircleSeamClock_im, hcos]
      field_simp [z.im_ne_zero, hr.ne']

theorem semicircleSeamClock_isHGeodesicParam (r : ℝ) (hr : 0 < r) :
    IsHGeodesicParam (semicircleSeamClock r hr) :=
  ⟨semicircleSeamClock_isometry r hr,
    (semicircleSeamClock_range r hr).symm ▸ (HalfPlaneLine.circle 0 r hr).isHLine⟩

end LowDimensionalTopology.Geometry.Hyperbolic
