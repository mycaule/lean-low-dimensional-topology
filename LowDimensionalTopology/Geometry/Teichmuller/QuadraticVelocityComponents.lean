module

public import LowDimensionalTopology.Geometry.Teichmuller.AxisTeichmullerMaps

/-! Intrinsic horizontal and vertical components of a quadratic velocity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller

/-- Twice the squared horizontal flat speed, expressed without choosing a square root. -/
def quadraticHorizontalSquare (w : ℂ) : ℝ := ‖w‖ + w.re

/-- Twice the squared vertical flat speed, expressed without choosing a square root. -/
def quadraticVerticalSquare (w : ℂ) : ℝ := ‖w‖ - w.re

theorem quadraticHorizontalSquare_nonneg (w : ℂ) : 0 ≤ quadraticHorizontalSquare w := by
  dsimp only [quadraticHorizontalSquare]
  linarith [Complex.abs_re_le_norm w, neg_abs_le w.re]

theorem quadraticVerticalSquare_nonneg (w : ℂ) : 0 ≤ quadraticVerticalSquare w := by
  exact sub_nonneg.mpr ((le_abs_self _).trans (Complex.abs_re_le_norm w))

theorem quadraticHorizontalSquare_sq (z : ℂ) :
    quadraticHorizontalSquare (z ^ 2) = 2 * z.re ^ 2 := by
  unfold quadraticHorizontalSquare
  rw [norm_pow, Complex.sq_norm]
  simp only [Complex.normSq_apply, pow_two, Complex.mul_re]
  ring

theorem quadraticVerticalSquare_sq (z : ℂ) :
    quadraticVerticalSquare (z ^ 2) = 2 * z.im ^ 2 := by
  unfold quadraticVerticalSquare
  rw [norm_pow, Complex.sq_norm]
  simp only [Complex.normSq_apply, pow_two, Complex.mul_re]
  ring

/-- The normalized area-preserving flat stretch multiplies the two
intrinsic squared velocity components by reciprocal factors. -/
theorem quadratic_velocity_components_of_stretch {K : ℝ} (hK : 0 < K)
    {u v w : ℂ} (hre : v.re = K * u.re) (him : v.im = u.im)
    (hw : (K : ℂ) * w = v ^ 2) :
    quadraticHorizontalSquare w = K * quadraticHorizontalSquare (u ^ 2) ∧
      quadraticVerticalSquare w = K⁻¹ * quadraticVerticalSquare (u ^ 2) := by
  have hn : K * ‖w‖ = ‖v ^ 2‖ := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hK.le] using congrArg norm hw
  have hr : K * w.re = (v ^ 2).re := by
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      using congrArg Complex.re hw
  have hH : K * quadraticHorizontalSquare w = quadraticHorizontalSquare (v ^ 2) := by
    dsimp only [quadraticHorizontalSquare]
    rw [mul_add, hn, hr]
  have hV : K * quadraticVerticalSquare w = quadraticVerticalSquare (v ^ 2) := by
    dsimp only [quadraticVerticalSquare]
    rw [mul_sub, hn, hr]
  rw [quadraticHorizontalSquare_sq, hre] at hH
  rw [quadraticVerticalSquare_sq, him] at hV
  constructor
  · apply mul_left_cancel₀ hK.ne'
    rw [hH, quadraticHorizontalSquare_sq]
    ring
  · apply mul_left_cancel₀ hK.ne'
    rw [hV, ← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul, quadraticVerticalSquare_sq]

end LowDimensionalTopology.Geometry.Teichmuller
