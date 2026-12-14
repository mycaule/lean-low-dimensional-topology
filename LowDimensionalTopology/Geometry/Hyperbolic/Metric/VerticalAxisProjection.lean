module

public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.PointLineFormulas
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.HyperbolicHalfTurns
public import LowDimensionalTopology.Geometry.Fuchsian.CanonicalRegion.PrimitiveCanonicalRegions

/-! The actual nearest-point coordinate on the vertical geodesic is the
logarithm of the Euclidean norm. Its contraction estimate follows from two
opposite logarithmic height coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian

def verticalAxisProjectionCoordinate (z : ℍ) : ℝ := Real.log ‖(z : ℂ)‖

theorem norm_coe_halfPlane_pos (z : ℍ) : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.ne_zero

theorem verticalAxisProjectionCoordinate_foot (z : ℍ) :
    verticalLineFoot 0 z = imaginaryAxisParam (verticalAxisProjectionCoordinate z) := by
  apply UpperHalfPlane.ext
  simp only [verticalLineFoot, imaginaryAxisParam, verticalAxisProjectionCoordinate,
    Complex.ofReal_zero, sub_zero, Real.exp_log (norm_coe_halfPlane_pos z)]

theorem verticalAxis_orthogonalFoot_eq (z : ℍ) :
    (HalfPlaneLine.vertical 0).orthogonalFoot z = verticalLineFoot 0 z := by
  symm
  apply ((HalfPlaneLine.vertical 0).exists_unique_nearest_point z).choose_spec.2
  exact ⟨rfl, verticalLine_pointDist 0 z⟩

private theorem halfTurn_im (z : ℍ) :
    (axisHalfTurnSL 1 zero_lt_one • z).im = z.im / ‖(z : ℂ)‖ ^ 2 := by
  have he := congrArg Complex.im (axisHalfTurnSL_coe 1 zero_lt_one z)
  simpa only [Complex.ofReal_one, one_pow, Complex.div_im, Complex.neg_re,
    Complex.neg_im, Complex.one_re, Complex.one_im, neg_zero, zero_mul,
    neg_one_mul, zero_sub, zero_div, neg_neg, neg_div, sub_neg_eq_add, zero_add, one_mul,
    UpperHalfPlane.coe_im, Complex.normSq_eq_norm_sq] using he

private theorem halfTurn_log_im (z : ℍ) :
    Real.log (axisHalfTurnSL 1 zero_lt_one • z).im =
      Real.log z.im - 2 * verticalAxisProjectionCoordinate z := by
  rw [halfTurn_im, Real.log_div z.im_ne_zero
    (pow_ne_zero 2 (norm_coe_halfPlane_pos z).ne'), Real.log_pow]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem verticalAxisProjectionCoordinate_dist_le (z w : ℍ) :
    dist (verticalAxisProjectionCoordinate z) (verticalAxisProjectionCoordinate w) ≤ dist z w := by
  have h₁ := UpperHalfPlane.dist_log_im_le z w
  have h₂ := UpperHalfPlane.dist_log_im_le
    (axisHalfTurnSL 1 zero_lt_one • z) (axisHalfTurnSL 1 zero_lt_one • w)
  have hd : dist (axisHalfTurnSL 1 zero_lt_one • z) (axisHalfTurnSL 1 zero_lt_one • w) = dist z w :=
    (hSLIsometry (axisHalfTurnSL 1 zero_lt_one)).isometry.dist_eq z w
  rw [hd, halfTurn_log_im, halfTurn_log_im] at h₂
  rw [Real.dist_eq, abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

theorem verticalAxisProjectionCoordinate_lipschitz :
    LipschitzWith 1 verticalAxisProjectionCoordinate :=
  LipschitzWith.of_dist_le_mul (by simpa only [NNReal.coe_one, one_mul] using
    verticalAxisProjectionCoordinate_dist_le)

theorem verticalAxisProjectionCoordinate_dilation (k : ℝ) (hk : 0 < k) (z : ℍ) :
    verticalAxisProjectionCoordinate (verticalDilationSL k hk • z) =
      Real.log k + verticalAxisProjectionCoordinate z := by
  rw [verticalAxisProjectionCoordinate, verticalDilationSL_coe, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hk.le,
    Real.log_mul hk.ne' (norm_coe_halfPlane_pos z).ne']
  rfl

theorem verticalAxisProjectionCoordinate_logDilation (s : ℝ) (z : ℍ) :
    verticalAxisProjectionCoordinate (hLogDilationSL s • z) =
      2 * s + verticalAxisProjectionCoordinate z := by
  rw [verticalAxisProjectionCoordinate, hLogDilationSL_coe, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.log_mul (Real.exp_ne_zero _) (norm_coe_halfPlane_pos z).ne', Real.log_exp]
  rfl

theorem logDilation_smul_eq_verticalDilation (s : ℝ) (z : ℍ) :
    hLogDilationSL s • z = verticalDilationSL (Real.exp (2 * s)) (Real.exp_pos _) • z := by
  apply UpperHalfPlane.ext
  rw [hLogDilationSL_coe, verticalDilationSL_coe]

theorem verticalAxisProjectionCoordinate_logDilation_zpow (s : ℝ) (n : ℤ) (z : ℍ) :
    verticalAxisProjectionCoordinate (hLogDilationSL s ^ n • z) =
      (n : ℝ) * (2 * s) + verticalAxisProjectionCoordinate z := by
  rw [Fuchsian.hLogDilationSL_zpow, verticalAxisProjectionCoordinate_logDilation]
  ring

end LowDimensionalTopology.Geometry.Hyperbolic
