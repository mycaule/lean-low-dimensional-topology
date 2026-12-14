module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticVelocityComponents
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticProjectionDistance
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Horizontal and vertical variations of an actual lifted path. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

def quadraticHorizontalVariation (ψ : ℂ → ℂ) (c : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo (0 : ℝ) 1,
    ENNReal.ofReal (Real.sqrt (quadraticHorizontalSquare (ψ (c t) * deriv c t ^ 2)))

def quadraticVerticalVariation (ψ : ℂ → ℂ) (c : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo (0 : ℝ) 1,
    ENNReal.ofReal (Real.sqrt (quadraticVerticalSquare (ψ (c t) * deriv c t ^ 2)))

theorem measurable_quadraticHorizontalSpeed {ψ : ℂ → ℂ} {c : ℝ → ℂ}
    (hc : Measurable (fun t => ψ (c t))) :
    Measurable (fun t => ENNReal.ofReal
      (Real.sqrt (quadraticHorizontalSquare (ψ (c t) * deriv c t ^ 2)))) := by
  have hv := hc.mul ((measurable_deriv c).pow_const 2)
  exact (hv.norm.add (Complex.continuous_re.measurable.comp hv)).sqrt.ennreal_ofReal

theorem measurable_quadraticVerticalSpeed {ψ : ℂ → ℂ} {c : ℝ → ℂ}
    (hc : Measurable (fun t => ψ (c t))) :
    Measurable (fun t => ENNReal.ofReal
      (Real.sqrt (quadraticVerticalSquare (ψ (c t) * deriv c t ^ 2)))) := by
  have hv := hc.mul ((measurable_deriv c).pow_const 2)
  exact (hv.norm.sub (Complex.continuous_re.measurable.comp hv)).sqrt.ennreal_ofReal

theorem quadratic_velocity_density (ψ : ℂ → ℂ) (z v : ℂ) :
    ENNReal.ofReal (Real.sqrt ‖ψ z * v ^ 2‖) = phiDensity ψ z * ‖v‖ₑ := by
  rw [norm_mul, norm_pow, Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
    ENNReal.ofReal_mul (Real.sqrt_nonneg _), ofReal_norm]
  rfl

private theorem sqrt_component_bound (w : ℂ) :
    Real.sqrt (quadraticHorizontalSquare w) ≤ Real.sqrt 2 * Real.sqrt ‖w‖ ∧
      Real.sqrt (quadraticVerticalSquare w) ≤ Real.sqrt 2 * Real.sqrt ‖w‖ := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  constructor <;> apply Real.sqrt_le_sqrt
  · dsimp only [quadraticHorizontalSquare]
    linarith [Complex.abs_re_le_norm w, le_abs_self w.re]
  · dsimp only [quadraticVerticalSquare]
    linarith [Complex.abs_re_le_norm w, neg_abs_le w.re]

private theorem sqrt_norm_le_components (w : ℂ) :
    Real.sqrt ‖w‖ ≤ Real.sqrt (quadraticHorizontalSquare w) +
      Real.sqrt (quadraticVerticalSquare w) := by
  have hH := quadraticHorizontalSquare_nonneg w
  have hV := quadraticVerticalSquare_nonneg w
  have hnorm : ‖w‖ ≤ quadraticHorizontalSquare w + quadraticVerticalSquare w := by
    dsimp only [quadraticHorizontalSquare, quadraticVerticalSquare]
    linarith [norm_nonneg w]
  have hroot := Real.sq_sqrt (norm_nonneg w)
  have hrootH := Real.sq_sqrt hH
  have hrootV := Real.sq_sqrt hV
  nlinarith [Real.sqrt_nonneg ‖w‖, Real.sqrt_nonneg (quadraticHorizontalSquare w),
    Real.sqrt_nonneg (quadraticVerticalSquare w),
    mul_nonneg (Real.sqrt_nonneg (quadraticHorizontalSquare w))
      (Real.sqrt_nonneg (quadraticVerticalSquare w))]

/-- Both directional variations are bounded by one constant times the actual length. -/
theorem quadratic_variations_le_integral (ψ : ℂ → ℂ) (c : ℝ → ℂ) :
    quadraticHorizontalVariation ψ c ≤ ENNReal.ofReal (Real.sqrt 2) *
      (∫⁻ t in Ioo (0 : ℝ) 1, phiDensity ψ (c t) * ‖deriv c t‖ₑ) ∧
    quadraticVerticalVariation ψ c ≤ ENNReal.ofReal (Real.sqrt 2) *
      (∫⁻ t in Ioo (0 : ℝ) 1, phiDensity ψ (c t) * ‖deriv c t‖ₑ) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  constructor <;> apply lintegral_mono <;> intro t
  · exact (ENNReal.ofReal_le_ofReal (sqrt_component_bound _).1).trans_eq (by
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), quadratic_velocity_density])
  · exact (ENNReal.ofReal_le_ofReal (sqrt_component_bound _).2).trans_eq (by
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), quadratic_velocity_density])

/-- Positive actual length forces a nonzero directional variation. -/
theorem quadratic_integral_le_variations (ψ : ℂ → ℂ) (c : ℝ → ℂ)
    (hc : Measurable (fun t => ψ (c t))) :
    (∫⁻ t in Ioo (0 : ℝ) 1, phiDensity ψ (c t) * ‖deriv c t‖ₑ) ≤
      quadraticHorizontalVariation ψ c + quadraticVerticalVariation ψ c := by
  rw [quadraticHorizontalVariation, quadraticVerticalVariation,
    ← lintegral_add_left (measurable_quadraticHorizontalSpeed hc)]
  apply lintegral_mono
  intro t
  dsimp only
  rw [← quadratic_velocity_density]
  exact (ENNReal.ofReal_le_ofReal (sqrt_norm_le_components _)).trans_eq
    (ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end LowDimensionalTopology.Geometry.Teichmuller
