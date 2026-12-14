module

public import LowDimensionalTopology.Geometry.Teichmuller.GenusOneModularMarking

/-!
# Normalizing the actual oriented linear period displacement

A positive-determinant real-linear plane map determines an upper-half-plane
period by the quotient of its two original period displacements. Its whole
linear map is the corresponding period change followed by one complex scaling.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Module
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.GenusOne

open Surfaces

/-- The oriented real-linear displacement of a marked plane lift has one
normalized upper-half-plane period and a nonzero complex scaling. -/
theorem positiveLinear_period_normalization (τ₀ : ℍ) (A : ℂ →ₗ[ℝ] ℂ)
    (hdet : 0 < LinearMap.det A) :
    ∃ (σ : ℍ) (a : ℂ), a ≠ 0 ∧
      (∀ z : ℂ, A z = a * periodChange τ₀ σ z) ∧
      (σ : ℂ) = A (τ₀ : ℂ) / A 1 := by
  have hAinj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hne
    exact hdet.ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hne)
  have ha : A 1 ≠ 0 := by
    intro h
    have hz : A 1 = A 0 := by simpa only [map_zero] using h
    exact one_ne_zero (hAinj hz)
  have hτ : (τ₀ : ℂ) = (τ₀.re : ℝ) • (1 : ℂ) + τ₀.im • Complex.I := by
    apply Complex.ext <;> simp
  have hv : A (τ₀ : ℂ) = τ₀.re • A 1 + τ₀.im • A Complex.I := by
    rw [hτ, map_add, map_smul, map_smul]
  have hcross : (A 1).re * (A (τ₀ : ℂ)).im -
      (A 1).im * (A (τ₀ : ℂ)).re = LinearMap.det A * τ₀.im := by
    rw [LiZhongQC.s24q_lg_det_eq, hv]
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul]
    ring
  have hpos : 0 < (A (τ₀ : ℂ) / A 1).im := by
    rw [Complex.div_im, ← sub_div]
    have hc : (A (τ₀ : ℂ)).im * (A 1).re -
        (A (τ₀ : ℂ)).re * (A 1).im = LinearMap.det A * τ₀.im := by
      simpa only [mul_comm] using hcross
    rw [hc]
    exact div_pos (mul_pos hdet τ₀.im_pos) (Complex.normSq_pos.mpr ha)
  let σ : ℍ := ⟨A (τ₀ : ℂ) / A 1, hpos⟩
  let B : ℂ →ₗ[ℝ] ℂ := A 1 • (periodChange τ₀ σ).toLinearMap
  have hAB : A = B := by
    apply (normalizedTorusBasis τ₀).ext
    intro i
    change A (normalizedTorusBasis τ₀ i) =
      A 1 * periodChange τ₀ σ (normalizedTorusBasis τ₀ i)
    rw [periodChange_basis]
    fin_cases i
    · change A (normalizedTorusBasis τ₀ 0) = A 1 * normalizedTorusBasis σ 0
      rw [normalizedTorusBasis_zero, normalizedTorusBasis_zero, mul_one]
    · change A (normalizedTorusBasis τ₀ 1) = A 1 * normalizedTorusBasis σ 1
      rw [normalizedTorusBasis_one, normalizedTorusBasis_one]
      change A (τ₀ : ℂ) = A 1 * (A (τ₀ : ℂ) / A 1)
      exact (mul_div_cancel₀ (A (τ₀ : ℂ)) ha).symm
  refine ⟨σ, A 1, ha, ?_, rfl⟩
  intro z
  exact LinearMap.congr_fun hAB z

end LowDimensionalTopology.Geometry.Teichmuller.GenusOne
