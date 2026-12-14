/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.PositiveLocalWindingRotatedCircle

/-! Exact time labels where a rotated source circle meets either of two
specified positive radial rays. No assumption that the rays are opposite. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Complex
open scoped Real

namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis

/-- The original rotated positive circle with its full real time clock. -/
def radialFanCircle (ρ θ t : ℝ) : ℂ :=
  ρ * Complex.exp (θ * Complex.I + 2 * Real.pi * Complex.I * t)

theorem radialFanCircle_norm {ρ : ℝ} (hρ : 0 ≤ ρ) (θ t : ℝ) :
    ‖radialFanCircle ρ θ t‖ = ρ := by
  simp [radialFanCircle, Complex.norm_exp, abs_of_nonneg hρ]

/-- Equality with a positive radial ray retains the exact integer ambiguity
of the original circle clock. -/
theorem radialFanCircle_eq_ray_integer
    {ρ θ t c r : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ r)
    (he : radialFanCircle ρ θ t =
      r * Complex.exp ((θ + 2 * Real.pi * c : ℝ) * Complex.I)) :
    r = ρ ∧ ∃ n : ℤ, t = c + n := by
  have hn := congrArg norm he
  rw [radialFanCircle_norm hρ.le] at hn
  have hrnorm : ‖(r : ℂ) * Complex.exp (((θ + 2 * Real.pi * c : ℝ) : ℂ) * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr]
  rw [hrnorm] at hn
  have hrρ : r = ρ := hn.symm
  rw [hrρ] at he
  have he' : Complex.exp (θ * Complex.I + 2 * Real.pi * Complex.I * t) =
      Complex.exp (((θ + 2 * Real.pi * c : ℝ) : ℂ) * Complex.I) :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρ.ne') he
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he'
  have hi := congrArg Complex.im hn
  simp [Complex.mul_im, Complex.mul_re] at hi
  refine ⟨hrρ, n, ?_⟩
  nlinarith [Real.pi_pos]

/-- The initial radial ray is met precisely at the two end times of one
circle, and an interior radial ray at precisely its own interior time. -/
theorem radialFanCircle_two_ray_times
    {ρ θ c t : ℝ} (hρ : 0 < ρ) (hc0 : 0 < c) (hc1 : c < 1)
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hfan : (∃ r : ℝ, 0 ≤ r ∧ radialFanCircle ρ θ t = (r : ℂ) * Complex.exp (θ * Complex.I)) ∨
      (∃ r : ℝ, 0 ≤ r ∧ radialFanCircle ρ θ t =
        (r : ℂ) * Complex.exp (((θ + 2 * Real.pi * c : ℝ) : ℂ) * Complex.I))) :
    t = 0 ∨ t = c ∨ t = 1 := by
  rcases hfan with ⟨r, hr, he⟩ | ⟨r, hr, he⟩
  · have he' : radialFanCircle ρ θ t =
        (r : ℂ) * Complex.exp (((θ + 2 * Real.pi * 0 : ℝ) : ℂ) * Complex.I) := by
      simpa only [mul_zero, add_zero] using he
    obtain ⟨_hrρ, n, hn⟩ := radialFanCircle_eq_ray_integer hρ hr he'
    have hn0 : 0 ≤ n := by exact_mod_cast (by linarith [ht.1] : (0 : ℝ) ≤ n)
    have hn1 : n ≤ 1 := by exact_mod_cast (by linarith [ht.2] : (n : ℝ) ≤ 1)
    have hn' : n = 0 ∨ n = 1 := by omega
    rcases hn' with rfl | rfl
    · exact Or.inl (by simpa using hn)
    · exact Or.inr (Or.inr (by simpa using hn))
  · obtain ⟨_hrρ, n, hn⟩ := radialFanCircle_eq_ray_integer hρ hr he
    have hnlo : -1 < n := by exact_mod_cast (by linarith [ht.1] : (-1 : ℝ) < n)
    have hnhi : n < 1 := by exact_mod_cast (by linarith [ht.2] : (n : ℝ) < 1)
    have hn0 : n = 0 := by omega
    exact Or.inr (Or.inl (by simpa only [hn0, Int.cast_zero, add_zero] using hn))

end LowDimensionalTopology.Geometry.Auxiliary.Analysis
