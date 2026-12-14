/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.SensePreservingLocalWinding

/-! An isotopy through injective maps on an actual open plane domain
preserves positive local winding. Only continuity on that domain is needed;
the arbitrary extension outside it plays no role. Uses LiZhongQC's credited
log-lift homotopy invariance. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Metric Topology
open scoped Real

namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis
open LiZhongQC

/-- An actual injective isotopy beginning with the identity has positive
local winding at each point of its open domain. No smoothness is required. -/
theorem hasPositiveLocalWindingAt_of_open_isotopy
    {D : Set ℂ} (hD : IsOpen D) {p : ℂ} (hp : p ∈ D)
    (H : ℝ → ℂ → ℂ)
    (hc : ContinuousOn (Function.uncurry H) (Icc 0 1 ×ˢ D))
    (hi : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (H s) D)
    (h0 : ∀ z ∈ D, H 0 z = z) : HasPositiveLocalWindingAt (H 1) p := by
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.mp hD p hp
  refine ⟨r, hr, ?_⟩
  intro ρ hρ hρr L hL hLe
  let c : ℝ → ℂ := fun t => p + ρ * Complex.exp (2 * π * Complex.I * t)
  have hcD (t : ℝ) : c t ∈ D := by
    apply hrD
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [c, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hρ, Complex.norm_exp]
    have he : (2 * (π : ℂ) * Complex.I * t).re = 0 := by simp
    rw [he, Real.exp_zero, mul_one]
    exact hρr
  let K : ℝ → ℝ → ℂ := fun s t => H s (c t) - H s p
  have hKc : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1) := by
    have h₁ : ContinuousOn (fun x : ℝ × ℝ => H x.1 (c x.2)) (Icc 0 1 ×ˢ Icc 0 1) :=
      hc.comp (f := fun x : ℝ × ℝ => (x.1, c x.2))
        (by dsimp [c]; fun_prop) (fun x hx => ⟨hx.1, hcD x.2⟩)
    have h₂ : ContinuousOn (fun x : ℝ × ℝ => H x.1 p) (Icc 0 1 ×ˢ Icc 0 1) :=
      hc.comp (f := fun x : ℝ × ℝ => (x.1, p)) (by fun_prop) (fun x hx => ⟨hx.1, hp⟩)
    exact h₁.sub h₂
  have hper : ∀ s ∈ Icc (0 : ℝ) 1, K s 1 = K s 0 := by
    intro s _
    simp [K, c]
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, K s t ≠ 0 := by
    intro s hs t _ he
    have he' := hi s hs (hcD t) hp (sub_eq_zero.mp he)
    have hn : (ρ : ℂ) * Complex.exp (2 * π * Complex.I * t) = 0 :=
      add_left_cancel (he'.trans (add_zero p).symm)
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne') (Complex.exp_ne_zero _)) hn
  let L₀ : ℝ → ℂ := fun t => Real.log ρ + 2 * π * Complex.I * t
  have hL₀ : ContinuousOn L₀ (Icc 0 1) := by fun_prop
  have hL₀e : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L₀ t) = K 0 t - 0 := by
    intro t _
    rw [show K 0 t = ρ * Complex.exp (2 * π * Complex.I * t) by
      dsimp only [K]; rw [h0 _ (hcD t), h0 p hp]; simp [c], sub_zero]
    dsimp only [L₀]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ]
  have heq := lift_change_eq_of_homotopy hKc hper hne hL₀ hL hL₀e (by
    intro t ht
    simpa only [K, c, sub_zero] using hLe t ht)
  rw [← heq]
  simp [L₀]

end LowDimensionalTopology.Geometry.Auxiliary.Analysis
