/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.SensePreservingLocalWinding

/-! Positive local winding holds for every initial phase of the same
small circle. The radius is uniform in that phase. Uses the credited
LiZhongQC log-lift homotopy invariance on the actual source neighborhood. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Topology Complex
open scoped Real

namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis
open LiZhongQC

/-- The same small positively oriented circle has winding one for every
starting phase, with a radius independent of that phase. -/
theorem HasPositiveLocalWindingAt.rotatedCircle
    {f : ℂ → ℂ} {D : Set ℂ} {p : ℂ}
    (hf : HasPositiveLocalWindingAt f p) (hD : IsOpen D) (hp : p ∈ D)
    (hc : ContinuousOn f D) (hi : InjOn f D) :
    ∃ r > 0, ∀ ρ : ℝ, 0 < ρ → ρ < r → ∀ θ : ℝ, ∀ L : ℝ → ℂ,
      ContinuousOn L (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L t) =
        f (p + ρ * Complex.exp (θ * Complex.I + 2 * π * Complex.I * t)) - f p) →
      L 1 - L 0 = 2 * π * Complex.I := by
  obtain ⟨rF, hrF, hw⟩ := hf
  obtain ⟨rD, hrD, hball⟩ := Metric.isOpen_iff.mp hD p hp
  refine ⟨min rF rD, lt_min hrF hrD, ?_⟩
  intro ρ hρ hρr θ L hL hLe
  have hρF : ρ < rF := hρr.trans_le (min_le_left _ _)
  have hρD : ρ < rD := hρr.trans_le (min_le_right _ _)
  let c : ℝ → ℝ → ℂ := fun s t =>
    p + ρ * Complex.exp (s * θ * Complex.I + 2 * π * Complex.I * t)
  have hdist (s t : ℝ) : dist (c s t) p = ρ := by
    rw [dist_eq_norm]
    simp [c, Complex.norm_exp, abs_of_pos hρ]
  have hcD (s t : ℝ) : c s t ∈ D := hball (by rw [mem_ball, hdist]; exact hρD)
  have hcne (s t : ℝ) : c s t ≠ p := by
    intro he
    have hh := hdist s t
    rw [he, dist_self] at hh
    exact hρ.ne' hh.symm
  let H : ℝ → ℝ → ℂ := fun s t => f (c s t) - f p
  have hHc : ContinuousOn (Function.uncurry H) (Icc 0 1 ×ˢ Icc 0 1) := by
    have hc' : ContinuousOn (fun x : ℝ × ℝ => f (c x.1 x.2)) (Icc 0 1 ×ˢ Icc 0 1) :=
      hc.comp (f := fun x : ℝ × ℝ => c x.1 x.2) (by dsimp [c]; fun_prop)
        (fun x _ => hcD x.1 x.2)
    exact hc'.sub continuousOn_const
  have hper : ∀ s ∈ Icc (0 : ℝ) 1, H s 1 = H s 0 := by
    intro s _
    simp [H, c, Complex.exp_add]
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, H s t ≠ 0 := by
    intro s _ t _ he
    exact hcne s t (hi (hcD s t) hp (sub_eq_zero.mp he))
  have hc0 : ContinuousOn (H 0) (Icc 0 1) := by
    have hc' : ContinuousOn (fun t : ℝ => f (c 0 t)) (Icc 0 1) :=
      hc.comp (f := c 0) (by dsimp [c]; fun_prop) (fun t _ => hcD 0 t)
    exact hc'.sub continuousOn_const
  obtain ⟨L₀, hL₀, hL₀e⟩ := exists_continuousOn_log_lift hc0
    (fun t ht => hne 0 ⟨le_rfl, zero_le_one⟩ t ht)
  have hL₀w : L₀ 1 - L₀ 0 = 2 * π * Complex.I := by
    apply hw ρ hρ hρF L₀ hL₀
    intro t ht
    simpa [H, c] using hL₀e t ht
  have he := lift_change_eq_of_homotopy hHc hper hne hL₀ hL hL₀e (by
    intro t ht
    simpa [H, c] using hLe t ht)
  exact he.symm.trans hL₀w

end LowDimensionalTopology.Geometry.Auxiliary.Analysis
