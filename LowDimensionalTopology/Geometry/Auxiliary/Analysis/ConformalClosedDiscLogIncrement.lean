/-
Copyright (c) 2026 Wu Xiaobin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wu Xiaobin, the gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.External.LiZhongQC.Ch01.S08_Compactness

/-!
# Logarithmic increments on a conformally parametrized closed disc

The radial homotopy adapts the logarithm-lift argument of Wu Xiaobin's
`LiZhongQC/Ch01/S08_Compactness.lean`, upstream commit
`1c0d5473c020b66ed5106331a38a61536760b9b2`, Apache-2.0. It keeps the given
closed-disc map and permits an arbitrary continuous boundary loop.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Metric
open scoped Real

namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis
open LiZhongQC

/-- A continuous injective closed-disc map, holomorphic on its interior,
preserves the logarithmic increment of every given boundary loop about
the image of the disc center. -/
theorem conformalClosedDisc_logIncrement
    {A : ℂ → ℂ} (hAc : ContinuousOn A (closedBall 0 1))
    (hAi : InjOn A (closedBall 0 1)) (hAd : DifferentiableOn ℂ A (ball 0 1))
    {β L M : ℝ → ℂ} (hβc : ContinuousOn β (Icc 0 1)) (hβper : β 1 = β 0)
    (hβn : ∀ t ∈ Icc (0 : ℝ) 1, ‖β t‖ = 1)
    (hLc : ContinuousOn L (Icc 0 1)) (hMc : ContinuousOn M (Icc 0 1))
    (hLe : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L t) = β t)
    (hMe : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (M t) = A (β t) - A 0) :
    M 1 - M 0 = L 1 - L 0 := by
  have hAderiv : deriv A 0 ≠ 0 :=
    deriv_ne_zero_of_injOn isOpen_ball hAd (hAi.mono ball_subset_closedBall)
      (mem_ball_self zero_lt_one)
  obtain ⟨r, hr, _hrD, hlocal⟩ := qcl_w_lift_change_eq_of_conformal
    isOpen_ball (mem_ball_self zero_lt_one) hAd hAderiv
  let ρ : ℝ := min r 1 / 2
  have hρ : 0 < ρ := half_pos (lt_min hr zero_lt_one)
  have hρr : ρ ≤ r := by
    dsimp [ρ]
    linarith [min_le_left r (1 : ℝ)]
  have hρ1 : ρ ≤ 1 := by
    dsimp [ρ]
    linarith [min_le_right r (1 : ℝ)]
  let α : ℝ → ℂ := fun t => (ρ : ℂ) * β t
  have hαc : ContinuousOn α (Icc 0 1) := continuousOn_const.mul hβc
  have hαn : ∀ t ∈ Icc (0 : ℝ) 1, ‖α t‖ = ρ := by
    intro t ht
    simp only [α, norm_mul, hβn t ht, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hρ]
  have hαr : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ closedBall 0 r := by
    intro t ht
    rw [mem_closedBall_zero_iff, hαn t ht]
    exact hρr
  have hαD : MapsTo α (Icc (0 : ℝ) 1) (closedBall 0 1) := by
    intro t ht
    rw [mem_closedBall_zero_iff, hαn t ht]
    exact hρ1
  have hαne : ∀ t ∈ Icc (0 : ℝ) 1, α t ≠ 0 := by
    intro t ht hz
    have hn := hαn t ht
    rw [hz, norm_zero] at hn
    exact hρ.ne' hn.symm
  have hzero : (0 : ℂ) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
  obtain ⟨N, hNc, hNe⟩ := exists_continuousOn_log_lift
    (hAc.comp hαc hαD) (fun t ht heq => hαne t ht (hAi (hαD ht) hzero heq))
  let Lρ : ℝ → ℂ := fun t => (Real.log ρ : ℂ) + L t
  have hLρc : ContinuousOn Lρ (Icc 0 1) := continuousOn_const.add hLc
  have hLρe : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (Lρ t) = α t - 0 := by
    intro t ht
    simp only [Lρ, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ,
      hLe t ht, α, sub_zero]
  have hsmall : N 1 - N 0 = L 1 - L 0 := by
    have h := hlocal α hαc (by simp only [α, hβper]) hαr hαne Lρ N hLρc hNc hLρe hNe
    simpa [Lρ] using h
  let σ : ℝ → ℝ := fun s => (1 - s) * ρ + s
  have hσ : ∀ s ∈ Icc (0 : ℝ) 1, 0 < σ s ∧ σ s ≤ 1 := by
    intro s hs
    constructor
    · dsimp [σ]
      nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hρ1)]
    · dsimp [σ]
      nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hρ1)]
  have hσc : Continuous σ := by unfold σ; fun_prop
  let H : ℝ → ℝ → ℂ := fun s t => A ((σ s : ℂ) * β t)
  have hinner : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(σ s : ℂ) * β t‖ = σ s := by
    intro s hs t ht
    rw [norm_mul, hβn t ht, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hσ s hs).1]
  have hinnerD : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (σ s : ℂ) * β t ∈ closedBall 0 1 := by
    intro s hs t ht
    rw [mem_closedBall_zero_iff, hinner s hs t ht]
    exact (hσ s hs).2
  have hHc : ContinuousOn (Function.uncurry H) (Icc 0 1 ×ˢ Icc 0 1) :=
    hAc.comp
      (((Complex.continuous_ofReal.comp hσc).comp continuous_fst).continuousOn.mul
        (hβc.comp continuousOn_snd (fun _ hq => hq.2)))
      (fun q hq => hinnerD q.1 hq.1 q.2 hq.2)
  have hHper : ∀ s ∈ Icc (0 : ℝ) 1, H s 1 = H s 0 := by
    intro s _hs
    simp only [H, hβper]
  have hHne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, H s t ≠ A 0 := by
    intro s hs t ht heq
    have hz := hAi (hinnerD s hs t ht) hzero heq
    have hn := hinner s hs t ht
    rw [hz, norm_zero] at hn
    exact (hσ s hs).1.ne' hn.symm
  have hH0 : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (N t) = H 0 t - A 0 := by
    intro t ht
    simpa only [H, σ, sub_zero, one_mul, add_zero, Function.comp_apply, α] using hNe t ht
  have hH1 : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (M t) = H 1 t - A 0 := by
    intro t ht
    simpa only [H, σ, sub_self, zero_mul, zero_add, Complex.ofReal_one, one_mul] using hMe t ht
  exact (lift_change_eq_of_homotopy hHc hHper hHne hNc hMc hH0 hH1).symm.trans hsmall

end LowDimensionalTopology.Geometry.Auxiliary.Analysis
