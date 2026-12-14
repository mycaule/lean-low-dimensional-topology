/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.External.LiZhongQC.Lemmas.Winding

/-! A zero-avoiding loop contained in the closed left half-plane has
zero winding: its actual affine homotopy to -1 never passes through zero.
Uses the credited LiZhongQC log-lift homotopy invariance theorem. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Complex

namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis
open LiZhongQC

/-- Every continuous logarithmic lift of a nonzero loop in the closed
left half-plane has zero total change. Boundary points are allowed. -/
theorem log_change_eq_zero_of_nonpos_re
    (γ : ℝ → ℂ) (hγ : ContinuousOn γ (Icc 0 1)) (hper : γ 1 = γ 0)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0)
    (hre : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).re ≤ 0)
    (L : ℝ → ℂ) (hL : ContinuousOn L (Icc 0 1))
    (hLe : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L t) = γ t) :
    L 1 - L 0 = 0 := by
  let H : ℝ → ℝ → ℂ := fun s t => (1 - s) * γ t - s
  have hc : ContinuousOn (Function.uncurry H) (Icc 0 1 ×ˢ Icc 0 1) := by
    have hγ' : ContinuousOn (fun x : ℝ × ℝ => γ x.2) (Icc 0 1 ×ˢ Icc 0 1) :=
      hγ.comp continuous_snd.continuousOn (fun _ hx => hx.2)
    exact ((continuousOn_const.sub (Complex.continuous_ofReal.comp continuous_fst).continuousOn).mul
      hγ').sub (Complex.continuous_ofReal.comp continuous_fst).continuousOn
  have hp : ∀ s ∈ Icc (0 : ℝ) 1, H s 1 = H s 0 := by
    intro s _
    simp only [H, hper]
  have hn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, H s t ≠ 0 := by
    intro s hs t ht he
    by_cases hs0 : s = 0
    · exact hne t ht (by simpa [H, hs0] using he)
    · have he' : (1 - s) * (γ t).re - s = 0 := by
        simpa [H] using congrArg Complex.re he
      have hn' : (1 - s) * (γ t).re ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) (hre t ht)
      have hp' : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      linarith
  let B : ℝ → ℂ := fun _ => Complex.log (-1)
  have hB : ContinuousOn B (Icc 0 1) := continuousOn_const
  have hh := lift_change_eq_of_homotopy hc hp hn hL hB (by
    intro t ht
    simpa [H] using hLe t ht) (by
    intro t _
    simpa [H, B] using (Complex.exp_log (by norm_num : (-1 : ℂ) ≠ 0)))
  simpa only [B, sub_self] using hh

end LowDimensionalTopology.Geometry.Auxiliary.Analysis
