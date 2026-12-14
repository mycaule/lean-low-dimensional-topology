/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Meromorphic.NormalForm

/-! Cauchy's formula for a bounded quotient of analytic functions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Filter Complex
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm

theorem meromorphicOrderAt_nonneg_of_eventually_norm_le
    {f : ℂ → ℂ} {z : ℂ} (_hf : MeromorphicAt f z) {C : ℝ}
    (hC : ∀ᶠ w in 𝓝[≠] z, ‖f w‖ ≤ C) : 0 ≤ meromorphicOrderAt f z := by
  by_contra hneg
  have ht : Tendsto (fun w => ‖f w‖) (𝓝[≠] z) atTop :=
    tendsto_norm_atTop_iff_cobounded.mpr
      (tendsto_cobounded_of_meromorphicOrderAt_neg (lt_of_not_ge hneg))
  obtain ⟨w, hwC, hwgt⟩ := (hC.and (ht.eventually_gt_atTop C)).exists
  exact (not_lt_of_ge hwC) hwgt

/-- The poles of an analytic quotient bounded away from the denominator's
zero set are removable. Boundary values are kept wherever the denominator
does not vanish. -/
theorem exists_analyticOnNhd_quotient_of_bounded
    {a b : ℂ → ℂ} {R : ℝ} (_hR : 0 < R)
    (ha : AnalyticOnNhd ℂ a (closedBall 0 R))
    (hb : AnalyticOnNhd ℂ b (closedBall 0 R))
    (hbS : ∀ w ∈ sphere (0 : ℂ) R, b w ≠ 0)
    {C : ℝ} (hC : ∀ w ∈ closedBall (0 : ℂ) R, b w ≠ 0 → ‖a w / b w‖ ≤ C) :
    ∃ q : ℂ → ℂ, AnalyticOnNhd ℂ q (closedBall 0 R) ∧
      ∀ w ∈ closedBall (0 : ℂ) R, b w ≠ 0 → q w = a w / b w := by
  let f : ℂ → ℂ := fun w => a w / b w
  have hm : MeromorphicOn f (closedBall 0 R) :=
    fun w hw => (ha w hw).meromorphicAt.div (hb w hw).meromorphicAt
  let q := toMeromorphicNFOn f (closedBall 0 R)
  have hqa (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) R) : AnalyticAt ℂ q w := by
    have hnonneg : 0 ≤ meromorphicOrderAt f w := by
      by_cases hwi : w ∈ ball (0 : ℂ) R
      · apply meromorphicOrderAt_nonneg_of_eventually_norm_le (hm w hw)
          (C := max C 0)
        filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds (isOpen_ball.mem_nhds hwi)] with v hv
        by_cases hvb : b v = 0
        · simp only [f, hvb, div_zero, norm_zero]
          exact le_max_right _ _
        · exact (hC v (ball_subset_closedBall hv) hvb).trans (le_max_left _ _)
      · have hwS : w ∈ sphere (0 : ℂ) R := by
          rw [mem_sphere]
          exact le_antisymm (mem_closedBall.mp hw) (le_of_not_gt hwi)
        exact ((ha w hw).div (hb w hw) (hbS w hwS)).meromorphicOrderAt_nonneg
    exact ((hm w hw).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp hnonneg).congr
      (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hm hw).symm
  refine ⟨q, hqa, ?_⟩
  intro w hw hbw
  change toMeromorphicNFOn f (closedBall 0 R) w = f w
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hm hw]
  have hfa : AnalyticAt ℂ f w := (ha w hw).div (hb w hw) hbw
  exact congrFun (toMeromorphicNFAt_eq_self.mpr hfa.meromorphicNFAt) w

/-- Cauchy's integral of a locally bounded meromorphic quotient equals its
actual quotient value at the center whenever that denominator is nonzero. -/
theorem circleIntegral_quotient_eq_of_bounded
    {a b : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (ha : AnalyticOnNhd ℂ a (closedBall 0 R))
    (hb : AnalyticOnNhd ℂ b (closedBall 0 R))
    (hbS : ∀ w ∈ sphere (0 : ℂ) R, b w ≠ 0) (hb0 : b 0 ≠ 0)
    {C : ℝ} (hC : ∀ w ∈ closedBall (0 : ℂ) R, b w ≠ 0 → ‖a w / b w‖ ≤ C) :
    (∮ w in C(0, R), w⁻¹ • (a w / b w)) =
      (2 * Real.pi * Complex.I : ℂ) • (a 0 / b 0) := by
  obtain ⟨q, hq, heq⟩ := exists_analyticOnNhd_quotient_of_bounded hR ha hb hbS hC
  have h := hq.differentiableOn.circleIntegral_sub_inv_smul (mem_ball_self hR)
  simp only [sub_zero] at h
  rw [heq 0 (mem_closedBall_self hR.le) hb0] at h
  rw [← h]
  apply circleIntegral.integral_congr hR.le
  intro w hw
  dsimp only
  rw [heq w (sphere_subset_closedBall hw) (hbS w hw)]

end LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm
