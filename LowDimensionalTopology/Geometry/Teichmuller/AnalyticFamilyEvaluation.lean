/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamilyContinuousMap

/-! Uniform analytic evaluation along continuous families, with one radius for all parameter spaces. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamily


variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

private theorem hh {r : ℝ≥0} {X : Type*} [NormedAddCommGroup X] {x : X}
    (hx : x ∈ ball (0 : X) (r : ℝ)) : edist x 0 < (r : ℝ≥0∞) := by
  rw [edist_dist, ENNReal.ofReal_lt_coe_iff dist_nonneg]
  exact hx

theorem exists_analytic_evaluation {f : E → Y} (hf : AnalyticAt ℂ f 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ (K : Type) [TopologicalSpace K] [CompactSpace K],
      ∃ F : C(K, E) → C(K, Y), AnalyticOnNhd ℂ F (ball 0 r) ∧
        ∀ x ∈ ball (0 : C(K, E)) r, ∀ k, F x k = f (x k) := by
  obtain ⟨p, R, hp⟩ := hf
  obtain ⟨r, hr, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (ENNReal.coe_pos.mp hr)
  refine ⟨r, hr', ?_⟩
  intro K _ _
  let q := onContinuousMaps (K := K) p
  have hqr : (r : ℝ≥0∞) ≤ q.radius :=
    radius_onContinuousMaps p (hrR.trans_le hp.r_le)
  have hq := q.hasFPowerSeriesOnBall (hr.trans_le hqr)
  refine ⟨q.sum, fun x hx => hq.analyticOnNhd x ((hh (x := x) hx).trans_le hqr), ?_⟩
  intro x hx k
  have hk : x k ∈ ball (0 : E) (r : ℝ) := by
    rw [mem_ball, dist_zero_right] at hx ⊢
    exact (x.norm_coe_le_norm k).trans_lt hx
  have h1 := hp.hasSum_sub (y := x k) ((hh (x := x k) hk).trans hrR)
  have h2 := (ContinuousMap.evalCLM ℂ k).hasSum
    (hq.hasSum_sub (y := x) ((hh (x := x) hx).trans_le hqr))
  simp only [sub_zero] at h1 h2
  exact (HasSum.unique h2 (by exact h1))

end LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamily
