/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! A nonzero analytic germ admits a complex line with isolated zeros. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Filter
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm

theorem exists_regular_direction_of_analytic_germ_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {z : E} (hf : AnalyticAt ℂ f z)
    (hne : ¬ ∀ᶠ y in 𝓝 z, f y = 0) :
    ∃ v : E, ∀ᶠ t in 𝓝[≠] (0 : ℂ), f (z + t • v) ≠ 0 := by
  obtain ⟨r, hr, hanalytic⟩ := eventually_nhds_iff_ball.mp hf.eventually_analyticAt
  obtain ⟨b, hb, hfb⟩ : ∃ b ∈ ball z (r / 2), f b ≠ 0 := by
    by_contra! h
    exact hne (eventually_nhds_iff_ball.mpr ⟨r / 2, half_pos hr, h⟩)
  let v := b - z
  have hv : ‖v‖ < r / 2 := by simpa only [v, mem_ball, dist_eq_norm] using hb
  let F : ℂ → ℂ := fun t => f (z + t • v)
  have hF : AnalyticOnNhd ℂ F (ball 0 2) := by
    intro t ht
    have htn : ‖t‖ < 2 := by simpa only [mem_ball, dist_zero_right] using ht
    have hprod : ‖t‖ * ‖v‖ < r :=
      (mul_le_mul_of_nonneg_left hv.le (norm_nonneg t)).trans_lt
        (by nlinarith)
    have htv : z + t • v ∈ ball z r := by
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul] using hprod
    have hA : AnalyticAt ℂ (fun s : ℂ => z + s • v) t := by fun_prop
    exact AnalyticAt.comp (f := fun s : ℂ => z + s • v) (hanalytic _ htv) hA
  refine ⟨v, ?_⟩
  rcases (hF 0 (by simp)).eventually_eq_zero_or_eventually_ne_zero with hzero | hnonzero
  · have heq := hF.eqOn_of_preconnected_of_eventuallyEq
      (fun _ _ => analyticAt_const) isPreconnected_ball (by simp : (0 : ℂ) ∈ ball 0 2) hzero
      (by norm_num : (1 : ℂ) ∈ ball 0 2)
    have hval : F 1 = f b := by simp only [F, v, one_smul, add_sub_cancel]
    exact (hfb (hval.symm.trans heq)).elim
  · exact hnonzero

theorem exists_regular_direction_circle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {z : E} (hf : AnalyticAt ℂ f z)
    (hne : ¬ ∀ᶠ y in 𝓝 z, f y = 0) :
    ∃ (v : E) (r : ℝ), 0 < r ∧ ∀ R : ℝ, 0 < R → R < r →
      ∀ t ∈ sphere (0 : ℂ) R, f (z + t • v) ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_regular_direction_of_analytic_germ_ne_zero hf hne
  obtain ⟨r, hr, hrv⟩ := Metric.mem_nhdsWithin_iff.mp hv
  refine ⟨v, r, hr, ?_⟩
  intro R hR hRr t ht
  have htn : ‖t‖ = R := by simpa only [mem_sphere, dist_zero_right] using ht
  apply hrv
  refine ⟨?_, ?_⟩
  · simpa only [mem_ball, dist_zero_right, htn] using hRr
  · simpa only [mem_compl_iff, mem_singleton_iff] using (norm_pos_iff.mp (htn ▸ hR))

end LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm
