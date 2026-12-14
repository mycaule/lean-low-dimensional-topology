/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Normed.Module.HahnBanach

public import LowDimensionalTopology.External.LiZhongQC.Ch05.S21_UniversalTeichmuller

/-! Derivative bounds transfer to the holomorphic hull by testing scalar functions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.SteinDomain
open LiZhongQC Filter Metric
open scoped ENNReal NNReal


variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {U K : Set E} {a : E}

/-- The scalar tests use analytic functions on the given open coordinate domain. -/
def InHull (U K : Set E) (a : E) : Prop :=
  ∀ f : E → ℂ, AnalyticOnNhd ℂ f U → (∀ z ∈ K, ‖f z‖ ≤ 1) → ‖f a‖ ≤ 1


theorem InHull.norm_le (ha : InHull U K a) {G : E → Y} (hg : AnalyticOnNhd ℂ G U)
    {C : ℝ} (hC : 0 < C) (h : ∀ z ∈ K, ‖G z‖ ≤ C) : ‖G a‖ ≤ C := by
  by_cases hn : ‖G a‖ = 0
  · exact hn.le.trans hC.le
  obtain ⟨φ, hφ, he⟩ := exists_dual_vector ℂ (G a) hn
  have hh := ha (fun z => φ (G z) / (C : ℂ)) (fun z hz =>
    ((φ.analyticAt _).comp (hg z hz)).div analyticAt_const (by exact_mod_cast hC.ne')) (by
      intro z hz
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hC.le, div_le_iff₀ hC, one_mul]
      exact (φ.le_opNorm (G z)).trans (by rw [hφ, one_mul]; exact h z hz))
  rw [he, norm_div] at hh
  simpa [RCLike.norm_ofReal, Real.norm_of_nonneg hC.le, div_le_iff₀ hC] using hh

theorem InHull.derivative_bound (ha : InHull U K a) (hu : IsOpen U)
    {δ : ℝ} (hd : 0 < δ) (hK : ∀ z ∈ K, ball z δ ⊆ U)
    {F : E → Y} (hf : AnalyticOnNhd ℂ F U) (hb : ∀ z ∈ U, ‖F z‖ ≤ 3/2) :
    ‖fderiv ℂ F a‖ ≤ 3 / δ := by
  apply ha.norm_le (hf.fderiv_of_isOpen hu) (by positivity)
  intro z hz
  have hdif : DifferentiableOn ℂ F (ball z δ) := fun w hw =>
    (hf w (hK z hz hw)).differentiableAt.differentiableWithinAt
  refine Complex.norm_fderiv_le_div_of_mapsTo_ball hdif ?_ hd
  intro w hw
  rw [mem_closedBall, dist_eq_norm_sub]
  exact (norm_sub_le _ _).trans (by linarith [hb w (hK z hz hw), hb z (hK z hz (mem_ball_self hd))])

end LowDimensionalTopology.Geometry.Teichmuller.SteinDomain
