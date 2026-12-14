/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.SteinInverseRemainder

/-! Uniform local thickness via a centered analytic chart and its bounded inverse. -/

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


theorem derivative_inverse
    {F : E → Y} {G : Y → E} (hf : AnalyticOnNhd ℂ F U) (hg : DifferentiableOn ℂ G (ball 0 (1/2)))
    (hi : ∀ y ∈ ball 0 (1/2), G y ∈ U ∧ F (G y) = y) (h0 : G 0 = a) (v : Y) :
    fderiv ℂ F a (fderiv ℂ G 0 v) = v := by
  have hb : (0 : Y) ∈ ball 0 (1/2) := mem_ball_self (by norm_num)
  have he : F ∘ G =ᶠ[𝓝 (0 : Y)] id :=
    (isOpen_ball.eventually_mem hb).mono fun y hy => (hi y hy).2
  have h := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp 0 (hf _ (hi 0 hb).1).differentiableAt
    (hg.differentiableAt (isOpen_ball.mem_nhds hb)), h0, fderiv_id] at h
  exact DFunLike.congr_fun h v

theorem ball_of_sphere_bound [FiniteDimensional ℂ Y] (hu : IsOpen U) (ha : a ∈ U)
    {F : E → Y} {G : Y → E} (hf : AnalyticOnNhd ℂ F U) (hfa : F a = 0)
    (hg : DifferentiableOn ℂ G (ball 0 (1/2)))
    (hi : ∀ y ∈ ball 0 (1/2), G y ∈ U ∧ F (G y) = y)
    (hj : ∀ z ∈ U, G (F z) = z)
    {r s : ℝ} (hr : 0 < r) (hr' : r < 1/2) (hs : 0 < s)
    (hsph : ∀ y, ‖y‖ = r → s ≤ ‖G y - a‖) : ball a s ⊆ U := by
  let V := U ∩ F ⁻¹' ball 0 r
  have hv : IsOpen V := hf.continuousOn.isOpen_inter_preimage hu isOpen_ball
  have hv0 : a ∈ V := ⟨ha, by simp [hfa, hr]⟩
  have hd : closedBall (0 : Y) r ⊆ ball 0 (1/2) := closedBall_subset_ball hr'
  have hc : IsCompact (G '' closedBall 0 r) := (isCompact_closedBall _ _).image_of_continuousOn
    (hg.continuousOn.mono hd)
  have ht : closure V ⊆ G '' closedBall 0 r := by
    refine closure_minimal ?_ hc.isClosed
    exact fun z hz => ⟨F z, ball_subset_closedBall hz.2, hj _ hz.1⟩
  have hconn : IsPreconnected (ball a s) := (convex_ball a s).isPreconnected
  refine Subset.trans (hconn.subset_of_closure_inter_subset hv
    ⟨a, mem_ball_self hs, hv0⟩ ?_) inter_subset_left
  rintro z ⟨hz, hzs⟩
  obtain ⟨y, hy, rfl⟩ := ht hz
  obtain ⟨hu', he⟩ := hi _ (hd hy)
  refine ⟨hu', ?_⟩
  change F (G y) ∈ ball 0 r
  rw [he, mem_ball_zero_iff]
  refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp hy) fun heq => ?_
  rw [mem_ball, dist_eq_norm_sub] at hzs
  exact (hsph _ heq).not_gt hzs


theorem thickness [FiniteDimensional ℂ E] (hu : IsOpen U) (ha : a ∈ U) (hh : InHull U K a)
    {δ B r : ℝ} (hd : 0 < δ) (hb : 0 < B)
    (hk : ∀ z ∈ K, ball z δ ⊆ U) (hB : ∀ z ∈ U, ‖z‖ ≤ B)
    (hr : 0 < r) (hr' : r < 1/4) (hrd : 32 * B * r ≤ δ / 6)
    {F : E → Y} {G : Y → E}
    (hf : AnalyticOnNhd ℂ F U) (hbf : ∀ z ∈ U, ‖F z‖ ≤ 3/2) (hfa : F a = 0)
    (hg : DifferentiableOn ℂ G (ball 0 (1/2)))
    (hi : ∀ y ∈ ball 0 (1/2), G y ∈ U ∧ F (G y) = y)
    (hj : ∀ z ∈ U, G (F z) = z) :
    ball a (δ / 6 * r) ⊆ U := by
  have h0 : G 0 = a := by rw [← hfa, hj _ ha]
  have hD := derivative_inverse hf hg hi h0
  have hinj : Function.Injective (fderiv ℂ G 0).toLinearMap :=
    Function.LeftInverse.injective (g := fderiv ℂ F a) hD
  let : FiniteDimensional ℂ Y := FiniteDimensional.of_injective _ hinj
  refine ball_of_sphere_bound hu ha hf hfa hg hi hj hr (by linarith) (by positivity) ?_
  intro y hy
  have he := inverse_remainder hg hb (fun w hw => hB _ (hi _ hw).1) (hy.trans_lt hr')
  rw [h0, hy] at he
  have h1 := (fderiv ℂ F a).le_of_opNorm_le (hh.derivative_bound hu hd hk hf hbf)
    (fderiv ℂ G 0 y)
  rw [hD, hy] at h1
  have h2 : r * δ ≤ 3 * ‖fderiv ℂ G 0 y‖ := by
    rw [div_mul_eq_mul_div] at h1
    exact (le_div_iff₀ hd).mp h1
  have ht' := norm_sub_norm_le (fderiv ℂ G 0 y) (G y - a)
  rw [norm_sub_rev (fderiv ℂ G 0 y) (G y - a)] at ht'
  nlinarith [mul_le_mul_of_nonneg_right hrd hr.le]

end LowDimensionalTopology.Geometry.Teichmuller.SteinDomain
