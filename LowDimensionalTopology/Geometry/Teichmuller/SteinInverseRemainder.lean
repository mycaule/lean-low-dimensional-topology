/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.SteinHullDerivative

/-! A uniform quadratic error for inverse charts on a fixed complex ball. -/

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


theorem inverse_remainder {G : Y → E} (hg : DifferentiableOn ℂ G (ball 0 (1/2)))
    {B : ℝ} (hb : 0 < B) (hG : ∀ w ∈ ball (0 : Y) (1/2), ‖G w‖ ≤ B)
    {y : Y} (hy : ‖y‖ < 1/4) :
    ‖G y - G 0 - fderiv ℂ G 0 y‖ ≤ 32 * B * ‖y‖ ^ 2 := by
  by_cases hzero : y = 0
  · simp [hzero]
  let r := (‖y‖ : ℂ)
  have hr : ‖r‖ = ‖y‖ := by simp [r]
  have hr0 : r ≠ 0 := by simp [r, hzero]
  let v := r⁻¹ • y
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, hr, hzero]
  have he : r • v = y := smul_inv_smul₀ hr0 _
  let D := fderiv ℂ G 0
  let w := G y - G 0 - D y
  by_cases hw : ‖w‖ = 0
  · change ‖w‖ ≤ _
    rw [hw]
    positivity
  obtain ⟨φ, hφ, hφw⟩ := exists_dual_vector ℂ w hw
  let f (z : ℂ) := z • v
  have hf (z : ℂ) : HasDerivAt f v z := by
    simpa [f] using! (hasDerivAt_id' z).smul_const v
  have hfit : MapsTo f (ball (0 : ℂ) (1/2)) (ball 0 (1/2)) := by
    intro z hz
    simpa [mem_ball_zero_iff, f, norm_smul, hv] using hz
  let g := φ ∘ G ∘ f
  have hgd : DifferentiableOn ℂ g (ball 0 (1/2)) :=
    φ.differentiable.comp_differentiableOn (hg.comp (fun z _ =>
      (hf z).differentiableAt.differentiableWithinAt) hfit)
  have hgb (z : ℂ) (hz : z ∈ ball 0 (1/2)) : ‖g z‖ ≤ B :=
    (φ.le_opNorm _).trans (by rw [hφ, one_mul]; exact hG _ (hfit hz))
  have hfd : HasFDerivAt G D (f 0) := by
    have hd : HasFDerivAt G D 0 :=
      (hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))).hasFDerivAt
    simpa [f] using hd
  have hdg : HasDerivAt g (φ (D v)) 0 :=
    φ.hasFDerivAt.comp_hasDerivAt 0 (hfd.comp_hasDerivAt 0 (hf 0))
  have ht := bB_h0_taylor_le (ε := 1/2) (c := 0) (by norm_num) hgd hgb
    (h := r) (by rw [hr]; linarith)
  have heq : g (0 + r) - g 0 - r * deriv g 0 = φ w := by
    rw [hdg.deriv, zero_add]
    have hdy : D y = r • D v := (congrArg D he.symm).trans (map_smul _ _ _)
    simp only [g, Function.comp_apply, f, zero_smul, he, w, map_sub, hdy, map_smul, smul_eq_mul]
  rw [heq, hφw, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), hr] at ht
  change ‖w‖ ≤ _
  convert ht using 1
  ring

end LowDimensionalTopology.Geometry.Teichmuller.SteinDomain
