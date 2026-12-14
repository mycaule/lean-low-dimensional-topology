/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamilyCauchyDivision

/-! Analytic division by a polynomial family with central fibre a power of the variable. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "S" => sphere (0 : ℂ)

open Finset

theorem analytic_slices {f : E × ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ R : ℝ, R < r →
      ∀ᶠ x in 𝓝 (0 : E), DifferentiableOn ℂ (fun w => f (x, w)) (closedBall (0 : ℂ) R) := by
  obtain ⟨r, hr, h⟩ := eventually_nhds_iff_ball.mp hf.eventually_analyticAt
  refine ⟨r, hr, fun R hR => ?_⟩
  filter_upwards [ball_mem_nhds (0 : E) hr] with x hx
  intro w hw
  have hw' : (x,w) ∈ ball (0 : E × ℂ) r := by
    rw [mem_ball, Prod.dist_eq]
    exact max_lt (mem_ball.mp hx) ((mem_closedBall.mp hw).trans_lt hR)
  exact ((h _ hw').differentiableAt.comp w
    (differentiableAt_const x |>.prodMk differentiableAt_id)).differentiableWithinAt

theorem analytic_inv {R : ℝ} {F : E → C(S R, ℂ)} (hF : AnalyticAt ℂ F 0)
    (hu : IsUnit (F 0)) : AnalyticAt ℂ (fun x => Ring.inverse (F x)) 0 :=
  (analyticAt_inverse (𝕜 := ℂ) hu.unit).comp (f := F) hF

theorem analytic_division (n : ℕ) {c : ℕ → E → ℂ} (hc : ∀ i, AnalyticAt ℂ (c i) 0)
    (hp : ∀ w : ℂ, w ≠ 0 → poly n c 0 w ≠ 0) {f : E × ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ (q : E × ℂ → ℂ) (b : ℕ → E → ℂ), AnalyticAt ℂ q 0 ∧ (∀ j, AnalyticAt ℂ (b j) 0) ∧
      ∀ᶠ z in 𝓝 (0 : E × ℂ),
        f z = poly n c z.1 z.2 * q z + ∑ j ∈ range n, b j z.1 * z.2 ^ j := by
  obtain ⟨r, hr, hF⟩ := analytic_circle_family hf
  obtain ⟨s, hs, hd⟩ := analytic_slices hf
  obtain ⟨R, hR, hsmall⟩ := exists_between (lt_min hr hs)
  obtain ⟨F, ha, he⟩ := hF R hR (lt_min_iff.mp hsmall).1
  have hu : IsUnit (circlePoly (R := R) n c 0) := by
    apply isUnit_of_nonvanishing
    intro w
    rw [circlePoly_apply]
    exact hp _ (nonzero_on_circle hR w)
  let H (x : E) := F x * Ring.inverse (circlePoly n c x)
  have hG := analytic_circlePoly (R := R) n hc
  have hH : AnalyticAt ℂ H 0 := ha.fun_mul (analytic_inv hG hu)
  have hL : AnalyticAt ℂ (circleLinear R) 0 :=
    analyticAt_const.sub (analyticAt_id.fun_smul analyticAt_const)
  have hI := analytic_inv hL (circleLinear_unit (mem_ball_self hR))
  let I := cauchyMean hR
  refine ⟨fun z => I (H z.1 * Ring.inverse (circleLinear R z.2)),
    fun j x => I (H x * circleDiff n c x j), ?_, ?_, ?_⟩
  · exact (I.analyticAt _).comp
      ((hH.comp_of_eq analyticAt_fst rfl).fun_mul (hI.comp_of_eq analyticAt_snd rfl))
  · intro j
    exact (I.analyticAt _).comp (hH.fun_mul (analytic_circleDiff n hc j))
  · have hf₁ : Tendsto Prod.fst (𝓝 (0 : E × ℂ)) (𝓝 (0 : E)) := continuousAt_fst
    have hf₂ : Tendsto Prod.snd (𝓝 (0 : E × ℂ)) (𝓝 (0 : ℂ)) := continuousAt_snd
    filter_upwards [hf₁.eventually he, hf₁.eventually (hd R (lt_min_iff.mp hsmall).2),
      hf₁ (hG.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds hu)),
      hf₂ (ball_mem_nhds _ hR)] with z hz hz' hu' ht
    have h := cauchyMean_eq hR (F z.1) hz hz' (t := z.2) ht
    rw [divide_boundary n c z.1 (F z.1) hu' ht, map_add, map_smul, map_sum] at h
    refine h.symm.trans ?_
    congr 1
    exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

end LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamily
