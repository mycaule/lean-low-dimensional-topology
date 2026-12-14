/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.ConformalClosedDiscLogIncrement
public import LowDimensionalTopology.External.LiZhongQC.DouadyEarle.Extension

/-!
# Increasing parameters of a positively winding conformal-disc boundary

The given logarithmic increment selects the increasing alternative of the
existing circle-lift theorem. The boundary map and the disc center are retained.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Metric
open scoped Real

namespace LowDimensionalTopology.Geometry.Quasiconformal
open Auxiliary.Analysis LiZhongQC

/-- A boundary parametrization with positive winding around the image of
the center has an increasing lift in the actual disc coordinates. -/
theorem conformalDiscBoundary_hasIncreasingLift
    {A : ℂ → ℂ} (hAc : ContinuousOn A (closedBall 0 1))
    (hAi : InjOn A (closedBall 0 1)) (hAd : DifferentiableOn ℂ A (ball 0 1))
    (e : Circle ≃ₜ Circle) {M : ℝ → ℂ} (hMc : ContinuousOn M (Icc 0 1))
    (hMe : ∀ t ∈ Icc (0 : ℝ) 1,
      Complex.exp (M t) = A (e (Circle.exp (2 * π * t))) - A 0)
    (hMturn : M 1 - M 0 = 2 * π * I) :
    HasIncreasingLift e := by
  obtain ⟨F, hFc, hFlift⟩ := CircleLift.exists_continuous_lift e e.continuous
  have hcoe : ∀ s : ℝ, (e (Circle.exp s) : ℂ) = Complex.exp (F s * I) := by
    intro s
    rw [← hFlift s, Circle.coe_exp]
  let β : ℝ → ℂ := fun t => (e (Circle.exp (2 * π * t)) : ℂ)
  have hβc : Continuous β := by unfold β; fun_prop
  have hβper : β 1 = β 0 := by
    have hE : Circle.exp (2 * π) = Circle.exp 0 := by
      rw [Circle.exp_eq_exp]
      exact ⟨1, by push_cast; ring⟩
    simpa only [β, mul_one, mul_zero] using congrArg (fun z => (e z : ℂ)) hE
  let L : ℝ → ℂ := fun t => (F (2 * π * t) : ℂ) * I
  have hLc : Continuous L := by unfold L; fun_prop
  have hLe : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L t) = β t :=
    fun t _ht => (hcoe (2 * π * t)).symm
  have hinc := conformalClosedDisc_logIncrement hAc hAi hAd hβc.continuousOn hβper
    (fun _ _ => Circle.norm_coe _) hLc.continuousOn hMc hLe hMe
  have hturn : F (2 * π) - F 0 = 2 * π := by
    have h := congrArg Complex.im (hinc.symm.trans hMturn)
    simpa [L] using h
  have hd0 : F (0 + 2 * π) = F 0 + ((1 : ℤ) : ℝ) * (2 * π) := by
    simp only [zero_add, Int.cast_one, one_mul]
    linarith
  have hper : ∀ s : ℝ, F (s + 2 * π) = F s + 2 * π := by
    intro s
    obtain ⟨d, hd⟩ := CircleLift.exists_deg hFlift s
    have hd1 := CircleLift.deg_unique hFc (CircleLift.exists_deg hFlift) hd hd0
    rw [hd1] at hd
    simpa only [Int.cast_one, one_mul] using hd
  have hFi : Function.Injective F := CircleLift.injective_lift e.injective hFlift
    (show (1 : ℤ) ≠ 0 by decide) (by simpa only [Int.cast_one, one_mul] using hper)
  have hmono : StrictMono F := by
    rcases CircleLift.strictMono_or_strictAnti hFc hFi with hm | ha
    · exact hm
    · have hbad := ha (show (0 : ℝ) < 2 * π by positivity)
      nlinarith [Real.pi_pos]
  exact ⟨F, hmono, hper, hcoe⟩

end LowDimensionalTopology.Geometry.Quasiconformal
