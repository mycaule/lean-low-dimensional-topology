/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticGermPrimeChain
public import Mathlib.RingTheory.KrullDimension.Basic

/-! Factoring an analytic germ vanishing at its center through the centered coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal


variable {n : ℕ} (z : Fin n → ℂ)

theorem factor_centered {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {x : Y} {f : Y → ℂ} (hf : AnalyticAt ℂ f x) :
    ∃ g : Y → Y →L[ℂ] ℂ, AnalyticAt ℂ g x ∧
      ∀ᶠ y in 𝓝 x, f y = f x + g y (y - x) := by
  obtain ⟨p, r, hp⟩ := hf
  have hpos : 0 < p.shift.radius := by rw [p.radius_shift]; exact hp.r_pos.trans_le hp.r_le
  have hq := p.shift.hasFPowerSeriesOnBall hpos
  let g := fun y => p.shift.sum (y - x)
  have ht : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun y => y - x) := by fun_prop
    simpa only [sub_self] using hc.tendsto x
  refine ⟨g, ?_, ?_⟩
  · have ha : AnalyticAt ℂ p.shift.sum (x - x) := by
      rw [sub_self]
      exact hq.analyticAt
    exact ha.comp (f := fun y => y - x) (analyticAt_id.sub analyticAt_const)
  filter_upwards [hp.eventually_hasSum_sub, ht.eventually hq.eventually_hasSum] with y hy hg
  have he := (ContinuousLinearMap.apply ℂ ℂ (y - x)).hasSum hg
  have hk : HasSum (fun i => p (i + 1) (fun _ => y - x)) (g y (y - x)) := by
    have hs (m : ℕ) : Fin.snoc (α := fun _ : Fin (m+1) => Y) (fun _ => y - x) (y - x) =
        fun _ => y - x := by
      ext i
      cases i using Fin.lastCases <;> simp
    simpa only [g, FormalMultilinearSeries.shift, ContinuousLinearMap.apply_apply,
      ContinuousMultilinearMap.curryRight_apply, hs, zero_add] using he
  have h' := HasSum.zero_add (f := fun i => p i (fun _ => y - x)) hk
  rw [hp.coeff_zero] at h'
  exact hy.unique h'

theorem factor_centered_coordinates {f : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f z) (h0 : f z = 0) :
    ∃ g : Fin n → (Fin n → ℂ) → ℂ, (∀ i, AnalyticAt ℂ (g i) z) ∧
      ∀ᶠ y in 𝓝 z, f y = ∑ i, g i y * (y i - z i) := by
  obtain ⟨g, hg, h⟩ := factor_centered hf
  let b : Fin n → Fin n → ℂ := fun i => Pi.single i 1
  refine ⟨fun i y => g y (b i), fun i =>
    ((ContinuousLinearMap.apply ℂ ℂ (b i)).analyticAt (g z)).comp hg, ?_⟩
  filter_upwards [h] with y hy
  have he : y - z = ∑ i : Fin n, (y i - z i) • b i := by
    funext j
    simp [Finset.sum_apply, b, Pi.single_apply]
  rw [hy, h0, zero_add, he, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

end LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm
