/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredProngSheets
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalQuadraticFoliation

/-! Natural coordinates of the original smooth prong model read off on each sheet. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.Measured
open Surfaces Filter
open scoped ENNReal NNReal

open Metric


open Complex

def orderScale (m : ℕ) : ℂ := ((m : ℂ) + 2) / 2

namespace Sheet

variable {m : ℕ} (A : Sheet m)

def chart := (local_chart_of_injOn (slit_open A.k) A.analytic.continuousOn A.inj).choose

theorem source : A.chart.source = slit A.k :=
  (local_chart_of_injOn (slit_open A.k) A.analytic.continuousOn A.inj).choose_spec.1

theorem coe_chart : (A.chart : ℂ → ℂ) = A.map :=
  (local_chart_of_injOn (slit_open A.k) A.analytic.continuousOn A.inj).choose_spec.2

theorem source_ne {w : ℂ} (hw : w ∈ A.chart.source) : w ≠ 0 := by
  rw [A.source] at hw
  exact left_ne_zero_of_mul (show w * A.k⁻¹ ≠ 0 by
    simpa only [← div_eq_mul_inv] using (slitPlane_ne_zero (show w / A.k ∈ slitPlane from hw)))

theorem symm_analytic : AnalyticOnNhd ℂ A.chart.symm A.chart.target := by
  apply openPartialHomeomorph_analytic_inverse
  rw [A.coe_chart, A.source]
  exact A.analytic

theorem symm_pow {z : ℂ} (hz : z ∈ A.chart.target) :
    A.chart.symm z ^ 2 = z ^ (m + 2) := by
  have h := A.pow (A.source_ne (A.chart.map_target hz))
  rwa [← A.coe_chart, A.chart.right_inv hz, eq_comm] at h

theorem target_ne {z : ℂ} (hz : z ∈ A.chart.target) : z ≠ 0 := by
  exact fun h => pow_ne_zero 2 (A.source_ne (A.chart.map_target hz))
    ((A.symm_pow hz).trans (by rw [h, zero_pow (by omega : m + 2 ≠ 0)]))

theorem symm_deriv {z : ℂ} (hz : z ∈ A.chart.target) :
    deriv A.chart.symm z ^ 2 = orderScale m ^ 2 * z ^ m := by
  have hE : (fun x => A.chart.symm x ^ 2) =ᶠ[𝓝 z] fun x => x ^ (m + 2) :=
    (A.chart.open_target.eventually_mem hz).mono fun _ hx => A.symm_pow hx
  have h := (((A.symm_analytic z hz).differentiableAt.hasDerivAt.pow 2).unique
    ((hasDerivAt_pow (m+2) z).congr_of_eventuallyEq hE))
  norm_num at h
  apply mul_left_cancel₀ (pow_ne_zero 2 (A.source_ne (A.chart.map_target hz)))
  rw [← mul_pow]
  have he : A.chart.symm z * deriv A.chart.symm z = orderScale m * z ^ (m+1) := by
    unfold orderScale
    linear_combination h / 2
  rw [he, A.symm_pow hz]
  simp only [pow_succ]
  ring

theorem scaled_sq {z : ℂ} (hz : z ∈ A.chart.target) (b : ℂ) :
    deriv (fun x => b * A.chart.symm x / orderScale m) z ^ 2 = b ^ 2 * z ^ m := by
  have hn : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
  rw [deriv_div_const, deriv_const_mul _ (A.symm_analytic z hz).differentiableAt, div_pow,
    mul_pow, A.symm_deriv hz]
  have hd : orderScale m ≠ 0 := div_ne_zero hn two_ne_zero
  field_simp

theorem prong_key {b : ℂ} (hb : b ≠ 0) {a : OpenPartialHomeomorph ℂ ℂ}
    (ha : IsProngNaturalChart m (b ^ 2) a) {z : ℂ} (hz : z ∈ A.chart.target)
    (hza : z ∈ a.source) :
    ∃ W ∈ 𝓝 z, ∀ x ∈ W, ∀ y ∈ W,
      (a x).im = (a y).im ↔ (b * A.chart.symm x).im = (b * A.chart.symm y).im := by
  let g := fun x => b * A.chart.symm x / orderScale m
  have hg : AnalyticAt ℂ g z :=
    ((analyticAt_const.mul (A.symm_analytic z hz))).div_const
  have hsq : ∀ᶠ x in 𝓝 z,
      deriv (fun v => a v - a z) x ^ 2 = b ^ 2 * x ^ m := by
    filter_upwards [a.open_source.mem_nhds hza] with x hx
    rw [deriv_sub_const, ha.2.2 x hx]
  have hsq' : ∀ᶠ x in 𝓝 z, deriv (fun v => g v - g z) x ^ 2 = b ^ 2 * x ^ m := by
    filter_upwards [A.chart.open_target.mem_nhds hz] with x hx
    rw [deriv_sub_const]
    exact A.scaled_sq hx _
  have hη := LiZhongQC.eq25_3_natural_parameter_unique
    ((ha.2.1 z hza).sub analyticAt_const) (hg.sub analyticAt_const)
    (sub_self _) (sub_self _) hsq hsq' (mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ (A.target_ne hz)))
  have hkey (x y : ℂ) : (g x).im = (g y).im ↔
      (b * A.chart.symm x).im = (b * A.chart.symm y).im := by
    have hs : orderScale m = (((m : ℝ) + 2) / 2 : ℝ) := by simp [orderScale]
    simp only [g, hs, div_ofReal_im, div_left_inj₀ (by positivity : ((m : ℝ) + 2) / 2 ≠ 0)]
  rcases hη with h | h
  · refine ⟨_, h, fun x hx y hy => ?_⟩
    rw [← hkey]
    have hx' := congrArg Complex.im hx
    have hy' := congrArg Complex.im hy
    change (a x - a z).im = (g x - g z).im at hx'
    change (a y - a z).im = (g y - g z).im at hy'
    simp only [sub_im] at hx' hy'
    constructor <;> intro he <;> linarith
  · refine ⟨_, h, fun x hx y hy => ?_⟩
    rw [← hkey]
    have hx' := congrArg Complex.im hx
    have hy' := congrArg Complex.im hy
    change (a x - a z).im = (-(g x - g z)).im at hx'
    change (a y - a z).im = (-(g y - g z)).im at hy'
    simp only [sub_im, neg_im] at hx' hy'
    constructor <;> intro he <;> linarith

end Sheet

end LowDimensionalTopology.Geometry.Teichmuller.Measured
