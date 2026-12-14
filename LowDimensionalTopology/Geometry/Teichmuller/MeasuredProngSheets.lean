/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredRegularProductChart

/-! The analytic inverse branches on the overlapping sectors of a prong. -/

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
open scoped Real

def opening (m : ℕ) : ℝ := 2 / (m + 2 : ℝ)
def liftLog (m : ℕ) (w : ℂ) := log w * (opening m : ℂ)

theorem opening_bounds (m : ℕ) : 0 < opening m ∧ opening m ≤ 1 := by
  unfold opening
  exact ⟨by positivity, (div_le_one (by positivity : (0 : ℝ) < m + 2)).mpr (by simp)⟩

theorem liftLog_bounds (m : ℕ) (w : ℂ) : -π < (liftLog m w).im ∧ (liftLog m w).im ≤ π := by
  rw [liftLog, mul_im, ofReal_im, ofReal_re, mul_zero, zero_add, log_im]
  obtain ⟨hp, hl⟩ := opening_bounds m
  constructor
  · nlinarith [mul_lt_mul_of_pos_right (neg_pi_lt_arg w) hp, Real.pi_pos]
  · nlinarith [mul_le_mul_of_nonneg_right (arg_le_pi w) hp.le, Real.pi_pos]

theorem liftLog_pow (m : ℕ) {w : ℂ} (hw : w ≠ 0) :
    exp (liftLog m w) ^ (m + 2) = w ^ 2 := by
  have h : ((m + 2 : ℕ) : ℂ) * liftLog m w = (↑(2 : ℕ) : ℂ) * log w := by
    unfold liftLog opening
    push_cast
    have hn : (m : ℂ) + 2 ≠ 0 := by
      exact_mod_cast (show (m : ℕ) + 2 ≠ 0 by omega)
    field_simp
  rw [← exp_nat_mul, h, exp_nat_mul, exp_log hw]

theorem liftLog_inj (m : ℕ) {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ 0)
    (h : exp (liftLog m w) = exp (liftLog m z)) : w = z := by
  have h' := exp_inj_of_neg_pi_lt_of_le_pi (liftLog_bounds m w).1 (liftLog_bounds m w).2
    (liftLog_bounds m z).1 (liftLog_bounds m z).2 h
  have he : log w = log z := mul_right_cancel₀
    (ofReal_ne_zero.mpr (opening_bounds m).1.ne') h'
  rw [← exp_log hw, he, exp_log hz]

def sheet (m : ℕ) (k c w : ℂ) := c * exp (liftLog m (w / k))

def slit (k : ℂ) := {z : ℂ | z / k ∈ slitPlane}

theorem slit_open (k : ℂ) : IsOpen (slit k) :=
  isOpen_slitPlane.preimage (continuous_id.div_const _)

theorem sheet_analytic (m : ℕ) (k c : ℂ) : AnalyticOnNhd ℂ (sheet m k c) (slit k) := by
  intro z hz
  have hlog : AnalyticAt ℂ (fun w : ℂ => log (w / k)) z :=
    (show AnalyticAt ℂ (fun w : ℂ => w / k) z from analyticAt_id.div_const).clog hz
  exact analyticAt_const.mul (hlog.mul analyticAt_const).cexp

structure Sheet (m : ℕ) where
  k : ℂ
  c : ℂ
  real : k.re = 1 ∨ k.re = -1
  imag : k.im = 1 ∨ k.im = -1
  power : c ^ (m + 2) = k ^ 2

namespace Sheet

variable {m : ℕ} (A : Sheet m)

def map : ℂ → ℂ := sheet m A.k A.c

theorem k_ne : A.k ≠ 0 := by
  have h := A.real
  rintro e
  simp [e] at h

theorem c_ne : A.c ≠ 0 := by
  intro hc
  have h := A.power
  rw [hc, zero_pow (by omega : m + 2 ≠ 0)] at h
  exact pow_ne_zero _ A.k_ne h.symm

theorem analytic : AnalyticOnNhd ℂ A.map (slit A.k) := sheet_analytic _ _ _

theorem pow {w : ℂ} (hw : w ≠ 0) : A.map w ^ (m + 2) = w ^ 2 := by
  rw [map, sheet, mul_pow, liftLog_pow m (div_ne_zero hw A.k_ne), A.power, ← mul_pow,
    mul_div_cancel₀ _ A.k_ne]

theorem inj : InjOn A.map (slit A.k) := by
  intro w hw z hz he
  exact (div_left_inj₀ A.k_ne).mp (liftLog_inj m (slitPlane_ne_zero hw)
    (slitPlane_ne_zero hz) (mul_left_cancel₀ A.c_ne he))

theorem exists_at (m : ℕ) {w z k : ℂ} (hw : w ≠ 0) (hz : z ^ (m + 2) = w ^ 2)
    (hr : k.re = 1 ∨ k.re = -1) (hi : k.im = 1 ∨ k.im = -1) :
    ∃ A : Sheet m, A.k = k ∧ A.map w = z := by
  have hk : k ≠ 0 := by rintro e; simp [e] at hr
  let c := z / exp (liftLog m (w / k))
  have hc : c ^ (m + 2) = k ^ 2 := by
    unfold c
    rw [div_pow, hz, liftLog_pow m (div_ne_zero hw hk), ← div_pow]
    field_simp
  exact ⟨⟨k, c, hr, hi, hc⟩, rfl, div_mul_cancel₀ _ (exp_ne_zero _)⟩

end Sheet


end LowDimensionalTopology.Geometry.Teichmuller.Measured
