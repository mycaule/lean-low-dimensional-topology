/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamilyRemainder
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.Inverse

/-! Variation of the remainder with respect to the lower polynomial coefficients. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamily


variable {d : ℕ}
local notation "V" => Fin d → ℂ

theorem remainder_at_origin {q : (V) × ℂ → ℂ} {b : Fin d → (V) → ℂ}
    (hq : AnalyticAt ℂ q 0)
    (he : ∀ᶠ z in 𝓝 (0 : (V) × ℂ),
      z.2 ^ d = (z.2 ^ d + ∑ i : Fin d, z.1 i * z.2 ^ i.val) * q z +
        ∑ i : Fin d, b i z.1 * z.2 ^ i.val) :
    (∀ i, b i 0 = 0) ∧ ∀ᶠ t in 𝓝 (0 : ℂ), q (0, t) = 1 := by
  have ht : AnalyticAt ℂ (fun t : ℂ => ((0 : V), t)) 0 := analyticAt_const.prod analyticAt_id
  have hq' : AnalyticAt ℂ (fun t : ℂ => 1 - q (0,t)) 0 :=
    analyticAt_const.sub (hq.comp_of_eq ht rfl)
  have h : ∀ᶠ t in 𝓝 (0 : ℂ), ∑ i : Fin d, b i 0 * t ^ i.val = t ^ d * (1 - q (0,t)) := by
    filter_upwards [ht.continuousAt.eventually he] with t ht'
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at ht'
    linear_combination -ht'
  obtain ⟨hb', he'⟩ := remainder_vanish hq' h
  exact ⟨hb', he'.mono fun _ h₀ => (sub_eq_zero.mp h₀).symm⟩

theorem remainder_variation (v : V) (t : ℂ)
    {q : (V) × ℂ → ℂ} {b : Fin d → (V) → ℂ}
    (hq : AnalyticAt ℂ q (0, t)) (hb : ∀ i, AnalyticAt ℂ (b i) 0) (hq1 : q (0, t) = 1)
    (he : ∀ᶠ s in 𝓝 (0 : ℂ),
      t ^ d = (t ^ d + ∑ i : Fin d, (s • v) i * t ^ i.val) * q (s • v, t) +
        ∑ i : Fin d, b i (s • v) * t ^ i.val) :
    ∑ i : Fin d, (v i + fderiv ℂ (b i) 0 v) * t ^ i.val =
      t ^ d * (-fderiv ℂ q (0,t) (v,0)) := by
  have hs : HasDerivAt (fun s : ℂ => s • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℂ)).smul_const v
  have ht : HasDerivAt (fun s : ℂ => (s • v,t)) (v,0) 0 := by
    simpa [Prod.smul_mk, Prod.mk_add_mk] using
      (((hasDerivAt_id' (0 : ℂ)).smul_const (v, (0 : ℂ))).const_add ((0 : V),t))
  have hq' : HasDerivAt (fun s : ℂ => q (s • v, t)) (fderiv ℂ q (0,t) (v,0)) 0 := by
    apply HasFDerivAt.comp_hasDerivAt (l := q) _ _ ht
    simpa using hq.differentiableAt.hasFDerivAt
  have hp (i : Fin d) : HasDerivAt (fun s : ℂ => (s • v) i * t ^ i.val)
      (v i * t ^ i.val) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).mul_const (v i)).mul_const (t ^ i.val)
  have hr (i : Fin d) : HasDerivAt (fun s : ℂ => b i (s • v) * t ^ i.val)
      (fderiv ℂ (b i) 0 v * t ^ i.val) 0 := by
    apply HasDerivAt.mul_const
    apply HasFDerivAt.comp_hasDerivAt (l := b i) _ _ hs
    simpa using (hb i).differentiableAt.hasFDerivAt
  have hp' := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hp i)).const_add (t ^ d)
  have hr' := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hr i)
  have he' := (((hp'.fun_mul hq').fun_add hr').congr_of_eventuallyEq
    (show (fun _ => t ^ d) =ᶠ[𝓝 (0 : ℂ)] _ from he)).unique (hasDerivAt_const _ _)
  simp [hq1] at he'
  simp only [add_mul, Finset.sum_add_distrib]
  linear_combination he'

end LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamily
