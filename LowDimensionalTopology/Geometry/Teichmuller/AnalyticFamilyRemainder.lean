/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamilyDivision

/-! Uniqueness of a polynomial remainder in a one-dimensional analytic germ. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamily


private theorem remainder_vanish_punctured {d : ℕ} {b : Fin d → ℂ} {q : ℂ → ℂ}
    (hq : AnalyticAt ℂ q 0)
    (he : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∑ i : Fin d, b i * t ^ i.val = t ^ d * q t) :
    ∀ i, b i = 0 := by
  induction d with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    have h₁ : ContinuousAt (fun t : ℂ => ∑ i : Fin (n+1), b i * t ^ i.val) 0 := by fun_prop
    have h₂ : ContinuousAt (fun t : ℂ => t ^ (n+1) * q t) 0 :=
      (continuousAt_id.pow _).mul hq.continuousAt
    have h0 := tendsto_nhds_unique_of_eventuallyEq
      (h₁.continuousWithinAt (s := {(0 : ℂ)}ᶜ))
      (h₂.continuousWithinAt (s := {(0 : ℂ)}ᶜ)) he
    have hb : b 0 = 0 := by simpa [Fin.sum_univ_succ] using h0
    have h' : ∀ i : Fin n, b i.succ = 0 := by
      apply ih (b := fun i => b i.succ)
      filter_upwards [he, self_mem_nhdsWithin] with t ht ht0
      apply mul_right_cancel₀ (show t ≠ 0 from ht0)
      simpa only [Fin.sum_univ_succ, hb, zero_mul, zero_add, Fin.val_succ, pow_succ,
        Finset.sum_mul, mul_assoc, mul_comm t (q t)] using ht
    exact Fin.cases hb h'

theorem remainder_vanish {d : ℕ} {b : Fin d → ℂ} {q : ℂ → ℂ} (hq : AnalyticAt ℂ q 0)
    (he : ∀ᶠ t in 𝓝 (0 : ℂ), ∑ i : Fin d, b i * t ^ i.val = t ^ d * q t) :
    (∀ i, b i = 0) ∧ q =ᶠ[𝓝 0] (fun _ => 0) := by
  have hb := remainder_vanish_punctured hq (he.filter_mono nhdsWithin_le_nhds)
  have hz (t : ℂ) (ht : ∑ i : Fin d, b i * t ^ i.val = t ^ d * q t) (ht0 : t ≠ 0) :
      q t = 0 := by
    have h : t ^ d * q t = 0 := by simpa [hb] using ht.symm
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ht0)
  have h0 : q 0 = 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq
      (hq.continuousAt.continuousWithinAt (s := {(0 : ℂ)}ᶜ)) tendsto_const_nhds
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
    exact hz t ht ht0
  refine ⟨hb, ?_⟩
  filter_upwards [he] with t ht
  by_cases ht0 : t = 0
  · exact ht0.symm ▸ h0
  · exact hz t ht ht0

end LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamily
