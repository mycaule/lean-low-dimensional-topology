/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamilyRemainderVariation

/-! Invertibility of the remainder derivative for a normalized distinguished series. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamily


variable {d : ℕ}
local notation "V" => Fin d → ℂ

theorem remainder_derivative {q : (V) × ℂ → ℂ} {b : Fin d → (V) → ℂ}
    (hq : AnalyticAt ℂ q 0) (hb : ∀ i, AnalyticAt ℂ (b i) 0)
    (he : ∀ᶠ z in 𝓝 (0 : (V) × ℂ),
      z.2 ^ d = (z.2 ^ d + ∑ i : Fin d, z.1 i * z.2 ^ i.val) * q z +
        ∑ i : Fin d, b i z.1 * z.2 ^ i.val) :
    (∀ i, b i 0 = 0) ∧ q 0 = 1 ∧
      HasFDerivAt (fun a => fun i => b i a) (-ContinuousLinearMap.id ℂ (V)) 0 := by
  obtain ⟨hb0, hq0⟩ := remainder_at_origin hq he
  refine ⟨hb0, hq0.self_of_nhds, ?_⟩
  have hder (v : V) (i : Fin d) : fderiv ℂ (b i) 0 v = -v i := by
    let J := ContinuousLinearMap.apply ℂ ℂ (v, (0 : ℂ))
    have ht : AnalyticAt ℂ (fun t : ℂ => ((0 : V), t)) 0 := analyticAt_const.prod analyticAt_id
    have hJ : AnalyticAt ℂ (fun t : ℂ => -fderiv ℂ q (0,t) (v,0)) 0 :=
      ((J.analyticAt _).comp (hq.fderiv.comp_of_eq ht rfl)).neg
    have hh : ∀ᶠ t in 𝓝 (0 : ℂ), ∑ j : Fin d, (v j + fderiv ℂ (b j) 0 v) * t ^ j.val =
        t ^ d * (-fderiv ℂ q (0,t) (v,0)) := by
      filter_upwards [hq0, ht.continuousAt.eventually hq.eventually_analyticAt,
        ht.continuousAt.eventually (eventually_eventually_nhds.mpr he)] with t h1 ha h
      apply remainder_variation v t ha hb h1
      have hc : Tendsto (fun s : ℂ => (s • v,t)) (𝓝 0) (𝓝 (0,t)) := by
        simpa using (show ContinuousAt (fun s : ℂ => (s • v,t)) 0 by fun_prop).tendsto
      exact hc.eventually h
    exact eq_neg_of_add_eq_zero_right ((remainder_vanish hJ hh).1 i)
  have h : ContinuousLinearMap.pi (fun i => fderiv ℂ (b i) 0) =
      -ContinuousLinearMap.id ℂ (V) := by
    ext v i
    exact hder v i
  rw [← h]
  exact hasFDerivAt_pi.mpr fun i => (hb i).differentiableAt.hasFDerivAt

end LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamily
