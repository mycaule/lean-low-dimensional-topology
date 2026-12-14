/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariantAnalyticReduction
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Polynomial separation of an orbit point and a local analytic choice of the square root. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariant

open MvPolynomial
variable {d : ℕ}
local notation "E" => Fin d → ℂ
local notation "P" => MvPolynomial (Fin d) ℂ
local notation "Z" => Option (Fin d) → ℂ

theorem separating_polynomial (x y : E) :
    ∃ p : P, eval x p = 1 ∧ (y ≠ x → eval y p = 0) := by
  by_cases h : y = x
  · exact ⟨1, map_one _, fun hy => (hy h).elim⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  refine ⟨(X i - C (y i)) * C (x i - y i)⁻¹, ?_, fun _ => ?_⟩
  · simp [sub_ne_zero.mpr hi.symm]
  · simp

theorem orbit_sign_polynomial (K : Subgroup ((E) ≃L[ℂ] E)) [Fintype K] (x : E) :
    ∃ p : P, eval x p = 1 ∧ ∀ g : K, g.val x ≠ x → eval (g.val x) p = -1 := by
  choose q hx hy using fun g : K => separating_polynomial x (g.val x)
  refine ⟨2 * (∏ g : K, q g) - 1, ?_, ?_⟩
  · simp [hx]
    norm_num
  · intro g hg
    have hp : eval (g.val x) (∏ k : K, q k) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ g) (hy g hg)
    simp [hp]

def rootNearOne (w : ℂ) := Complex.exp (Complex.log (1 + w) / 2)

@[simp] theorem rootNearOne_zero : rootNearOne 0 = 1 := by simp [rootNearOne]

theorem analytic_rootNearOne : AnalyticAt ℂ rootNearOne 0 := by
  have h : AnalyticAt ℂ (fun w : ℂ => 1 + w) 0 := analyticAt_const.add analyticAt_id
  exact ((h.clog (by simp)).div analyticAt_const (by norm_num)).cexp

theorem rootNearOne_sign {w : ℂ} (hw : w ^ 2 = 1) :
    ∀ᶠ z in 𝓝 w, rootNearOne (z ^ 2 - 1) = w * z := by
  have he : AnalyticAt ℂ (fun z : ℂ => rootNearOne (z ^ 2 - 1)) w :=
    analytic_rootNearOne.comp_of_eq ((analyticAt_id.fun_pow 2).sub analyticAt_const)
      (by simp [hw])
  have hn : rootNearOne (w ^ 2 - 1) ≠ -(w * w) := by
    rw [← sq, hw]
    norm_num
  have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
  filter_upwards [(he.continuousAt.sub
    (show ContinuousAt (fun z : ℂ => -(w * z)) w by fun_prop)).eventually_ne (sub_ne_zero.mpr hn),
    eventually_ne_nhds hw0] with z hz hz'
  have hs : rootNearOne (z ^ 2 - 1) ^ 2 = (w * z) ^ 2 := by
    rw [rootNearOne, sq, ← Complex.exp_add, add_sub_cancel, add_halves, Complex.exp_log
      (pow_ne_zero 2 hz'), mul_pow, hw, one_mul]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_right (sub_ne_zero.mp hz)

end LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariant
