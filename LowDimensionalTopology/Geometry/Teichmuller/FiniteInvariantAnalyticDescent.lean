/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariantOrbitBranch

/-! Local analytic descent through polynomial coordinates, including points with nontrivial stabilizer. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariant

open MvPolynomial
variable {d m : ℕ}
local notation "E" => Fin d → ℂ
local notation "A" => Fin m → ℂ
local notation "P" => MvPolynomial (Fin d) ℂ

variable (K : Subgroup ((Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ))) [Fintype K]
variable (gen : Fin m → invariantAlgebra K)
local notation "a" => coordinates K gen

local notation "Z" => Option (Fin d) → ℂ

theorem branch_trace (x : E) (p : P) (hx : eval x p = 1)
    (hp : ∀ g : K, g.val x ≠ x → eval (g.val x) p = -1) (f : E → ℂ)
    (hinv : ∀ᶠ y in 𝓝 x, ∀ g : K, f (g.val y) = f y) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ᶠ y in 𝓝 x,
      weightedTrace K gen x 1 (branchPolys x p) (fun z => f (restore x z.2)) y +
      weightedTrace K gen x p (branchPolys x p) (fun z => f (restore x z.2) / rootArg z.2) y =
        c * f y := by
  classical
  let S := Finset.univ.filter (fun g : K => g.val x = x)
  have hpos : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  refine ⟨(S.card : ℂ) * 2, mul_ne_zero (Nat.cast_ne_zero.mpr hpos.card_pos.ne') (by norm_num), ?_⟩
  have hall := eventually_all.mpr fun g : K =>
    (g.val.continuous.continuousAt (x := x)).eventually (branch_pair hx (hp g) f)
  filter_upwards [hall, hinv] with y hy hy'
  unfold weightedTrace
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ g : K, if g.val x = x then 2 * f y else 0 := by
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [map_one, one_mul]
      have he := hy g
      rw [hy' g] at he
      exact he
    _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]

theorem invariant_factorsAt (hgen : Function.Surjective (aeval (R := ℂ) gen)) (x : E)
    (hrel : HasOrbitRelations K gen x) (f : E → ℂ) (hf : AnalyticAt ℂ f x)
    (hinv : ∀ᶠ y in 𝓝 x, ∀ g : K, f (g.val y) = f y) :
    FactorsAt K gen x f := by
  classical
  obtain ⟨p, hx, hp⟩ := orbit_sign_polynomial K x
  obtain ⟨c, hc, htrace⟩ := branch_trace K gen x p hx hp f hinv
  have hh (i : Option (Fin d)) (g : K) : eval (g.val x) (branchPolys x p i) = 0 :=
    congrFun (branchArgs_eq_zero hx (hp g)) i
  have h₁ : AnalyticAt ℂ (fun z : A × Z => f (restore x z.2)) 0 :=
    (hf.comp_of_eq (analytic_restore x) (restore_zero x)).comp_of_eq analyticAt_snd rfl
  have h₂ : AnalyticAt ℂ (fun z : A × Z => f (restore x z.2) / rootArg z.2) 0 :=
    h₁.div (analytic_rootArg.comp_of_eq analyticAt_snd rfl) (by simp)
  obtain ⟨H, hH, eH⟩ := factors_induction K gen hgen x hrel Finset.univ 1 _
    hh (by simp) _ h₁
  obtain ⟨J, hJ, eJ⟩ := factors_induction K gen hgen x hrel Finset.univ p _
    hh (by simp) _ h₂
  refine ⟨fun z => (H z + J z) / c, (hH.add hJ).div analyticAt_const hc, ?_⟩
  filter_upwards [eH, eJ, htrace] with y hy hy' he
  rw [← hy, ← hy', he, mul_div_cancel_left₀ _ hc]

end LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariant
