/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariantAnalyticTrace

/-! Reduction of auxiliary polynomial arguments by repeated analytic division. -/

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

variable {ι : Type} [Fintype ι]
local notation "Z" => ι → ℂ
open AnalyticFamily

/-- Relations used to eliminate single polynomial arguments near an orbit. -/
def HasOrbitRelations (x : E) : Prop :=
  ∀ p : P, (∀ g : K, eval (g.val x) p = 0) →
    ∃ (n : ℕ) (c : ℕ → A → ℂ), (∀ i, AnalyticAt ℂ (c i) 0) ∧
      (∀ w : ℂ, w ≠ 0 → poly n c 0 w ≠ 0) ∧
        ∀ y, poly n c (a y - a x) (eval y p) = 0

omit [Fintype K] [Fintype ι] in
theorem tendsto_at_orbit (x : E) (h : ι → P)
    (hh : ∀ i, ∀ g : K, eval (g.val x) (h i) = 0) (i : ι) (g : K) :
    Tendsto (fun y : E => ((a y - a x, fun j => eval (g.val y) (h j)), eval (g.val y) (h i)))
      (𝓝 x) (𝓝 (0 : (A × Z) × ℂ)) := by
  have he (j : ι) :
      Tendsto (fun y => eval (g.val y) (h j)) (𝓝 x) (𝓝 0) := by
    rw [← hh j g]
    exact (((AnalyticOnNhd.eval_mvPolynomial (h j)) _ (mem_univ _)).continuousAt.comp
      g.val.continuous.continuousAt)
  have ha : Tendsto (fun y => a y - a x) (𝓝 x) (𝓝 0) := by
    simpa using (((coordinates_analytic K gen x (mem_univ _)).continuousAt).tendsto.sub
      (tendsto_const_nhds (x := a x)))
  exact (ha.prodMk_nhds (tendsto_pi_nhds.mpr he)).prodMk_nhds (he i)

omit [Fintype K] [Fintype ι] in
theorem tendsto_erase_at_orbit [DecidableEq ι] (x : E) (h : ι → P)
    (hh : ∀ i, ∀ g : K, eval (g.val x) (h i) = 0) (i : ι) (g : K) :
    Tendsto (fun y : E => ((a y - a x, fun j => eval (g.val y) (Function.update h i 0 j)),
      eval (g.val y) (h i))) (𝓝 x) (𝓝 (0 : (A × Z) × ℂ)) := by
  have he (j : ι) (k : K) : eval (k.val x) (Function.update h i 0 j) = 0 := by
    by_cases hj : j = i
    · simp [hj]
    · rw [Function.update_of_ne hj, hh]
  exact (continuousAt_fst.tendsto.comp (tendsto_at_orbit K gen x _ he i g)).prodMk_nhds
    (continuousAt_snd.tendsto.comp (tendsto_at_orbit K gen x h hh i g))

theorem analytic_insert [DecidableEq ι] (i : ι) :
    AnalyticAt ℂ (fun z : (A × Z) × ℂ =>
      (z.1.1, z.1.2 + z.2 • Pi.single i (1 : ℂ))) 0 :=
  (analyticAt_fst.comp analyticAt_fst).prod
    ((analyticAt_snd.comp analyticAt_fst).add (analyticAt_snd.fun_smul analyticAt_const))

theorem factors_induction (hgen : Function.Surjective (aeval (R := ℂ) gen))
    (x : E) (hrel : HasOrbitRelations K gen x) (s : Finset ι) (p : P) (h : ι → P)
    (hh : ∀ i, ∀ g : K, eval (g.val x) (h i) = 0) (hs : ∀ i ∉ s, h i = 0)
    (f : A × Z → ℂ) (hf : AnalyticAt ℂ f 0) :
    FactorsAt K gen x (weightedTrace K gen x p h f) := by
  classical
  induction s using Finset.induction_on generalizing p h f with
  | empty => exact factors_zero K gen hgen x p h (fun i => hs i (by simp)) f hf
  | @insert i s _ ih =>
    let h' := Function.update h i 0
    have hh' (j : ι) (g : K) : eval (g.val x) (h' j) = 0 := by
      by_cases hj : j = i
      · simp [h', hj]
      · rw [show h' j = h j from Function.update_of_ne hj _ _, hh]
    have hs' (j : ι) (hj : j ∉ s) : h' j = 0 := by
      by_cases he : j = i
      · simp [h', he]
      · rw [show h' j = h j from Function.update_of_ne he _ _, hs j (by simp [he, hj])]
    obtain ⟨n, c, hc, hp, hz⟩ := hrel _ (hh i)
    let f' (z : (A × Z) × ℂ) := f (z.1.1, z.1.2 + z.2 • Pi.single i (1 : ℂ))
    have hf' : AnalyticAt ℂ f' 0 :=
      hf.comp_of_eq (analytic_insert i) (by simp)
    let c' (j : ℕ) (z : A × Z) := c j z.1
    have hc' (j : ℕ) : AnalyticAt ℂ (c' j) 0 := (hc j).comp_of_eq analyticAt_fst rfl
    obtain ⟨q, b, _, hb, hdiv⟩ := analytic_division n hc' hp hf'
    have ht (j : ℕ) := ih (p * h i ^ j) h' hh' hs' (b j) (hb j)
    apply (FactorsAt.sum (Finset.range n) _ ht).congr
    have hnear := eventually_all.mpr fun g : K =>
      (tendsto_erase_at_orbit K gen x h hh i g).eventually hdiv
    filter_upwards [hnear] with y hy
    unfold weightedTrace
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    have hi : (fun j => eval (g.val y) (h' j)) +
        eval (g.val y) (h i) • Pi.single i (1 : ℂ) = fun j => eval (g.val y) (h j) := by
      ext j
      by_cases hj : j = i
      · simp [hj, h']
      · simp [h', Function.update_of_ne hj, Pi.single_eq_of_ne hj]
    have hpoly : poly n c' (a y - a x, fun j => eval (g.val y) (h' j)) (eval (g.val y) (h i))
        = 0 := by
      have h0 := hz (g.val y)
      rw [coordinates_orbit] at h0
      exact h0
    have he := hy g
    dsimp only [f'] at he
    rw [hpoly, zero_mul, zero_add, hi] at he
    rw [he, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, mul_assoc, mul_comm (eval (g.val y) (h i) ^ j)]

end LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariant
