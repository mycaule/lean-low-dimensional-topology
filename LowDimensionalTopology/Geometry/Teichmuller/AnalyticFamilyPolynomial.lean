/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamilyRatio
public import Mathlib.Algebra.Ring.GeomSum

/-! Polynomial families in one distinguished variable and their divided differences. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "S" => sphere (0 : ℂ)

open Finset

theorem analytic_sum {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (s : Finset ι) {f : ι → E → F} {y : E} (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) y) :
    AnalyticAt ℂ (fun x => ∑ i ∈ s, f i x) y := by
  convert s.analyticAt_sum hf using 1
  ext x
  rw [Finset.sum_apply]

def poly (n : ℕ) (c : ℕ → E → ℂ) (x : E) (t : ℂ) : ℂ :=
  ∑ i ∈ range (n + 1), c i x * t ^ i

def diffCoeff (n : ℕ) (c : ℕ → E → ℂ) (x : E) (j : ℕ) (w : ℂ) : ℂ :=
  ∑ i ∈ range (n + 1), if j < i then c i x * w ^ (i - 1 - j) else 0

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem poly_sub (n : ℕ) (c : ℕ → E → ℂ) (x : E) (w t : ℂ) :
    (∑ j ∈ range n, t ^ j * diffCoeff n c x j w) * (w - t) =
      poly n c x w - poly n c x t := by
  simp only [poly, diffCoeff, mul_sum]
  rw [sum_comm, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [← sum_subset (range_mono hi') (fun j _ hj => by
    rw [ite_eq_right (mt Finset.mem_range.mpr hj), mul_zero])]
  have hs : (∑ j ∈ range i, t ^ j * (if j < i then c i x * w ^ (i - 1 - j) else 0)) =
      c i x * ∑ j ∈ range i, t ^ j * w ^ (i - 1 - j) := by
    rw [mul_sum]
    exact sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_range.mp hj)]; ring
  rw [hs, mul_assoc, ← neg_sub t w, mul_neg, geom_sum₂_mul]
  ring

variable {R : ℝ}

def circleVar (R : ℝ) : C(S R, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩

def circlePoly (n : ℕ) (c : ℕ → E → ℂ) (x : E) : C(S R, ℂ) :=
  ∑ i ∈ range (n + 1), c i x • circleVar R ^ i

def circleDiff (n : ℕ) (c : ℕ → E → ℂ) (x : E) (j : ℕ) : C(S R, ℂ) :=
  ∑ i ∈ range (n + 1), c i x • (if j < i then circleVar R ^ (i - 1 - j) else 0)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem circlePoly_apply (n : ℕ) (c : ℕ → E → ℂ) (x : E) (w : S R) :
    circlePoly n c x w = poly n c x w := by
  simp only [poly, circlePoly, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    smul_eq_mul, ContinuousMap.pow_apply, circleVar, ContinuousMap.coe_mk]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem circleDiff_apply (n : ℕ) (c : ℕ → E → ℂ) (x : E) (j : ℕ) (w : S R) :
    circleDiff n c x j w = diffCoeff n c x j w := by
  rw [circleDiff, ContinuousMap.sum_apply, diffCoeff]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp [circleVar]

theorem analytic_circlePoly (n : ℕ) {c : ℕ → E → ℂ} (hc : ∀ i, AnalyticAt ℂ (c i) 0) :
    AnalyticAt ℂ (circlePoly (R := R) n c) 0 :=
  analytic_sum _ fun i _ => (hc i).fun_smul analyticAt_const

theorem analytic_circleDiff (n : ℕ) {c : ℕ → E → ℂ} (hc : ∀ i, AnalyticAt ℂ (c i) 0)
    (j : ℕ) : AnalyticAt ℂ (fun x => circleDiff (R := R) n c x j) 0 :=
  analytic_sum _ fun i _ => (hc i).fun_smul analyticAt_const

end LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamily
