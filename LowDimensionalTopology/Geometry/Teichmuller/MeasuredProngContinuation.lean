/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredProngModelProfiles

/-! Comparison of inverse branches along radial segments. -/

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

namespace Sheet

variable {m : ℕ} {A B : Sheet m} {d : ℝ}

instance finite (m : ℕ) : Finite (Sheet m) := by
  classical
  let S : Finset ℝ := {1, -1}
  let T : (↥S × ↥S) → Finset ℂ := fun k => Polynomial.nthRootsFinset (m + 2)
    ((Complex.mk k.1.val k.2.val) ^ 2)
  let F : Sheet m → (Σ k, ↥(T k)) := fun A =>
    ⟨(⟨A.k.re, by simpa [S] using A.real⟩, ⟨A.k.im, by simpa [S] using A.imag⟩),
      ⟨A.c, (Polynomial.mem_nthRootsFinset (by omega : 0 < m + 2) _).mpr A.power⟩⟩
  refine Finite.of_injective F ?_
  intro A B he
  have hre : A.k.re = B.k.re := congrArg (fun z => z.1.1.val) he
  have him : A.k.im = B.k.im := congrArg (fun z => z.1.2.val) he
  have hc : A.c = B.c := congrArg (fun z => z.2.val) he
  have hk := Complex.ext hre him
  cases A
  cases B
  simp_all

theorem map_ne (A : Sheet m) (w : ℂ) : A.map w ≠ 0 := mul_ne_zero A.c_ne (exp_ne_zero _)

theorem compare_on {u v : ℝ → ℂ} {J : Set ℝ} (hJ : IsPreconnected J)
    (hu : ContinuousOn u J) (hv : ContinuousOn v J)
    (hA : MapsTo u J A.sector) (hB : MapsTo v J B.sector)
    (hp : ∀ t ∈ J, u t ^ 2 = v t ^ 2)
    {s : ℝ} (hs : s ∈ J) (h : A.map (u s) = B.map (v s)) :
    ∀ t ∈ J, A.map (u t) = B.map (v t) := by
  have hc := (A.analytic.continuousOn.comp hu (fun _ ht => A.sector_slit (hA ht))).div
    (B.analytic.continuousOn.comp hv (fun _ ht => B.sector_slit (hB ht))) (fun _ _ => B.map_ne _)
  have hr : ∀ t ∈ J, (A.map (u t) / B.map (v t)) ^ (m + 2) = 1 := by
    intro t ht
    rw [div_pow, A.pow (A.sector_ne (hA ht)), B.pow (B.sector_ne (hB ht)), hp t ht,
      div_self (pow_ne_zero _ (B.sector_ne (hB ht)))]
  intro t ht
  have he := LiZhongQC.s26v_b_root_const hJ hc (by omega : 0 < m + 2) hr ht hs
  change A.map (u t) / B.map (v t) = A.map (u s) / B.map (v s) at he
  rw [h, div_self (B.map_ne _)] at he
  exact (div_eq_one_iff_eq (B.map_ne _)).mp he

end Sheet

end LowDimensionalTopology.Geometry.Teichmuller.Measured
