/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Jointly analytic transverse derivatives and their actual one-variable slices. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace LowDimensionalTopology.Geometry.SeveralComplexVariables

/-- Repeated differentiation in the last original complex coordinate. -/
def scalarTransverseDeriv (f : ((Fin 1 → ℂ) × ℂ) → ℂ) :
    ℕ → ((Fin 1 → ℂ) × ℂ) → ℂ
  | 0 => f
  | k + 1 => fun z => (fderiv ℂ (scalarTransverseDeriv f k) z) (0, 1)

/-- Each transverse derivative is analytic on the original open domain. -/
theorem analyticOnNhd_scalarTransverseDeriv
    {U : Set ((Fin 1 → ℂ) × ℂ)} {f : ((Fin 1 → ℂ) × ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (k : ℕ) :
    AnalyticOnNhd ℂ (scalarTransverseDeriv f k) U := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    exact (ContinuousLinearMap.apply ℂ ℂ ((0 : Fin 1 → ℂ), (1 : ℂ))).comp_analyticOnNhd
      ih.fderiv

/-- The joint transverse derivative is the actual iterated derivative of
the slice with its first coordinate fixed. -/
theorem scalarTransverseDeriv_eq_iteratedDeriv
    {U : Set ((Fin 1 → ℂ) × ℂ)} (hU : IsOpen U)
    {f : ((Fin 1 → ℂ) × ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (k : ℕ) {a : Fin 1 → ℂ} {b : ℂ} (hab : (a, b) ∈ U) :
    scalarTransverseDeriv f k (a, b) = iteratedDeriv k (fun z => f (a, z)) b := by
  induction k generalizing a b with
  | zero => simp only [scalarTransverseDeriv, iteratedDeriv_zero]
  | succ k ih =>
    have hFD := (analyticOnNhd_scalarTransverseDeriv hf k (a, b) hab).differentiableAt.hasFDerivAt
    have hslice : HasDerivAt (fun z : ℂ => scalarTransverseDeriv f k (a, z))
        (scalarTransverseDeriv f (k + 1) (a, b)) b :=
      hFD.comp_hasDerivAt b ((hasDerivAt_const b a).prodMk (hasDerivAt_id b))
    have hnear : ∀ᶠ z in 𝓝 b, (a, z) ∈ U :=
      (continuousAt_const.prodMk continuousAt_id).eventually (hU.mem_nhds hab)
    have heq : (fun z : ℂ => scalarTransverseDeriv f k (a, z)) =ᶠ[𝓝 b]
        iteratedDeriv k (fun z => f (a, z)) := by
      filter_upwards [hnear] with z hz
      exact ih hz
    rw [iteratedDeriv_succ]
    exact hslice.deriv.symm.trans heq.deriv_eq

/-- A slice which does not vanish locally has a nonzero finite transverse
derivative, using the existing analytic-order theorem. -/
theorem exists_scalarTransverseDeriv_ne_zero
    {U : Set ((Fin 1 → ℂ) × ℂ)} (hU : IsOpen U)
    {f : ((Fin 1 → ℂ) × ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {a : Fin 1 → ℂ} {b : ℂ} (hab : (a, b) ∈ U)
    (hne : ¬∀ᶠ z in 𝓝 b, f (a, z) = 0) :
    ∃ k : ℕ, scalarTransverseDeriv f k (a, b) ≠ 0 := by
  have hslice : AnalyticAt ℂ (fun z : ℂ => f (a, z)) b :=
    (hf (a, b) hab).comp (analyticAt_const.prod analyticAt_id)
  have hfinite : analyticOrderAt (fun z : ℂ => f (a, z)) b ≠ ⊤ :=
    fun h => hne (analyticOrderAt_eq_top.mp h)
  let k := analyticOrderNatAt (fun z : ℂ => f (a, z)) b
  have horder : analyticOrderAt (fun z : ℂ => f (a, z)) b = (k : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt hfinite).symm
  have hderiv := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hslice).mp horder
  refine ⟨k, ?_⟩
  rw [scalarTransverseDeriv_eq_iteratedDeriv hU hf k hab]
  exact hderiv.2

end LowDimensionalTopology.Geometry.SeveralComplexVariables
