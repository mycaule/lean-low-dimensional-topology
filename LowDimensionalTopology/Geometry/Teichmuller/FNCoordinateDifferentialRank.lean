/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Tactic.FieldSimp

/-! Full rank of a length/twist differential from genuine twist velocities
and a nondegenerate length-dual pairing. The nonzero twist speeds retain
their original signs. No inverse-coordinate tangent vectors are selected. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped BigOperators
namespace LowDimensionalTopology.Geometry.Teichmuller

/-- A nondegenerate pairing, actual signed twist lifts, and their full
length-duality identity force the whole length/twist map to be onto. -/
theorem fnLinear_surjective_of_twist_length_duality
    {V : Type} [AddCommGroup V] [Module ℝ V] (n : ℕ)
    (L : V →ₗ[ℝ] (Fin n → ℝ) × (Fin n → ℝ))
    (Ω : V →ₗ[ℝ] (V → ℝ))
    (hΩ : ∀ v, (∀ w, Ω v w = 0) → v = 0)
    (u : Fin n → V) (s : Fin n → ℝ) (hs : ∀ j, s j ≠ 0)
    (hu : ∀ j, L (u j) = (0, s j • Pi.single j (1 : ℝ)))
    (hdual : ∀ j w, Ω (u j) w = (L w).1 j) : Function.Surjective L := by
  classical
  let A : V →ₗ[ℝ] (Fin n → ℝ) := (LinearMap.fst ℝ _ _).comp L
  have hvalue (p : Module.Dual ℝ (Fin n → ℝ)) (a : Fin n → ℝ) :
      p a = ∑ j, a j * p (Pi.single j (1 : ℝ)) := by
    conv_lhs => rw [pi_eq_sum_univ' a]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hAsurj : Function.Surjective A := by
    apply LinearMap.dualMap_injective_iff.mp
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro p hp
    change p = 0
    have hpv (v : V) : p ((L v).1) = 0 := by
      have hh := congrArg (fun f : Module.Dual ℝ V => f v) hp
      exact hh
    let w : V := ∑ j, p (Pi.single j (1 : ℝ)) • u j
    have hw : w = 0 := by
      apply hΩ
      intro v
      calc
        Ω w v = ∑ j, p (Pi.single j (1 : ℝ)) * (L v).1 j := by
          simp only [w, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, hdual]
        _ = p ((L v).1) := by
          rw [hvalue]
          congr 1
          funext j
          exact mul_comm _ _
        _ = 0 := hpv v
    have hcoeff (j : Fin n) : p (Pi.single j (1 : ℝ)) = 0 := by
      have hh := congrArg (fun v : V => (L v).2 j) hw
      have hc : p (Pi.single j (1 : ℝ)) * s j = 0 := by
        simpa only [w, map_sum, map_smul, hu, Prod.snd_sum, Prod.smul_snd,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true, map_zero, Prod.snd_zero, Pi.zero_apply] using hh
      exact (mul_eq_zero.mp hc).resolve_right (hs j)
    apply LinearMap.ext
    intro a
    rw [hvalue]
    simp only [hcoeff, mul_zero, Finset.sum_const_zero, LinearMap.zero_apply]
  intro y
  obtain ⟨v, hv⟩ := hAsurj y.1
  change (L v).1 = y.1 at hv
  let b : Fin n → ℝ := fun j => (y.2 j - (L v).2 j) / s j
  refine ⟨v + ∑ j, b j • u j, ?_⟩
  apply Prod.ext
  · simpa only [map_add, map_sum, map_smul, hu, Prod.fst_add, Prod.fst_sum,
      Prod.smul_fst, smul_zero, Finset.sum_const_zero, add_zero] using hv
  · funext j
    simp only [map_add, map_sum, map_smul, hu, Prod.snd_add, Prod.snd_sum,
      Prod.smul_snd, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    dsimp only [b]
    rw [div_mul_cancel₀ _ (hs j)]
    exact add_sub_cancel _ _

end LowDimensionalTopology.Geometry.Teichmuller
