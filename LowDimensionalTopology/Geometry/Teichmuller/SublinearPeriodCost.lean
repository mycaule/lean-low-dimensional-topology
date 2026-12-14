/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Positive homogeneous convex costs and infima over auxiliary clock parameters. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
namespace LowDimensionalTopology.Geometry.Teichmuller

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A nonnegative sublinear function. Reversing a real twist need not
preserve the cost, so no symmetry is imposed. -/
structure IsSublinearCost (q : E → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ q x
  add_le : ∀ x y, q (x + y) ≤ q x + q y
  smul : ∀ (r : ℝ), 0 ≤ r → ∀ x, q (r • x) = r * q x

namespace IsSublinearCost

variable {q : E → ℝ}

theorem convexOn (h : IsSublinearCost q) : ConvexOn ℝ univ q := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  exact (h.add_le _ _).trans (by rw [h.smul a ha, h.smul b hb]; exact le_rfl)

theorem continuous [FiniteDimensional ℝ E] (h : IsSublinearCost q) : Continuous q :=
  continuousOn_univ.mp (h.convexOn.continuousOn isOpen_univ)

theorem zero (h : IsSublinearCost q) : q 0 = 0 := by
  simpa only [zero_smul, zero_mul] using h.smul 0 le_rfl (0 : E)

theorem comp (h : IsSublinearCost q) (f : V →ₗ[ℝ] E) :
    IsSublinearCost (fun y => q (f y)) :=
  ⟨fun _ => h.nonneg _, fun x y => by rw [map_add]; exact h.add_le _ _,
    fun r hr x => by rw [map_smul, h.smul r hr]⟩

theorem sum {ι : Type*} (F : Finset ι) {v : ι → E → ℝ}
    (h : ∀ i ∈ F, IsSublinearCost (v i)) : IsSublinearCost (fun x => ∑ i ∈ F, v i x) := by
  refine ⟨fun _ => Finset.sum_nonneg fun i hi => (h i hi).nonneg _, ?_, ?_⟩
  · intro x y
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi => (h i hi).add_le x y
  · intro r hr x
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => (h i hi).smul r hr x

variable {p : E × V → ℝ}

/-- The cost of an optimal closed chain, allowing every intermediate
parameter to vary. No compactness of the clock space is assumed. -/
def minimumCost (p : E × V → ℝ) (x : E) : ℝ := ⨅ w : V, p (x, w)

theorem minimumCost_le (h : IsSublinearCost p) (x : E) (w : V) :
    minimumCost p x ≤ p (x, w) :=
  ciInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact h.nonneg _⟩ w

/-- Partial minimization respects sublinearity. -/
theorem minimumCost_sublinear (h : IsSublinearCost p) : IsSublinearCost (minimumCost p) := by
  refine ⟨fun x => le_ciInf fun v => h.nonneg (x, v), ?_, ?_⟩
  · intro x y
    apply le_ciInf_add
    intro u
    rw [add_comm (p (x, u))]
    apply le_ciInf_add
    intro v
    rw [add_comm (p (y, v))]
    exact (h.minimumCost_le _ (u + v)).trans (h.add_le (x, u) (y, v))
  · have hc (r : ℝ) (hr : 0 < r) (x : E) : minimumCost p (r • x) ≤ r * minimumCost p x := by
      rw [mul_comm, ← div_le_iff₀ hr]
      apply le_ciInf
      intro w
      rw [div_le_iff₀ hr, mul_comm]
      exact (h.minimumCost_le _ (r • w)).trans_eq (h.smul r hr.le (x, w))
    intro r hr x
    rcases hr.eq_or_lt with he | hpos
    · subst r
      rw [zero_smul, zero_mul]
      exact le_antisymm ((h.minimumCost_le 0 0).trans_eq h.zero) (le_ciInf fun _ => h.nonneg _)
    refine le_antisymm (hc _ hpos _) ?_
    have hh := hc _ (inv_pos.mpr hpos) (r • x)
    rw [inv_smul_smul₀ hpos.ne', inv_mul_eq_div, le_div_iff₀ hpos, mul_comm] at hh
    exact hh

end IsSublinearCost

end LowDimensionalTopology.Geometry.Teichmuller
