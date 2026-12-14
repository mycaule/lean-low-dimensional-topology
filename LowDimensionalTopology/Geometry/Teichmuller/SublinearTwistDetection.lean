/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.SublinearPeriodCost
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Algebra.Order.Floor.Ring

/-! Integer shifts of a convex proper length function distinguish real twists. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
namespace LowDimensionalTopology.Geometry.Teichmuller


variable {J : Type*} [Fintype J]
local notation "T" => J → ℝ
local notation "G" => T × T

/-- Rounding the shift in each coordinate leaves an error uniformly
bounded by the largest cuff length. -/
theorem exists_twist_lattice_approximation (l : T) (hl : ∀ i, 0 < l i) (u : T) :
    ∃ k : J → ℤ, ‖(fun i => (k i : ℝ) * l i) - u‖ ≤ ‖l‖ := by
  refine ⟨fun i => ⌊u i / l i⌋, (pi_norm_le_iff_of_nonneg (norm_nonneg l)).mpr ?_⟩
  intro i
  apply le_trans _ (norm_le_pi_norm l i)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hl i), Pi.sub_apply]
  have h₁ := (le_div_iff₀ (hl i)).mp (Int.floor_le (u i / l i))
  have h₂ := (div_lt_iff₀ (hl i)).mp (Int.lt_floor_add_one (u i / l i))
  rw [abs_le]
  constructor <;> linarith [hl i]

/-- Equal values one step apart bound the cost at the later point by
the cost arbitrarily far back on the same line. -/
theorem IsSublinearCost.bound_along_equal_step
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E → ℝ} (h : IsSublinearCost q) {x v : E} (he : q x = q (x + v))
    (r : ℝ) (hr : 0 ≤ r) : r * q v ≤ q (x - r • v) + q (-(x - r • v)) := by
  have hh := h.add_le (r • (x + v)) (x - r • v)
  rw [show r • (x + v) + (x - r • v) = (r + 1) • x by rw [smul_add, add_smul, one_smul]; abel,
    h.smul (r + 1) (by linarith), h.smul r hr, ← he] at hh
  have hv := h.add_le x (-(x - r • v))
  rw [show x + -(x - r • v) = r • v by abel, h.smul r hr] at hv
  linarith

/-- If a sublinear cost is positive on all nonzero pure twists, its
samples at all integral cuff translations separate every two real twists. -/
theorem IsSublinearCost.eq_of_integral_twists
    {q : G → ℝ} (h : IsSublinearCost q) (hpos : ∀ v : T, v ≠ 0 → 0 < q (0, v))
    (l t t' : T) (hl : ∀ i, 0 < l i)
    (he : ∀ k : J → ℤ,
      q (l, fun i => t i + (k i : ℝ) * l i) = q (l, fun i => t' i + (k i : ℝ) * l i)) :
    t = t' := by
  by_contra hne
  let v : T := t' - t
  have hv : 0 < q (0, v) := hpos _ (sub_ne_zero.mpr (Ne.symm hne))
  let f := fun w : T => q (l, t + w) + q (-(l, t + w))
  have hf : Continuous f := by
    have hq := h.continuous
    unfold f
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : T) ‖l‖).bddAbove_image hf.continuousOn
  obtain ⟨m, hm⟩ := exists_nat_gt (C / q (0, v))
  obtain ⟨k, hk⟩ := exists_twist_lattice_approximation l hl ((m : ℝ) • v)
  let a : T := fun i => (k i : ℝ) * l i
  have he' : q (l, t + a) = q ((l, t + a) + (0, v)) := by
    rw [show (l, t + a) + (0, v) = (l, t' + a) by
      ext i <;> simp [v]; abel]
    exact he k
  have hf' : f (a - (m : ℝ) • v) ≤ C := hC (mem_image_of_mem f
    (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hk)))
  have hh := h.bound_along_equal_step he' (m : ℝ) (by positivity)
  rw [show (l, t + a) - (m : ℝ) • ((0, v) : G) = (l, t + (a - (m : ℝ) • v)) by
    ext i <;> simp [add_sub_assoc]] at hh
  exact (not_lt_of_ge (hh.trans hf')) ((div_lt_iff₀ hv).mp hm)

end LowDimensionalTopology.Geometry.Teichmuller
