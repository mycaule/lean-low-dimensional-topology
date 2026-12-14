/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# A diameter bound from total measure and a fixed small-ball lower bound

Connectedness supplies points at equally spaced distance levels from a
base point. Their small closed balls are disjoint, so finite additivity
bounds the number of levels by total measure.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Topology MeasureTheory
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Auxiliary.Measure

/-- A bound depending only on total measure, the small-ball lower bound,
and the fixed ball radius. -/
def ballPackingDistanceBound (A a r : ℝ) : ℝ :=
  3 * r * (Nat.floor (A / a) + 1 : ℕ)

theorem ballPackingDistanceBound_pos (A a : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < ballPackingDistanceBound A a r := by
  unfold ballPackingDistanceBound
  positivity

set_option maxHeartbeats 600000 in
/-- Uniform positive measure in fixed-radius balls and finite total
measure bound every distance in a connected metric space. -/
theorem dist_le_ballPackingDistanceBound
    {X : Type} [MetricSpace X] [PreconnectedSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : MeasureTheory.Measure X)
    (A a r : ℝ) (hA : 0 ≤ A) (ha : 0 < a) (hr : 0 < r)
    (htotal : μ univ ≤ ENNReal.ofReal A)
    (hball : ∀ x : X, ENNReal.ofReal a ≤ μ (closedBall x r)) (x y : X) :
    dist x y ≤ ballPackingDistanceBound A a r := by
  classical
  let N := Nat.floor (A / a) + 1
  have hN : A / a < (N : ℝ) := by
    simpa only [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (A / a)
  have hNa : A < (N : ℝ) * a := (div_lt_iff₀ ha).mp hN
  by_contra hdist
  have hdist' : 3 * r * (N : ℝ) < dist x y := by
    simpa only [ballPackingDistanceBound, N] using lt_of_not_ge hdist
  have hlevels (i : Fin N) : ∃ z : X, dist x z = 3 * r * (i.val : ℝ) := by
    have hc : Continuous (fun z : X => dist x z) := continuous_const.dist continuous_id
    have hconn : IsPreconnected (range (fun z : X => dist x z)) :=
      by simpa only [image_univ] using isPreconnected_univ.image _ hc.continuousOn
    have hmem : 3 * r * (i.val : ℝ) ∈ range (fun z : X => dist x z) := by
      apply hconn.Icc_subset (mem_range_self x) (mem_range_self y)
      constructor
      · simp only [dist_self]
        positivity
      · have hi : (i.val : ℝ) ≤ N := by exact_mod_cast i.isLt.le
        nlinarith
    exact mem_range.mp hmem
  choose c hc using hlevels
  have hseparated (i j : Fin N) (hij : i ≠ j) : 2 * r < dist (c i) (c j) := by
    have haux (i j : Fin N) (hlt : i.val < j.val) : 2 * r < dist (c i) (c j) := by
      have hstep : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (Nat.succ_le_iff.mpr hlt)
      have htri := dist_triangle x (c i) (c j)
      rw [hc i, hc j] at htri
      nlinarith
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hij (Fin.ext h)) with hlt | hgt
    · exact haux i j hlt
    · rw [dist_comm]
      exact haux j i hgt
  have hdisj : Pairwise (fun i j : Fin N => Disjoint (closedBall (c i) r) (closedBall (c j) r)) :=
    fun i j hij => closedBall_disjoint_closedBall (by linarith [hseparated i j hij])
  have hsum : (∑ i : Fin N, μ (closedBall (c i) r)) ≤ μ univ := by
    exact sum_measure_le_measure_univ
      (fun _ _ => isClosed_closedBall.measurableSet.nullMeasurableSet)
      (fun i _ j _ hij => (hdisj hij).aedisjoint)
  have hconst : (∑ _i : Fin N, ENNReal.ofReal a) = ENNReal.ofReal ((N : ℝ) * a) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
  have hbound : ENNReal.ofReal ((N : ℝ) * a) ≤ ENNReal.ofReal A := by
    rw [← hconst]
    exact (Finset.sum_le_sum (fun i _ => hball (c i))).trans (hsum.trans htotal)
  have hreal := (ENNReal.ofReal_le_ofReal_iff hA).mp hbound
  linarith

end LowDimensionalTopology.Geometry.Auxiliary.Measure
