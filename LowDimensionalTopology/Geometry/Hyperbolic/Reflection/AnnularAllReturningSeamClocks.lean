/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularMirrorLorentzData
public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.ActualPantsReturningClocks

/-! Returning clocks for every labelled original cuff, with the original
ordinary seam feet, literal deck word and uniform polyhedral distance model. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian

variable (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
  (hin : 1 + r < x) (hout : x + r < E)
local notation "S" => annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr
local notation "h" => annularHalfCuffLength E r x hE hr

include hin hout in
/-- All three actual returning cuff types satisfy the same precise distance
formula in their original half periods. Clock zero and time a are the two
unchanged ordinary seam feet, in the original six-foot data. -/
theorem annularSixFeet_exists_all_returning_clocks
    (K12 K23 K31 : HalfPlaneLine) (p12 p21 p23 p32 p31 p13 : ℍ)
    (h12 : (S 0).OrthogonalAt K12 p12) (h21 : (S 1).OrthogonalAt K12 p21)
    (h23 : (S 1).OrthogonalAt K23 p23) (h32 : (S 2).OrthogonalAt K23 p32)
    (h31 : (S 2).OrthogonalAt K31 p31) (h13 : (S 0).OrthogonalAt K31 p13)
    (i : Fin 3) :
    let a := h i
    let b := h (![1, 0, 0] i)
    let c := h (![2, 2, 1] i)
    let N := S (![2, 1, 0] i)
    let J := S (![0, 0, 1] i)
    let L := ![K12, K31, K23] i
    ∃ α : ℝ → ℍ, IsHGeodesicParam α ∧ range α = L.carrier ∧
      α 0 = ![p12, p13, p23] i ∧ α a = ![p21, p31, p32] i ∧
      IsHGeodesicParam (N.reflection ∘ α) ∧
      range (N.reflection ∘ α) = (reflectionProductSL N J • · : ℍ → ℍ) '' L.carrier ∧
      (∀ u v : ℝ, Real.cosh (dist (α u) (N.reflection (α v))) = Real.cosh (u - v) +
        2 * pantsReturnProfile a b c u * pantsReturnProfile a b c v) ∧
      (∀ u v : ℝ, pantsReturnDistanceModel a b c u v ≤ dist (α u) (N.reflection (α v))) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ a → ∀ u v : ℝ,
        dist (α u) (N.reflection (α v)) ≤ pantsReturnDistanceModel a b c u v + pantsReturnDistanceError ε) := by
  have hpos (j : Fin 3) := annularHalfCuffLength_pos E r x hE hr hin hout j
  obtain ⟨h01, h02, h12'⟩ := annularMirror_normalPairings E r x hE hr hin hout
  obtain ⟨ht0, ht1, ht2⟩ := annularMirror_offset_signs E r x hE hr hin
  have h10 : (S 1).normalPairing (S 0) = Real.cosh (h 0) := by
    rwa [(S 1).normalPairing_comm]
  have h20 : (S 2).normalPairing (S 0) = -Real.cosh (h 1) := by
    rwa [(S 2).normalPairing_comm]
  have h21' : (S 2).normalPairing (S 1) = Real.cosh (h 2) := by
    rwa [(S 2).normalPairing_comm]
  fin_cases i
  · apply exists_actual_pants_returning_clocks (S 0) (S 1) (S 2) K12 p12 p21
      (h 0) (h 1) (h 2) 1 1 1 h12 h21 (hpos 0) (hpos 1).le (hpos 2).le
      (by norm_num) (by norm_num) (by norm_num)
    · simpa only [one_mul] using h10
    · simpa only [one_mul] using h20
    · simpa only [one_mul] using h21'
    · rw [ht0]
      simpa only [one_mul, mul_zero, sub_zero] using ht1
  · apply exists_actual_pants_returning_clocks (S 0) (S 2) (S 1) K31 p13 p31
      (h 1) (h 0) (h 2) 1 (-1) (-1) h13 h31 (hpos 1) (hpos 0).le (hpos 2).le
      (by norm_num) (by norm_num) (by norm_num)
    · simp only [neg_one_mul, h20, neg_neg]
    · simp only [neg_one_mul, h10]
    · simp only [neg_mul_neg, one_mul, h12']
    · rw [ht0]
      simp only [neg_one_mul, mul_zero, sub_zero]
      exact neg_pos.mpr ht2
  · apply exists_actual_pants_returning_clocks (S 1) (S 2) (S 0) K23 p23 p32
      (h 2) (h 0) (h 1) (-1) (-1) 1 h23 h32 (hpos 2) (hpos 0).le (hpos 1).le
      (by norm_num) (by norm_num) (by norm_num)
    · simp only [neg_mul_neg, one_mul, h21']
    · simp only [one_mul, neg_one_mul, h01]
    · simp only [one_mul, neg_one_mul, h02, neg_neg]
    · have hh := mul_pos (Real.cosh_pos (h 2)) ht1
      simp only [neg_one_mul]
      nlinarith

end LowDimensionalTopology.Geometry.Hyperbolic
