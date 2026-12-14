/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularClockHolonomy
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Products.SignedTwistFrames
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Products.TwistNormalizerWord
public import Mathlib.Data.List.Range

/-! The actual signed finite angular-crossing product has length slope equal to its crossing count. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped OnePoint

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Hyperbolic Fuchsian Mobius
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- The actual signed crossing product equals the positive unit-speed word
in the individually oriented original axis frames. -/
theorem crossingTwistProduct_eq_orientedWord (A : ℕ → Deck) (v : ℕ → ℝ)
    (D : Deck) (n : ℕ) (hv : ∀ i, 1 ≤ i → i ≤ n → v i = 1 / 2 ∨ v i = -(1 / 2)) (t : ℝ) :
    crossingTwistProduct A v t n * D =
      conjugatedTwistWord ((List.range n).map fun i => orientedTwistFrame (A (i + 1)) (v (i + 1))) D t := by
  unfold crossingTwistProduct conjugatedTwistWord
  rw [List.map_map]
  congr 1
  apply congrArg List.prod
  apply List.map_congr_left
  intro i hi
  dsimp only [Function.comp_def, axisTwistMatrix]
  exact (orientedTwistFrame_translation (A (i + 1)) (v (i + 1)) t
    (hv _ (by omega) (by have := List.mem_range.mp hi; omega))).symm

private theorem orientedCrossingFrames_chain
    (A : ℕ → Deck) (v : ℕ → ℝ) (D : Deck) (n : ℕ) (hn : 0 < n)
    (hAn : A n = D * A 0) (hvn : v n = v 0)
    (hdis : ∀ i, i ≤ n → ∀ j, j ≤ n → i ≠ j →
      ((HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ (A i))).HDisjoint
      ((HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ (A j)))) :
    (((List.range n).map fun i => orientedTwistFrame (A (i + 1)) (v (i + 1))) ++
      [D * orientedTwistFrame (A 1) (v 1)]).IsChain (fun U V =>
        (realSLMobius V).val ∞ ≠ (realSLMobius U).val ((0 : ℂ) : ExtendedComplex)) := by
  let Q : ℕ → Deck := fun i => orientedTwistFrame (A i) (v i)
  let f : ℕ → Deck := fun i => if i < n then Q (i + 1) else D * Q 1
  have hperiod : Q n = D * Q 0 := by
    dsimp only [Q]
    rw [hAn, hvn, orientedTwistFrame_mul_left]
  have hlast : (realSLMobius (D * Q 1)).val ∞ ≠
      (realSLMobius (Q n)).val ((0 : ℂ) : ExtendedComplex) := by
    rw [hperiod, map_mul, map_mul]
    change (realSLMobius D).val ((realSLMobius (Q 1)).val ∞) ≠
      (realSLMobius D).val ((realSLMobius (Q 0)).val (0 : ℂ))
    apply (realSLMobius D).val.injective.ne
    exact orientedTwistFrame_endpoints_ne_of_hDisjoint (A 0) (A 1) (v 0) (v 1)
      (hdis 0 (by omega) 1 (by omega) (by omega))
  have hmap : (List.range (n + 1)).map f =
      ((List.range n).map fun i => Q (i + 1)) ++ [D * Q 1] := by
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    change (List.map f (List.range n)) ++ [if n < n then Q (n + 1) else D * Q 1] = _
    rw [ite_eq_right (lt_irrefl n)]
    congr 1
    apply List.map_congr_left
    intro i hi
    exact ite_eq_left (List.mem_range.mp hi)
  rw [← hmap, List.isChain_map, List.isChain_range_succ]
  intro i hi
  change (realSLMobius (f (i + 1))).val ∞ ≠ (realSLMobius (f i)).val (0 : ℂ)
  dsimp only [f]
  rw [ite_eq_left hi]
  by_cases hs : i + 1 < n
  · rw [ite_eq_left hs]
    exact orientedTwistFrame_endpoints_ne_of_hDisjoint (A (i + 1)) (A (i + 1 + 1))
      (v (i + 1)) (v (i + 1 + 1)) (hdis _ (by omega) _ (by omega) (by omega))
  · rw [ite_eq_right hs]
    have he : i + 1 = n := by omega
    rw [he]
    exact hlast

/-- Each genuine crossing, with its actual half-speed sign, contributes one
to the asymptotic translation length. The repeated final frame and sign
encode the true cyclic closing interaction. -/
theorem tendsto_crossingTwistProduct_translationLength_div
    (A : ℕ → Deck) (v : ℕ → ℝ) (D : Deck) (n : ℕ) (hn : 0 < n)
    (hv : ∀ i, i ≤ n → v i = 1 / 2 ∨ v i = -(1 / 2))
    (hAn : A n = D * A 0) (hvn : v n = v 0)
    (hdis : ∀ i, i ≤ n → ∀ j, j ≤ n → i ≠ j →
      ((HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ (A i))).HDisjoint
      ((HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ (A j)))) :
    Tendsto (fun t : ℝ => LiZhongQC.translationLength (crossingTwistProduct A v t n * D) / t)
      atTop (𝓝 (n : ℝ)) := by
  cases n with
  | zero => omega
  | succ m =>
    let Q := orientedTwistFrame (A 1) (v 1)
    let Qs := ((List.range m).map Nat.succ).map fun i => orientedTwistFrame (A (i + 1)) (v (i + 1))
    have hlist : ((List.range (m + 1)).map fun i => orientedTwistFrame (A (i + 1)) (v (i + 1))) =
        Q :: Qs := by rw [List.range_succ_eq_map, List.map_cons]
    have hchain := orientedCrossingFrames_chain A v D (m + 1) hn hAn hvn hdis
    rw [hlist] at hchain
    have h := tendsto_conjugatedTwistWord_translationLength_div_of_endpoints Q Qs D hchain
    have hword (t : ℝ) : crossingTwistProduct A v t (m + 1) * D =
        conjugatedTwistWord (Q :: Qs) D t := by
      rw [crossingTwistProduct_eq_orientedWord A v D (m + 1) (fun i _ hi => hv i hi), hlist]
    convert h using 1
    · funext t
      rw [hword]
    · simp only [Qs, List.length_map, List.length_range]

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
