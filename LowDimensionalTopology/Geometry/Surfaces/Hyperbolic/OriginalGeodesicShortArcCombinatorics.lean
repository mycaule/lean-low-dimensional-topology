/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Tactic.Linarith

/-! Finite clock selection for the short-arc argument. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators

namespace LowDimensionalTopology.Geometry.Surfaces.ShortArcClock

/-- One of the consecutive gaps in a bounded increasing clock is at most
its total range divided by the number of gaps. -/
theorem exists_small_successive_gap {m : ℕ} (hm : 0 < m) (f : Fin (m + 1) → ℝ)
    (hzero : 0 ≤ f 0) (hone : f (Fin.last m) ≤ 1) :
    ∃ j : Fin m, f j.succ - f j.castSucc ≤ 1 / (m : ℝ) := by
  classical
  let gap : Fin m → ℝ := fun j => f j.succ - f j.castSucc
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ gap
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hsum : ∑ j : Fin m, gap j = f (Fin.last m) - f 0 := by
    rw [show (∑ j : Fin m, gap j) = (∑ j : Fin m, f j.succ) - ∑ j : Fin m, f j.castSucc
      from Finset.sum_sub_distrib (fun j : Fin m => f j.succ) (fun j : Fin m => f j.castSucc)]
    have hs := Fin.sum_univ_succ f
    have ht := Fin.sum_univ_castSucc f
    linarith
  have hmin : (m : ℝ) * gap j ≤ ∑ i : Fin m, gap i := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (fun i hi => hj i hi)
  refine ⟨j, ?_⟩
  apply (le_div_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)).mpr
  dsimp only [gap] at hmin
  nlinarith

/-- Two adjacent members of a finite clock set have the required short gap. -/
theorem exists_adjacent_short_gap (S : Finset ℝ) (hS : 2 ≤ S.card)
    (hbound : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1) :
    ∃ x ∈ S, ∃ y ∈ S, x < y ∧ y - x ≤ 1 / ((S.card - 1 : ℕ) : ℝ) ∧
      ∀ z ∈ S, ¬ (x < z ∧ z < y) := by
  classical
  let m := S.card - 1
  have hm : 0 < m := by dsimp only [m]; omega
  have hcard : S.card = m + 1 := by dsimp only [m]; omega
  let f := S.orderEmbOfFin hcard
  obtain ⟨j, hj⟩ := exists_small_successive_gap hm f
    (hbound _ (S.orderEmbOfFin_mem hcard 0)).1
    (hbound _ (S.orderEmbOfFin_mem hcard (Fin.last m))).2
  have hlt : f j.castSucc < f j.succ := f.strictMono (by simp)
  refine ⟨f j.castSucc, S.orderEmbOfFin_mem hcard _, f j.succ,
    S.orderEmbOfFin_mem hcard _, hlt, hj, ?_⟩
  intro z hz hbetween
  have hzrange : z ∈ range f := by rw [Finset.range_orderEmbOfFin]; exact hz
  obtain ⟨k, hk⟩ := hzrange
  have hlo : j.castSucc < k := f.lt_iff_lt.mp (hk ▸ hbetween.1)
  have hhi : k < j.succ := f.lt_iff_lt.mp (hk ▸ hbetween.2)
  have hlo' : j.val < k.val := hlo
  have hhi' : k.val < j.val + 1 := hhi
  omega

/-- The first ceiling-sized block contains enough points for the short gap. -/
theorem first_block_size {N K : ℕ} (hK : 0 < K) (hN : 2 * K < N) :
    2 < N ⌈/⌉ K ∧ N ⌈/⌉ K ≤ N ∧ N ≤ K * (N ⌈/⌉ K) := by
  have hmul : N ≤ K * (N ⌈/⌉ K) := by simpa only [smul_eq_mul] using le_smul_ceilDiv (b := N) hK
  have hle : N ⌈/⌉ K ≤ N := (ceilDiv_le_iff_le_mul hK).mpr (by nlinarith)
  have htwo : 2 < N ⌈/⌉ K := by nlinarith
  exact ⟨htwo, hle, hmul⟩

/-- Within the first ceiling-sized block in one clock, choose adjacent
members in a second clock, with no intervening member of that same block. -/
theorem exists_short_pair_in_first_block {N K : ℕ} (hK : 0 < K) (hN : 2 * K < N)
    (a : Fin N → ℝ) (ha : Function.Injective a)
    (hbound : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    ∃ i j : Fin N, i.val < N ⌈/⌉ K ∧ j.val < N ⌈/⌉ K ∧ a i < a j ∧
      a j - a i ≤ 2 * (K : ℝ) / (N : ℝ) ∧
      ∀ k : Fin N, k.val < N ⌈/⌉ K → ¬ (a i < a k ∧ a k < a j) := by
  classical
  obtain ⟨hMtwo, hMN, hNM⟩ := first_block_size hK hN
  let M := N ⌈/⌉ K
  let e : Fin M → Fin N := fun i => ⟨i.val, i.isLt.trans_le hMN⟩
  have he : Function.Injective e := fun i j hij => Fin.ext (congrArg (fun k : Fin N => k.val) hij)
  let S := Finset.univ.image (a ∘ e)
  have hcard : S.card = M := by
    exact (Finset.card_image_of_injective _ (ha.comp he)).trans (Fintype.card_fin M)
  obtain ⟨x, hx, y, hy, hxy, hgap, hadj⟩ := exists_adjacent_short_gap S
    (by omega) (by rintro z hz; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact hbound _)
  obtain ⟨i, _, hix⟩ := Finset.mem_image.mp hx
  obtain ⟨j, _, hjy⟩ := Finset.mem_image.mp hy
  simp only [Function.comp_apply] at hix hjy
  have hMNreal : (N : ℝ) ≤ (K : ℝ) * (M : ℝ) := by exact_mod_cast hNM
  have hMreal : (2 : ℝ) < M := by exact_mod_cast hMtwo
  have hKreal : (0 : ℝ) < K := by exact_mod_cast hK
  have hNreal : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hden : 1 / ((M - 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) / (N : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    apply (div_le_div_iff₀ (by linarith : (0 : ℝ) < M - 1) hNreal).mpr
    nlinarith
  refine ⟨e i, e j, i.isLt, j.isLt, ?_, ?_, ?_⟩
  · simpa only [hix, hjy] using hxy
  · have hg : a (e j) - a (e i) ≤ 1 / ((M - 1 : ℕ) : ℝ) := by
      simpa only [hcard, hix, hjy] using hgap
    exact hg.trans hden
  · intro k hk
    have hkS : a k ∈ S := by
      exact Finset.mem_image.mpr ⟨⟨k.val, hk⟩, Finset.mem_univ _, rfl⟩
    simpa only [hix, hjy] using hadj (a k) hkS

end LowDimensionalTopology.Geometry.Surfaces.ShortArcClock
