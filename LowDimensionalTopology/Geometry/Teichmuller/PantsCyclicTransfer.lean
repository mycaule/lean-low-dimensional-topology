/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsTransferKernel

/-! Eliminating all crossing clocks, including the cyclic endpoint. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

open Real

namespace PantsTransfer


def closedCosh (M : PantsTransfer) := M.a ^ 2 + M.d ^ 2 + 2 * M.b * M.c

theorem diagonal (M : PantsTransfer) (x : ℝ) :
    2 * cosh (M.length x x) = M.closedCosh + (M.b * exp (-x) - M.c * exp x) ^ 2 := by
  rw [M.cosh_length, closedCosh, exp_neg]
  field_simp
  ring

theorem diagonal_min (M : PantsTransfer) :
    ∃ x : ℝ, 2 * cosh (M.length x x) = M.closedCosh ∧
      ∀ y, M.length x x ≤ M.length y y := by
  let x := log (M.b / M.c) / 2
  have he : exp x * exp x = M.b / M.c := by
    rw [← exp_add, show x + x = log (M.b / M.c) by unfold x; ring, exp_log (div_pos M.hb M.hc)]
  have h : M.b * exp (-x) = M.c * exp x := by
    rw [exp_neg, ← div_eq_mul_inv, div_eq_iff (exp_pos x).ne', mul_assoc, he, mul_div_cancel₀ _ M.hc.ne']
  have ht := M.diagonal x
  rw [h,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at ht
  refine ⟨x,ht,fun y => le_of_cosh_le (M.nonneg x x) (M.nonneg y y) ?_⟩
  rw [ht,M.diagonal]
  exact le_add_of_nonneg_right (sq_nonneg _)

def chain : {n : ℕ} → (Fin (n + 1) → PantsTransfer) → PantsTransfer
  | 0, M => M 0
  | n + 1, M => (M 0).join (chain (n := n) (fun i => M i.succ))

def lineCost {n : ℕ} (M : Fin n → PantsTransfer) (x : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i, (M i).length (x i.castSucc) (x i.succ)

theorem lineCost_succ {n : ℕ} (M : Fin (n + 1) → PantsTransfer) (x : Fin (n + 2) → ℝ) :
    lineCost M x = (M 0).length (x 0) (x (Fin.succ 0)) +
      lineCost (fun i : Fin n => M i.succ) (fun i => x i.succ) := by
  rw [lineCost, Fin.sum_univ_succ]
  rfl

theorem chain_le {n : ℕ} (M : Fin (n + 1) → PantsTransfer) (x : Fin (n + 2) → ℝ) :
    (chain M).length (x 0) (x (Fin.last (n + 1))) ≤ lineCost M x := by
  induction n with
  | zero =>
    rw [chain,lineCost_succ,lineCost,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    exact le_rfl
  | succ n ih =>
    rw [chain,lineCost_succ]
    exact (join_le _ _ _ (x (Fin.succ 0)) _).trans
      (add_le_add le_rfl (ih (fun i => M i.succ) (fun i => x i.succ)))

theorem chain_attained {n : ℕ} (M : Fin (n + 1) → PantsTransfer) (s t : ℝ) :
    ∃ x : Fin (n + 2) → ℝ, x 0 = s ∧ x (Fin.last (n + 1)) = t ∧
      lineCost M x = (chain M).length s t := by
  induction n generalizing s with
  | zero =>
    refine ⟨![s,t],rfl,rfl,?_⟩
    rw [chain,lineCost_succ,lineCost,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rfl
  | succ n ih =>
    rw [chain]
    obtain ⟨v,hv⟩ := join_attained (M 0) (chain (fun i : Fin (n + 1) => M i.succ)) s t
    obtain ⟨u,h₀,h₁,h⟩ := ih (fun i => M i.succ) v
    refine ⟨Fin.cons s u,Fin.cons_zero _ _,?_,?_⟩
    · rw [← Fin.succ_last,Fin.cons_succ,h₁]
    · rw [lineCost_succ]
      simp only [Fin.cons_succ,Fin.cons_zero,h₀,h,hv]

def closeClock {n : ℕ} (x : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ := Fin.lastCases (x 0) x

theorem closeClock_first {n : ℕ} (x : Fin (n + 1) → ℝ) : closeClock x 0 = x 0 :=
  Fin.lastCases_castSucc (0 : Fin (n + 1))

theorem closeClock_last {n : ℕ} (x : Fin (n + 1) → ℝ) :
    closeClock x (Fin.last (n + 1)) = x 0 := Fin.lastCases_last

/-- The exact minimum has a polynomial hyperbolic cosine in the entries
of the product, even when some local clocks have been reversed. -/
theorem cyclic_min {n : ℕ} (M : Fin (n + 1) → PantsTransfer) :
    ∃ s : ℝ, 0 ≤ s ∧ 2 * cosh s = (chain M).closedCosh ∧
      IsLeast (range fun x => lineCost M (closeClock x)) s := by
  obtain ⟨s,hs,hmin⟩ := (chain M).diagonal_min
  obtain ⟨u,h₀,h₁,h⟩ := chain_attained M s s
  refine ⟨_,(chain M).nonneg s s,hs,⟨fun i => u i.castSucc,?_⟩,?_⟩
  · have he : closeClock (n := n) (fun i => u i.castSucc) = u := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [closeClock_last,h₁]
        exact h₀
      · exact Fin.lastCases_castSucc j
    dsimp only
    rw [he,h]
  · rintro _ ⟨x,rfl⟩
    have hle := chain_le M (closeClock x)
    rw [closeClock_first,closeClock_last] at hle
    exact (hmin _).trans hle

end PantsTransfer

end LowDimensionalTopology.Geometry.Teichmuller
