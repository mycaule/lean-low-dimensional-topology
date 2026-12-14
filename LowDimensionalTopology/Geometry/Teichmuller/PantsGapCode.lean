/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import Mathlib.Tactic.DeriveCountable
public import LowDimensionalTopology.Geometry.Teichmuller.PantsTransferAnalytic
public import LowDimensionalTopology.Geometry.Teichmuller.PantsPeriodEstimate

/-! A countable set of signed seam and return formulas on the full positive length domain. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

open Real

variable {J : Type}
local notation "P₁" => (J → Ioi (0 : ℝ)) × (J → ℝ)
local notation "W₁" => (J → ℝ) × (J → ℝ)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set V}

/-- The initial measure is based at the outgoing foot. The terminal
measure is read at the next outgoing foot, with a possible reversal
and a shift in units of twists and half periods. -/
structure PantsGapCode (J : Type) where
  a : J
  b : J
  c : J
  cuff : J
  returning : Bool
  rev : Bool
  twist : ℤ
  turns : ℤ
  deriving Countable

namespace PantsGapCode

variable (g : PantsGapCode J)

def offset (x : P₁) : ℝ :=
  (g.twist : ℝ) * x.2 g.cuff + (g.turns : ℝ) / 2 * (x.1 g.cuff).val

def matrix (x : P₁) : PantsTransfer :=
  let A := if g.returning then
      PantsTransfer.returning (half_pos (x.1 g.a).property) ((x.1 g.b).val / 2) ((x.1 g.c).val / 2)
    else
      PantsTransfer.seam (half_pos (x.1 g.a).property) (half_pos (x.1 g.b).property) ((x.1 g.c).val / 2)
  A.signedShift false g.rev 0 (g.offset x)

theorem analytic {F : U → P₁}
    (hl : ∀ j, PantsAnalytic (fun t => ((F t).1 j).val))
    (ht : ∀ j, PantsAnalytic (fun t => (F t).2 j)) :
    PantsTransferAnalytic (fun t => g.matrix (F t)) := by
  have hd : PantsAnalytic (fun t => g.offset (F t)) :=
    ((PantsAnalytic.const _).mul (ht _)).add ((PantsAnalytic.const _).mul (hl _))
  apply PantsTransferAnalytic.signedShift _ (PantsAnalytic.const 0) hd
  by_cases he : g.returning = true
  · simp only [he,ite_true]
    exact PantsTransferAnalytic.returning (hl g.a).half (hl g.b).half (hl g.c).half _
  · simp only [ite_eq_right he]
    exact PantsTransferAnalytic.seam (hl g.a).half (hl g.b).half (hl g.c).half _ _

def terminal (x : P₁) (t : ℝ) : ℝ := (if g.rev then -t else t) + g.offset x

open Hyperbolic

theorem cosh_seam (h : g.returning = false) (x : P₁) (s t : ℝ) :
    cosh ((g.matrix x).length s t) = cosh (s - g.terminal x t) +
      pantsSeamCoefficient ((x.1 g.a).val / 2) ((x.1 g.b).val / 2) ((x.1 g.c).val / 2) *
      cosh s * cosh (g.terminal x t) := by
  simp [matrix, h, PantsTransfer.signedShift_length, PantsTransfer.seam_cosh, terminal]

theorem cosh_return (h : g.returning = true) (x : P₁) (s t : ℝ) :
    let a := (x.1 g.a).val / 2
    let b := (x.1 g.b).val / 2
    let c := (x.1 g.c).val / 2
    cosh ((g.matrix x).length s t) = cosh (s - g.terminal x t) +
      2 * pantsReturnProfile a b c s * pantsReturnProfile a b c (g.terminal x t) := by
  simp [matrix, h, PantsTransfer.signedShift_length, PantsTransfer.returning_cosh, terminal]

variable {n : ℕ}
local notation "E₁" => W₁ × (Fin (n + 1) → ℝ)

def clockForm (i : Fin (n + 2)) : E₁ →ₗ[ℝ] ℝ where
  toFun z := PantsTransfer.closeClock z.2 i
  map_add' := by
    intro x y
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp [PantsTransfer.closeClock]
  map_smul' := by
    intro a x
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp [PantsTransfer.closeClock]

def terminalForm (i : Fin (n + 2)) : E₁ →ₗ[ℝ] ℝ :=
  let h : E₁ →ₗ[ℝ] ℝ := {
    toFun := fun z => (g.twist : ℝ) * z.1.2 g.cuff + (g.turns : ℝ) / 2 * z.1.1 g.cuff
    map_add' := by intros; simp; ring
    map_smul' := by intros; simp; ring }
  (if g.rev then -clockForm i else clockForm i) + h

theorem terminalForm_apply (i : Fin (n + 2)) (x : P₁) (u : Fin (n + 1) → ℝ) :
    g.terminalForm i (pantsVector x,u) = g.terminal x (PantsTransfer.closeClock u i) := by
  by_cases h : g.rev = true <;> simp [terminalForm, h, terminal, clockForm, offset, pantsVector]

def distance (i : Fin (n + 1)) (x : P₁) (u : Fin (n + 1) → ℝ) : ℝ :=
  (g.matrix x).length (PantsTransfer.closeClock u i.castSucc) (PantsTransfer.closeClock u i.succ)

theorem approximation [Fintype J] (i : Fin (n + 1)) :
    Nonempty (PantsGapApproximation (g.distance i)) := by
  have hn (x : P₁) (u : Fin (n + 1) → ℝ) : 0 ≤ g.distance i x u := PantsTransfer.nonneg ..
  cases h : g.returning
  · refine ⟨PantsGapApproximation.ofSeam _ g.a g.b g.c (clockForm i.castSucc)
      (g.terminalForm i.succ) hn ?_⟩
    intro x u
    dsimp only
    rw [terminalForm_apply]
    exact g.cosh_seam h x _ _
  · refine ⟨PantsGapApproximation.ofReturn _ g.a g.b g.c (clockForm i.castSucc)
      (g.terminalForm i.succ) hn ?_⟩
    intro x u
    dsimp only
    rw [terminalForm_apply]
    exact g.cosh_return h x _ _

end PantsGapCode

end LowDimensionalTopology.Geometry.Teichmuller
