/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsCyclicTransfer

/-! The exact two cuff formulas as positive matrices, including both endpoint directions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

open Real

open Hyperbolic

namespace PantsTransfer

def standard (b c : ℝ) (hb : 0 < b) (hc : 0 < c) : PantsTransfer where
  a := √(1 + b * c)
  b := b
  c := c
  d := √(1 + b * c)
  ha := by positivity
  hb := hb
  hc := hc
  hd := by positivity
  det := by rw [← sq, sq_sqrt (by positivity), add_sub_cancel_right, one_pow]

theorem standard_cosh (b c : ℝ) (hb : 0 < b) (hc : 0 < c) (u v : ℝ) :
    cosh ((standard b c hb hc).length u v) = cosh (u - v) +
      (c * exp u + b * exp (-u)) * (c * exp v + b * exp (-v)) / 2 := by
  apply mul_left_cancel₀ (two_ne_zero' ℝ)
  rw [cosh_length, cosh_eq, neg_sub, sub_eq_add_neg, sub_eq_add_neg, exp_add, exp_add]
  simp only [standard, sq_sqrt (show 0 ≤ 1 + b * c by positivity)]
  ring

def seam {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) : PantsTransfer :=
  let t := √(pantsSeamCoefficient a b c / 2)
  have ht : 0 < t := sqrt_pos_of_pos (half_pos (pantsSeamCoefficient_pos ha hb))
  standard t t ht ht

theorem seam_cosh {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c u v : ℝ) :
    cosh ((seam ha hb c).length u v) = cosh (u - v) +
      pantsSeamCoefficient a b c * cosh u * cosh v := by
  unfold seam
  rw [standard_cosh, cosh_eq u, cosh_eq v]
  have hs := sq_sqrt (half_pos (pantsSeamCoefficient_pos (c := c) ha hb)).le
  rw [← mul_add, ← mul_add, mul_mul_mul_comm, ← sq, hs]
  ring

def returning {a : ℝ} (ha : 0 < a) (b c : ℝ) : PantsTransfer :=
  standard (2 * pantsReturnWeight a b c a) (2 * pantsReturnWeight a b c (-a))
    (mul_pos two_pos (pantsReturnWeight_pos ha)) (mul_pos two_pos (pantsReturnWeight_pos ha))

theorem returning_cosh {a : ℝ} (ha : 0 < a) (b c u v : ℝ) :
    cosh ((returning ha b c).length u v) = cosh (u - v) +
      2 * pantsReturnProfile a b c u * pantsReturnProfile a b c v := by
  rw [returning, standard_cosh]
  unfold pantsReturnProfile
  ring

variable (M : PantsTransfer)

def flipLeft : PantsTransfer :=
  ⟨M.c,M.d,M.a,M.b,M.hc,M.hd,M.ha,M.hb,by
    convert M.det using 1
    ring⟩

def flipRight : PantsTransfer :=
  ⟨M.b,M.a,M.d,M.c,M.hb,M.ha,M.hd,M.hc,by
    convert M.det using 1
    ring⟩

theorem flipLeft_length (u v : ℝ) : M.flipLeft.length u v = M.length (-u) v := by
  apply eq_of_cosh_eq (nonneg ..) (nonneg ..)
  rw [cosh_length, cosh_length, neg_neg]
  simp only [flipLeft]
  ring

theorem flipRight_length (u v : ℝ) : M.flipRight.length u v = M.length u (-v) := by
  apply eq_of_cosh_eq (nonneg ..) (nonneg ..)
  rw [cosh_length, cosh_length, neg_neg]
  simp only [flipRight]
  ring

def shift (x y : ℝ) : PantsTransfer where
  a := M.a * exp ((-x + y) / 2)
  b := M.b * exp ((-x - y) / 2)
  c := M.c * exp ((x + y) / 2)
  d := M.d * exp ((x - y) / 2)
  ha := mul_pos M.ha (exp_pos _)
  hb := mul_pos M.hb (exp_pos _)
  hc := mul_pos M.hc (exp_pos _)
  hd := mul_pos M.hd (exp_pos _)
  det := by
    rw [mul_mul_mul_comm, mul_mul_mul_comm M.b, ← exp_add, ← exp_add,
      show (-x + y) / 2 + (x - y) / 2 = 0 by ring,
      show (-x - y) / 2 + (x + y) / 2 = 0 by ring, exp_zero,mul_one,mul_one]
    exact M.det

theorem shift_length (x y u v : ℝ) : (M.shift x y).length u v = M.length (u + x) (v + y) := by
  have h (t : ℝ) : exp (t / 2) ^ 2 = exp t := by
    rw [sq, ← exp_add, add_halves]
  apply eq_of_cosh_eq (nonneg ..) (nonneg ..)
  rw [cosh_length,cosh_length]
  simp only [shift,mul_pow,h,sub_eq_add_neg,neg_add,exp_add]
  ring

def signedShift (l r : Bool) (x y : ℝ) : PantsTransfer :=
  let A := M.shift x y
  let B := if l then A.flipLeft else A
  if r then B.flipRight else B

theorem signedShift_length (l r : Bool) (x y u v : ℝ) :
    (M.signedShift l r x y).length u v =
      M.length ((if l then -u else u) + x) ((if r then -v else v) + y) := by
  cases l <;> cases r <;> simp [signedShift, flipLeft_length, flipRight_length, shift_length]

end PantsTransfer

end LowDimensionalTopology.Geometry.Teichmuller
