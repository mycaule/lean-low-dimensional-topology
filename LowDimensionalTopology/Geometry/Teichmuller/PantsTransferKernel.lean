/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsTransferAddition

/-! Positive two by two matrices for exact distances between complete boundary lifts. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

open Real


/-- A change of cuff coordinates. Its determinant may have either sign. -/
structure PantsTransfer where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hd : 0 < d
  det : (a * d - b * c) ^ 2 = 1

namespace PantsTransfer

variable (M N : PantsTransfer)

def join : PantsTransfer where
  a := M.a * N.a + M.b * N.c
  b := M.a * N.b + M.b * N.d
  c := M.c * N.a + M.d * N.c
  d := M.c * N.b + M.d * N.d
  ha := add_pos (mul_pos M.ha N.ha) (mul_pos M.hb N.hc)
  hb := add_pos (mul_pos M.ha N.hb) (mul_pos M.hb N.hd)
  hc := add_pos (mul_pos M.hc N.ha) (mul_pos M.hd N.hc)
  hd := add_pos (mul_pos M.hc N.hb) (mul_pos M.hd N.hd)
  det := by
    convert congrArg₂ (· * ·) M.det N.det using 1 <;> ring

theorem profile_identity (a b c d z : ℝ) (h : (a * d - b * c) ^ 2 = 1) :
    (a ^ 2 * exp (-z) + c ^ 2 * exp z) * (b ^ 2 * exp (-z) + d ^ 2 * exp z) =
      1 + (a * b * exp (-z) + c * d * exp z) ^ 2 := by
  rw [← h, exp_neg]
  field_simp
  ring

def right (x : ℝ) : CuffDistanceProfile where
  p := M.a ^ 2 * exp (-x) + M.c ^ 2 * exp x
  q := M.b ^ 2 * exp (-x) + M.d ^ 2 * exp x
  h := M.a * M.b * exp (-x) + M.c * M.d * exp x
  hp := add_pos (mul_pos (sq_pos_of_pos M.ha) (exp_pos _)) (mul_pos (sq_pos_of_pos M.hc) (exp_pos _))
  hq := add_pos (mul_pos (sq_pos_of_pos M.hb) (exp_pos _)) (mul_pos (sq_pos_of_pos M.hd) (exp_pos _))
  hh := add_pos (mul_pos (mul_pos M.ha M.hb) (exp_pos _)) (mul_pos (mul_pos M.hc M.hd) (exp_pos _))
  relation := profile_identity _ _ _ _ _ M.det

def left (y : ℝ) : CuffDistanceProfile where
  p := M.d ^ 2 * exp (-y) + M.c ^ 2 * exp y
  q := M.b ^ 2 * exp (-y) + M.a ^ 2 * exp y
  h := M.d * M.b * exp (-y) + M.c * M.a * exp y
  hp := add_pos (mul_pos (sq_pos_of_pos M.hd) (exp_pos _)) (mul_pos (sq_pos_of_pos M.hc) (exp_pos _))
  hq := add_pos (mul_pos (sq_pos_of_pos M.hb) (exp_pos _)) (mul_pos (sq_pos_of_pos M.ha) (exp_pos _))
  hh := add_pos (mul_pos (mul_pos M.hd M.hb) (exp_pos _)) (mul_pos (mul_pos M.hc M.ha) (exp_pos _))
  relation := profile_identity _ _ _ _ _ (by rw [mul_comm M.d]; exact M.det)

def length (x y : ℝ) := (M.right x).len y

theorem nonneg (x y : ℝ) : 0 ≤ M.length x y := (M.right x).nonneg y

theorem cosh_length (x y : ℝ) :
    2 * cosh (M.length x y) =
      (M.a ^ 2 * exp (-x) + M.c ^ 2 * exp x) * exp y +
      (M.b ^ 2 * exp (-x) + M.d ^ 2 * exp x) * exp (-y) :=
  (M.right x).cosh_len y

theorem length_left (x y : ℝ) : M.length x y = (M.left y).len x := by
  unfold length CuffDistanceProfile.len
  congr 1
  simp only [right,left]
  ring

theorem join_cosh (x y : ℝ) :
    2 * cosh ((M.join N).length x y) =
      (M.right x).p * (N.left y).q + (M.right x).q * (N.left y).p +
        2 * (M.right x).h * (N.left y).h := by
  rw [cosh_length]
  simp only [right,left,join]
  ring

theorem le_of_cosh_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : 2 * cosh s ≤ 2 * cosh t) : s ≤ t := by
  have he := cosh_le_cosh.mp (show cosh s ≤ cosh t by linarith)
  rw [abs_of_nonneg hs, abs_of_nonneg ht] at he
  exact he

theorem eq_of_cosh_eq {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : 2 * cosh s = 2 * cosh t) :
    s = t := by
  rw [← arcosh_cosh hs, ← arcosh_cosh ht, mul_left_cancel₀ two_ne_zero h]

theorem join_le (x y z : ℝ) : (M.join N).length x z ≤ M.length x y + N.length y z := by
  have h := (M.right x).add_lower (N.left z) y
  rw [← join_cosh, ← N.length_left] at h
  exact le_of_cosh_le ((M.join N).nonneg x z) (add_nonneg (M.nonneg x y) (N.nonneg y z)) h

theorem join_attained (x z : ℝ) :
    ∃ y, M.length x y + N.length y z = (M.join N).length x z := by
  obtain ⟨y,h⟩ := (M.right x).add_attained (N.left z)
  rw [← join_cosh, ← N.length_left] at h
  exact ⟨y,eq_of_cosh_eq (add_nonneg (M.nonneg x y) (N.nonneg y z))
    ((M.join N).nonneg _ _) h⟩

end PantsTransfer

end LowDimensionalTopology.Geometry.Teichmuller
