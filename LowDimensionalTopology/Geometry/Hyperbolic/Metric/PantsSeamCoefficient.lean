/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Uniform exponential estimates for the exact right-hexagon seam coefficient. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- The exact excess cosh of the seam between cuffs of half-length a,b. -/
def pantsSeamCoefficient (a b c : ℝ) : ℝ :=
  (Real.cosh c + Real.cosh (a - b)) / (Real.sinh a * Real.sinh b)

/-- The leading exponent of the same exact seam coefficient. -/
def pantsSeamExponent (a b c : ℝ) : ℝ := max c |a - b| - a - b

theorem seam_cosh_le_exp_abs (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  have h₁ : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
  have h₂ : Real.exp (-x) ≤ Real.exp |x| := Real.exp_le_exp.mpr (neg_le_abs x)
  rw [Real.cosh_eq]
  linarith

theorem seam_exp_abs_le_two_cosh (x : ℝ) : Real.exp |x| ≤ 2 * Real.cosh x := by
  rw [← Real.cosh_abs x, Real.cosh_eq]
  linarith [Real.exp_pos (-|x|)]

theorem seam_sinh_exp_factor (x : ℝ) :
    Real.sinh x = Real.exp x / 2 * (1 - Real.exp (-2 * x)) := by
  have he : Real.exp (-x) = Real.exp x * Real.exp (-2 * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.sinh_eq, he]
  ring

theorem pantsSeamCoefficient_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < pantsSeamCoefficient a b c :=
  div_pos (add_pos (Real.cosh_pos _) (Real.cosh_pos _))
    (mul_pos (Real.sinh_pos_iff.mpr ha) (Real.sinh_pos_iff.mpr hb))

private theorem seam_numerator_lower (a b c : ℝ) (hc : 0 ≤ c) :
    Real.exp (max c |a - b|) / 2 ≤ Real.cosh c + Real.cosh (a - b) := by
  rcases le_total c |a - b| with h | h
  · rw [max_eq_right h]
    have hh := seam_exp_abs_le_two_cosh (a - b)
    linarith [Real.cosh_pos c]
  · rw [max_eq_left h]
    have hh := seam_exp_abs_le_two_cosh c
    rw [abs_of_nonneg hc] at hh
    linarith [Real.cosh_pos (a - b)]

private theorem seam_numerator_upper (a b c : ℝ) (hc : 0 ≤ c) :
    Real.cosh c + Real.cosh (a - b) ≤ 2 * Real.exp (max c |a - b|) := by
  have h₁ := (seam_cosh_le_exp_abs c).trans
    (Real.exp_le_exp.mpr (show |c| ≤ max c |a - b| by rw [abs_of_nonneg hc]; exact le_max_left _ _))
  have h₂ : Real.cosh (a - b) ≤ Real.exp (max c |a - b|) :=
    (seam_cosh_le_exp_abs (a - b)).trans (Real.exp_le_exp.mpr (le_max_right c |a - b|))
  linarith

/-- The sharp leading exponential lower estimate, independent of lower cuff bounds. -/
theorem pantsSeamCoefficient_lower {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    2 * Real.exp (pantsSeamExponent a b c) ≤ pantsSeamCoefficient a b c := by
  have hsa : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have hsb : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb
  have hsaU : Real.sinh a ≤ Real.exp a / 2 := by rw [Real.sinh_eq]; linarith [Real.exp_pos (-a)]
  have hsbU : Real.sinh b ≤ Real.exp b / 2 := by rw [Real.sinh_eq]; linarith [Real.exp_pos (-b)]
  have hden : Real.sinh a * Real.sinh b ≤ Real.exp (a + b) / 4 := by
    calc
      Real.sinh a * Real.sinh b ≤ (Real.exp a / 2) * (Real.exp b / 2) := by gcongr
      _ = Real.exp (a + b) / 4 := by rw [Real.exp_add]; ring
  rw [pantsSeamCoefficient, le_div_iff₀ (mul_pos hsa hsb)]
  calc
    2 * Real.exp (pantsSeamExponent a b c) * (Real.sinh a * Real.sinh b) ≤
        2 * Real.exp (pantsSeamExponent a b c) * (Real.exp (a + b) / 4) := by gcongr
    _ = Real.exp (max c |a - b|) / 2 := by
      rw [show 2 * Real.exp (pantsSeamExponent a b c) * (Real.exp (a + b) / 4) =
        (Real.exp (pantsSeamExponent a b c) * Real.exp (a + b)) / 2 by ring,
        ← Real.exp_add]
      congr 2
      unfold pantsSeamExponent
      ring
    _ ≤ Real.cosh c + Real.cosh (a - b) := seam_numerator_lower a b c hc

/-- The coefficient controlling upper errors once both cuffs stay above epsilon. -/
def pantsSeamUpperFactor (ε : ℝ) : ℝ := 8 / (1 - Real.exp (-2 * ε)) ^ 2

theorem pantsSeamUpperFactor_pos {ε : ℝ} (hε : 0 < ε) : 0 < pantsSeamUpperFactor ε := by
  have he : Real.exp (-2 * ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  unfold pantsSeamUpperFactor
  positivity

/-- A fixed lower bound on the two cuff lengths gives a uniform upper factor. -/
theorem pantsSeamCoefficient_upper {ε a b c : ℝ} (hε : 0 < ε)
    (ha : ε ≤ a) (hb : ε ≤ b) (hc : 0 ≤ c) :
    pantsSeamCoefficient a b c ≤ pantsSeamUpperFactor ε * Real.exp (pantsSeamExponent a b c) := by
  let k := 1 - Real.exp (-2 * ε)
  have hk : 0 < k := by
    have he : Real.exp (-2 * ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact sub_pos.mpr he
  have hsa : 0 < Real.sinh a := Real.sinh_pos_iff.mpr (hε.trans_le ha)
  have hsb : 0 < Real.sinh b := Real.sinh_pos_iff.mpr (hε.trans_le hb)
  have hsaL : Real.exp a / 2 * k ≤ Real.sinh a := by
    rw [seam_sinh_exp_factor]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    dsimp [k]
    exact sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) 1
  have hsbL : Real.exp b / 2 * k ≤ Real.sinh b := by
    rw [seam_sinh_exp_factor]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    dsimp [k]
    exact sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) 1
  have hden : Real.exp (a + b) / 4 * k ^ 2 ≤ Real.sinh a * Real.sinh b := by
    calc
      Real.exp (a + b) / 4 * k ^ 2 = (Real.exp a / 2 * k) * (Real.exp b / 2 * k) := by rw [Real.exp_add]; ring
      _ ≤ Real.sinh a * Real.sinh b := by gcongr
  rw [pantsSeamCoefficient, div_le_iff₀ (mul_pos hsa hsb)]
  calc
    Real.cosh c + Real.cosh (a - b) ≤ 2 * Real.exp (max c |a - b|) := seam_numerator_upper a b c hc
    _ = pantsSeamUpperFactor ε * Real.exp (pantsSeamExponent a b c) *
        (Real.exp (a + b) / 4 * k ^ 2) := by
      unfold pantsSeamUpperFactor
      have hkn : k ≠ 0 := hk.ne'
      change _ = (8 / k ^ 2) * Real.exp (pantsSeamExponent a b c) * (Real.exp (a + b) / 4 * k ^ 2)
      rw [show (8 / k ^ 2) * Real.exp (pantsSeamExponent a b c) * (Real.exp (a + b) / 4 * k ^ 2) =
        2 * (Real.exp (pantsSeamExponent a b c) * Real.exp (a + b)) by field_simp; ring,
        ← Real.exp_add]
      congr 2
      unfold pantsSeamExponent
      ring
    _ ≤ pantsSeamUpperFactor ε * Real.exp (pantsSeamExponent a b c) *
        (Real.sinh a * Real.sinh b) := by
      exact mul_le_mul_of_nonneg_left hden
        (le_of_lt (mul_pos (pantsSeamUpperFactor_pos hε) (Real.exp_pos _)))

end LowDimensionalTopology.Geometry.Hyperbolic
