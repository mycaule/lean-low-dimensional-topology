/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.PantsSeamCoefficient

/-! The two positive exponential coefficients for returning to the same cuff,
with clock zero at an ordinary seam foot. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- A weighted positive cosh coefficient; the return formula uses s=-a,a. -/
def pantsReturnWeight (a b c s : ℝ) : ℝ :=
  (Real.cosh c + Real.exp s * Real.cosh b) / (2 * Real.sinh a)

def pantsReturnWeightExponent (a b c s : ℝ) : ℝ := max c (s + b) - a

def pantsReturnUpperFactor (ε : ℝ) : ℝ := 2 / (1 - Real.exp (-2 * ε))

theorem pantsReturnWeight_pos {a b c s : ℝ} (ha : 0 < a) :
    0 < pantsReturnWeight a b c s :=
  div_pos (add_pos (Real.cosh_pos _) (mul_pos (Real.exp_pos _) (Real.cosh_pos _)))
    (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr ha))

theorem pantsReturnUpperFactor_pos {ε : ℝ} (hε : 0 < ε) :
    0 < pantsReturnUpperFactor ε := by
  unfold pantsReturnUpperFactor
  apply div_pos (by norm_num)
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))

private theorem return_numerator_lower (b c s : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.exp (max c (s + b)) / 2 ≤ Real.cosh c + Real.exp s * Real.cosh b := by
  have hB := seam_exp_abs_le_two_cosh b
  rw [abs_of_nonneg hb] at hB
  have hC := seam_exp_abs_le_two_cosh c
  rw [abs_of_nonneg hc] at hC
  rcases le_total c (s + b) with h | h
  · rw [max_eq_right h, Real.exp_add]
    have hh := mul_le_mul_of_nonneg_left hB (Real.exp_pos s).le
    linarith [Real.cosh_pos c]
  · rw [max_eq_left h]
    linarith [mul_pos (Real.exp_pos s) (Real.cosh_pos b)]

private theorem return_numerator_upper (b c s : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.cosh c + Real.exp s * Real.cosh b ≤ 2 * Real.exp (max c (s + b)) := by
  have hB := seam_cosh_le_exp_abs b
  rw [abs_of_nonneg hb] at hB
  have hC := seam_cosh_le_exp_abs c
  rw [abs_of_nonneg hc] at hC
  have h₁ := hC.trans (Real.exp_le_exp.mpr (le_max_left c (s + b)))
  have h₂ : Real.exp s * Real.cosh b ≤ Real.exp (max c (s + b)) := by
    calc
      _ ≤ Real.exp s * Real.exp b := mul_le_mul_of_nonneg_left hB (Real.exp_pos s).le
      _ = Real.exp (s + b) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (le_max_right _ _)
  linarith

/-- The exponential lower bound does not require a uniform positive cuff bound. -/
theorem pantsReturnWeight_lower {a b c s : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.exp (pantsReturnWeightExponent a b c s) / 2 ≤ pantsReturnWeight a b c s := by
  have hden : 0 < 2 * Real.sinh a := mul_pos (by norm_num) (Real.sinh_pos_iff.mpr ha)
  have hdenU : 2 * Real.sinh a ≤ Real.exp a := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos (-a)]
  rw [pantsReturnWeight, le_div_iff₀ hden]
  calc
    Real.exp (pantsReturnWeightExponent a b c s) / 2 * (2 * Real.sinh a) ≤
        Real.exp (pantsReturnWeightExponent a b c s) / 2 * Real.exp a := by gcongr
    _ = Real.exp (max c (s + b)) / 2 := by
      rw [show Real.exp (pantsReturnWeightExponent a b c s) / 2 * Real.exp a =
        (Real.exp (pantsReturnWeightExponent a b c s) * Real.exp a) / 2 by ring,
        ← Real.exp_add]
      congr 2
      unfold pantsReturnWeightExponent
      ring
    _ ≤ _ := return_numerator_lower b c s hb hc

/-- A fixed positive lower bound for this one cuff gives a uniform upper factor. -/
theorem pantsReturnWeight_upper {ε a b c s : ℝ}
    (hε : 0 < ε) (ha : ε ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    pantsReturnWeight a b c s ≤
      pantsReturnUpperFactor ε * Real.exp (pantsReturnWeightExponent a b c s) := by
  let k := 1 - Real.exp (-2 * ε)
  have hk : 0 < k := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hden : 0 < 2 * Real.sinh a :=
    mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (hε.trans_le ha))
  have hdenL : Real.exp a * k ≤ 2 * Real.sinh a := by
    rw [seam_sinh_exp_factor]
    have he : k ≤ 1 - Real.exp (-2 * a) :=
      sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) 1
    nlinarith [mul_le_mul_of_nonneg_left he (Real.exp_pos a).le]
  rw [pantsReturnWeight, div_le_iff₀ hden]
  calc
    Real.cosh c + Real.exp s * Real.cosh b ≤ 2 * Real.exp (max c (s + b)) :=
      return_numerator_upper b c s hb hc
    _ = pantsReturnUpperFactor ε * Real.exp (pantsReturnWeightExponent a b c s) * (Real.exp a * k) := by
      unfold pantsReturnUpperFactor
      change _ = (2 / k) * Real.exp (pantsReturnWeightExponent a b c s) * (Real.exp a * k)
      rw [show (2 / k) * Real.exp (pantsReturnWeightExponent a b c s) * (Real.exp a * k) =
        2 * (Real.exp (pantsReturnWeightExponent a b c s) * Real.exp a) by field_simp,
        ← Real.exp_add]
      congr 2
      unfold pantsReturnWeightExponent
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdenL
      (mul_pos (pantsReturnUpperFactor_pos hε) (Real.exp_pos _)).le

/-- The positive exponential profile at the original ordinary seam foot. -/
def pantsReturnProfile (a b c x : ℝ) : ℝ :=
  pantsReturnWeight a b c (-a) * Real.exp x + pantsReturnWeight a b c a * Real.exp (-x)

/-- This maximum of homogeneous linear functions is the profile's leading exponent. -/
def pantsReturnProfileModel (a b c x : ℝ) : ℝ :=
  max (x + pantsReturnWeightExponent a b c (-a)) (-x + pantsReturnWeightExponent a b c a)

theorem pantsReturnProfile_pos {a b c : ℝ} (ha : 0 < a) (x : ℝ) :
    0 < pantsReturnProfile a b c x :=
  add_pos (mul_pos (pantsReturnWeight_pos ha) (Real.exp_pos _))
    (mul_pos (pantsReturnWeight_pos ha) (Real.exp_pos _))

theorem pantsReturnProfile_lower {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (x : ℝ) :
    Real.exp (pantsReturnProfileModel a b c x) / 2 ≤ pantsReturnProfile a b c x := by
  have hplus := mul_le_mul_of_nonneg_right (pantsReturnWeight_lower (s := -a) ha hb hc) (Real.exp_pos x).le
  have hminus := mul_le_mul_of_nonneg_right (pantsReturnWeight_lower (s := a) ha hb hc) (Real.exp_pos (-x)).le
  unfold pantsReturnProfileModel pantsReturnProfile
  rcases le_total (x + pantsReturnWeightExponent a b c (-a)) (-x + pantsReturnWeightExponent a b c a) with h | h
  · rw [max_eq_right h, Real.exp_add]
    nlinarith [mul_pos (pantsReturnWeight_pos (b := b) (c := c) (s := -a) ha) (Real.exp_pos x)]
  · rw [max_eq_left h, Real.exp_add]
    nlinarith [mul_pos (pantsReturnWeight_pos (b := b) (c := c) (s := a) ha) (Real.exp_pos (-x))]

theorem pantsReturnProfile_upper {ε a b c : ℝ} (hε : 0 < ε) (ha : ε ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (x : ℝ) :
    pantsReturnProfile a b c x ≤
      2 * pantsReturnUpperFactor ε * Real.exp (pantsReturnProfileModel a b c x) := by
  have hplus := mul_le_mul_of_nonneg_right (pantsReturnWeight_upper (s := -a) hε ha hb hc) (Real.exp_pos x).le
  have hminus := mul_le_mul_of_nonneg_right (pantsReturnWeight_upper (s := a) hε ha hb hc) (Real.exp_pos (-x)).le
  have hp : Real.exp (pantsReturnWeightExponent a b c (-a)) * Real.exp x ≤
      Real.exp (pantsReturnProfileModel a b c x) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change _ ≤ max (x + pantsReturnWeightExponent a b c (-a)) (-x + pantsReturnWeightExponent a b c a)
    exact (le_of_eq (add_comm _ _)).trans (le_max_left _ _)
  have hm : Real.exp (pantsReturnWeightExponent a b c a) * Real.exp (-x) ≤
      Real.exp (pantsReturnProfileModel a b c x) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change _ ≤ max (x + pantsReturnWeightExponent a b c (-a)) (-x + pantsReturnWeightExponent a b c a)
    exact (le_of_eq (add_comm _ _)).trans (le_max_right _ _)
  have hK := (pantsReturnUpperFactor_pos hε).le
  have hp' := mul_le_mul_of_nonneg_left hp hK
  have hm' := mul_le_mul_of_nonneg_left hm hK
  unfold pantsReturnProfile
  nlinarith

end LowDimensionalTopology.Geometry.Hyperbolic
