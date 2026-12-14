/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.PantsSeamCoefficient

/-! Uniform additive estimates for the exact signed two-cuff distance. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- The piecewise linear signed distance model for two different cuffs. -/
def pantsSeamDistanceModel (a b c x y : ℝ) : ℝ :=
  max |x - y| (|x| + |y| + pantsSeamExponent a b c)

/-- An explicit additive error depending only on the cuff lower bound. -/
def pantsSeamDistanceError (ε : ℝ) : ℝ :=
  Real.log (2 * (1 + pantsSeamUpperFactor ε))

theorem pantsSeamDistanceModel_nonneg (a b c x y : ℝ) :
    0 ≤ pantsSeamDistanceModel a b c x y :=
  (abs_nonneg _).trans (le_max_left _ _)

theorem pantsSeamDistanceError_pos {ε : ℝ} (hε : 0 < ε) :
    0 < pantsSeamDistanceError ε := by
  apply Real.log_pos
  have h := pantsSeamUpperFactor_pos hε
  linarith

private theorem seam_cosh_product_lower (x y : ℝ) :
    Real.exp (|x| + |y|) / 4 ≤ Real.cosh x * Real.cosh y := by
  have hx := seam_exp_abs_le_two_cosh x
  have hy := seam_exp_abs_le_two_cosh y
  calc
    Real.exp (|x| + |y|) / 4 = (Real.exp |x| / 2) * (Real.exp |y| / 2) := by
      rw [Real.exp_add]
      ring
    _ ≤ Real.cosh x * Real.cosh y := by
      apply mul_le_mul
      · linarith
      · linarith
      · positivity
      · exact (Real.cosh_pos _).le

private theorem seam_cosh_product_upper (x y : ℝ) :
    Real.cosh x * Real.cosh y ≤ Real.exp (|x| + |y|) := by
  rw [Real.exp_add]
  exact mul_le_mul (seam_cosh_le_exp_abs x) (seam_cosh_le_exp_abs y)
    (Real.cosh_pos _).le (Real.exp_pos _).le

/-- The lower estimate has no lower bound assumption on the cuff lengths. -/
theorem pantsSeamDistanceModel_le {a b c x y D : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hD : 0 ≤ D)
    (hcosh : Real.cosh D = Real.cosh (x - y) +
      pantsSeamCoefficient a b c * Real.cosh x * Real.cosh y) :
    pantsSeamDistanceModel a b c x y ≤ D := by
  have hk := pantsSeamCoefficient_pos (c := c) ha hb
  have hprod := mul_pos (Real.cosh_pos x) (Real.cosh_pos y)
  have hbase : |x - y| ≤ D := by
    apply (Real.cosh_strictMonoOn.le_iff_le (abs_nonneg _) hD).mp
    rw [Real.cosh_abs, hcosh]
    nlinarith
  have htail : |x| + |y| + pantsSeamExponent a b c ≤ D := by
    set Q := |x| + |y| + pantsSeamExponent a b c
    by_cases hQ : Q ≤ 0
    · exact hQ.trans hD
    have hQ0 : 0 ≤ Q := (lt_of_not_ge hQ).le
    have hcoef := pantsSeamCoefficient_lower ha hb hc
    have hmul : Real.exp Q / 2 ≤ pantsSeamCoefficient a b c * Real.cosh x * Real.cosh y := by
      calc
        Real.exp Q / 2 = (2 * Real.exp (pantsSeamExponent a b c)) *
            (Real.exp (|x| + |y|) / 4) := by
          rw [show Q = pantsSeamExponent a b c + (|x| + |y|) by dsimp [Q]; ring, Real.exp_add]
          ring
        _ ≤ pantsSeamCoefficient a b c * (Real.cosh x * Real.cosh y) := by
          exact mul_le_mul hcoef (seam_cosh_product_lower x y) (by positivity) hk.le
        _ = _ := by ring
    have hneg : Real.exp (-Q) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hcoshQ : Real.cosh Q ≤ Real.cosh D := by
      rw [Real.cosh_eq Q, hcosh]
      have hone := Real.one_le_cosh (x - y)
      linarith
    exact (Real.cosh_strictMonoOn.le_iff_le hQ0 hD).mp hcoshQ
  exact max_le hbase htail

/-- Both cuffs bounded below give a uniform additive upper error. -/
theorem pantsSeamDistance_le_model_add_error {ε a b c x y D : ℝ}
    (hε : 0 < ε) (ha : ε ≤ a) (hb : ε ≤ b) (hc : 0 ≤ c)
    (hcosh : Real.cosh D = Real.cosh (x - y) +
      pantsSeamCoefficient a b c * Real.cosh x * Real.cosh y) :
    D ≤ pantsSeamDistanceModel a b c x y + pantsSeamDistanceError ε := by
  set H := pantsSeamDistanceModel a b c x y
  set Q := |x| + |y| + pantsSeamExponent a b c
  set K := pantsSeamUpperFactor ε
  have hK : 0 < K := pantsSeamUpperFactor_pos hε
  have hcoef := pantsSeamCoefficient_upper hε ha hb hc
  have hbase : Real.cosh (x - y) ≤ Real.exp H :=
    (seam_cosh_le_exp_abs _).trans (Real.exp_le_exp.mpr (le_max_left _ _))
  have htail : pantsSeamCoefficient a b c * Real.cosh x * Real.cosh y ≤ K * Real.exp H := by
    calc
      pantsSeamCoefficient a b c * Real.cosh x * Real.cosh y =
          pantsSeamCoefficient a b c * (Real.cosh x * Real.cosh y) := by ring
      _ ≤ (K * Real.exp (pantsSeamExponent a b c)) * Real.exp (|x| + |y|) := by
        exact mul_le_mul hcoef (seam_cosh_product_upper x y)
          (mul_pos (Real.cosh_pos _) (Real.cosh_pos _)).le (by positivity)
      _ = K * Real.exp Q := by rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [Q]; ring
      _ ≤ K * Real.exp H := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (le_max_right _ _)) hK.le
  have hcoshU : Real.cosh D ≤ (1 + K) * Real.exp H := by rw [hcosh]; nlinarith
  have hexp : Real.exp D ≤ Real.exp (H + pantsSeamDistanceError ε) := by
    calc
      Real.exp D ≤ 2 * Real.cosh D := by
        rw [Real.cosh_eq]
        linarith [Real.exp_pos (-D)]
      _ ≤ 2 * ((1 + K) * Real.exp H) := by linarith
      _ = Real.exp (H + pantsSeamDistanceError ε) := by
        rw [Real.exp_add, pantsSeamDistanceError, Real.exp_log (by dsimp [K] at hK ⊢; linarith)]
        ring
  exact Real.exp_le_exp.mp hexp

/-- The two-sided signed estimate with one constant for all three half-lengths. -/
theorem pantsSeamDistance_bounds {ε a b c x y D : ℝ}
    (hε : 0 < ε) (ha : ε ≤ a) (hb : ε ≤ b) (hc : 0 ≤ c) (hD : 0 ≤ D)
    (hcosh : Real.cosh D = Real.cosh (x - y) +
      pantsSeamCoefficient a b c * Real.cosh x * Real.cosh y) :
    pantsSeamDistanceModel a b c x y ≤ D ∧
      D ≤ pantsSeamDistanceModel a b c x y + pantsSeamDistanceError ε :=
  ⟨pantsSeamDistanceModel_le (hε.trans_le ha) (hε.trans_le hb) hc hD hcosh,
    pantsSeamDistance_le_model_add_error hε ha hb hc hcosh⟩

end LowDimensionalTopology.Geometry.Hyperbolic
