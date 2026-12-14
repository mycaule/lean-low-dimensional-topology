/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.PantsReturnCoefficient
public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.PantsSeamDistanceBounds

/-! Uniform additive distance bounds for a same-cuff returning arc. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- A convex homogeneous model: a maximum of the direct signed displacement
and the sum of two maxima of homogeneous linear expressions. -/
def pantsReturnDistanceModel (a b c x y : ℝ) : ℝ :=
  max |x - y| (pantsReturnProfileModel a b c x + pantsReturnProfileModel a b c y)

def pantsReturnDistanceError (ε : ℝ) : ℝ :=
  Real.log (2 * (1 + 8 * (pantsReturnUpperFactor ε) ^ 2))

theorem pantsReturnDistanceModel_nonneg (a b c x y : ℝ) :
    0 ≤ pantsReturnDistanceModel a b c x y := (abs_nonneg _).trans (le_max_left _ _)

theorem pantsReturnDistanceError_pos (ε : ℝ) : 0 < pantsReturnDistanceError ε := by
  apply Real.log_pos
  nlinarith [sq_nonneg (pantsReturnUpperFactor ε)]

/-- The exact lower bound has no uniform cuff lower bound. -/
theorem pantsReturnDistanceModel_le {a b c x y D : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hD : 0 ≤ D)
    (hcosh : Real.cosh D = Real.cosh (x - y) +
      2 * pantsReturnProfile a b c x * pantsReturnProfile a b c y) :
    pantsReturnDistanceModel a b c x y ≤ D := by
  have hpx := pantsReturnProfile_pos (b := b) (c := c) ha x
  have hpy := pantsReturnProfile_pos (b := b) (c := c) ha y
  have hbase : |x - y| ≤ D := by
    apply (Real.cosh_strictMonoOn.le_iff_le (abs_nonneg _) hD).mp
    rw [Real.cosh_abs, hcosh]
    nlinarith
  have htail : pantsReturnProfileModel a b c x + pantsReturnProfileModel a b c y ≤ D := by
    set Q := pantsReturnProfileModel a b c x + pantsReturnProfileModel a b c y
    by_cases hQ : Q ≤ 0
    · exact hQ.trans hD
    have hQ0 : 0 ≤ Q := (lt_of_not_ge hQ).le
    have hmul : Real.exp Q / 2 ≤ 2 * pantsReturnProfile a b c x * pantsReturnProfile a b c y := by
      have hh := mul_le_mul (pantsReturnProfile_lower ha hb hc x)
        (pantsReturnProfile_lower ha hb hc y) (by positivity) hpx.le
      rw [show Real.exp Q / 2 = 2 * ((Real.exp (pantsReturnProfileModel a b c x) / 2) *
        (Real.exp (pantsReturnProfileModel a b c y) / 2)) by dsimp [Q]; rw [Real.exp_add]; ring]
      nlinarith
    have hneg : Real.exp (-Q) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hcoshQ : Real.cosh Q ≤ Real.cosh D := by
      rw [Real.cosh_eq Q, hcosh]
      have hone := Real.one_le_cosh (x - y)
      linarith
    exact (Real.cosh_strictMonoOn.le_iff_le hQ0 hD).mp hcoshQ
  exact max_le hbase htail

/-- A positive lower bound for the returning cuff alone controls the entire
additive error; the other two half cuff lengths may tend to zero. -/
theorem pantsReturnDistance_le_model_add_error {ε a b c x y D : ℝ}
    (hε : 0 < ε) (ha : ε ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hcosh : Real.cosh D = Real.cosh (x - y) +
      2 * pantsReturnProfile a b c x * pantsReturnProfile a b c y) :
    D ≤ pantsReturnDistanceModel a b c x y + pantsReturnDistanceError ε := by
  set H := pantsReturnDistanceModel a b c x y
  set Q := pantsReturnProfileModel a b c x + pantsReturnProfileModel a b c y
  set K := pantsReturnUpperFactor ε
  have hK : 0 < K := pantsReturnUpperFactor_pos hε
  have hbase : Real.cosh (x - y) ≤ Real.exp H :=
    (seam_cosh_le_exp_abs _).trans (Real.exp_le_exp.mpr (le_max_left _ _))
  have htail : 2 * pantsReturnProfile a b c x * pantsReturnProfile a b c y ≤
      8 * K ^ 2 * Real.exp H := by
    have hh := mul_le_mul (pantsReturnProfile_upper hε ha hb hc x)
      (pantsReturnProfile_upper hε ha hb hc y) (pantsReturnProfile_pos (hε.trans_le ha) y).le
      (by positivity)
    have he : Real.exp Q ≤ Real.exp H := Real.exp_le_exp.mpr (le_max_right _ _)
    have hh' := mul_le_mul_of_nonneg_left he (show 0 ≤ 8 * K ^ 2 by positivity)
    dsimp only [Q] at hh'
    rw [Real.exp_add] at hh'
    nlinarith
  have hcoshU : Real.cosh D ≤ (1 + 8 * K ^ 2) * Real.exp H := by
    rw [hcosh]
    linarith
  have hexp : Real.exp D ≤ Real.exp (H + pantsReturnDistanceError ε) := by
    calc
      Real.exp D ≤ 2 * Real.cosh D := by
        rw [Real.cosh_eq]
        linarith [Real.exp_pos (-D)]
      _ ≤ 2 * ((1 + 8 * K ^ 2) * Real.exp H) := by linarith
      _ = Real.exp (H + pantsReturnDistanceError ε) := by
        rw [Real.exp_add, pantsReturnDistanceError, Real.exp_log (by positivity)]
        dsimp [K]
        ring
  exact Real.exp_le_exp.mp hexp

end LowDimensionalTopology.Geometry.Hyperbolic
