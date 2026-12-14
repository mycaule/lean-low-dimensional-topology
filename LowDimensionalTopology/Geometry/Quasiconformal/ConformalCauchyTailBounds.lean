module

public import LowDimensionalTopology.Geometry.Quasiconformal.ConformalCauchyLocalBounds

/-!
# The original first-order integrands dominate the off-diagonal derivative

The anchor-normalized ordinary Cauchy integrand stays combined throughout.
Distance separation bounds the two rational multipliers relating its
derivative and the pulled derivative to the given first-order densities.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set Metric Filter MeasureTheory Topology

namespace LowDimensionalTopology.Geometry.Quasiconformal

open LiZhongQC

private theorem cauchy_ratio_half {b c y : ℂ} {r : ℝ} (hr : 0 < r)
    (hy : r ≤ ‖y - b‖) (hc : ‖c - b‖ ≤ r / 2) :
    0 < ‖y - c‖ ∧ ‖(y - b) / (y - c)‖ ≤ 2 ∧
      1 / ‖y - c‖ ≤ 2 / r := by
  have ht := norm_sub_le_norm_sub_add_norm_sub y c b
  have hA : 0 < ‖y - b‖ := hr.trans_le hy
  have hB : 0 < ‖y - c‖ := by linarith
  have hAB : ‖y - b‖ ≤ 2 * ‖y - c‖ := by linarith
  refine ⟨hB, ?_, ?_⟩
  · rw [norm_div]
    exact (div_le_iff₀ hB).2 hAB
  · have hhalf : r / 2 ≤ ‖y - c‖ := by linarith
    calc
      1 / ‖y - c‖ ≤ 1 / (r / 2) := one_div_le_one_div_of_le (half_pos hr) hhalf
      _ = 2 / r := by field_simp

/-- Away from the evaluation point, the derivative of the ordinary
Cauchy kernel is controlled by the original anchor-normalized density. -/
theorem conformalCauchy_ordinary_tail_bound {x v y a h : ℂ} {r : ℝ}
    (hr : 0 < r) (hy : r ≤ ‖y - x‖) (hv : ‖v - x‖ ≤ r / 2)
    (hxa : x ≠ a) (hya : y ≠ a) :
    ‖h / (y - v) ^ 2‖ ≤
      (4 / ‖x - a‖ * (1 + ‖x - a‖ / r)) *
        ‖h * (1 / (y - x) - 1 / (y - a))‖ := by
  obtain ⟨hB, hratio, _⟩ := cauchy_ratio_half hr hy hv
  have hA : 0 < ‖y - x‖ := hr.trans_le hy
  have hd : 0 < ‖x - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxa)
  have hyx : y - x ≠ 0 := norm_ne_zero_iff.mp hA.ne'
  have hyv : y - v ≠ 0 := norm_ne_zero_iff.mp hB.ne'
  have hax : x - a ≠ 0 := sub_ne_zero.mpr hxa
  have hanchor : ‖(y - a) / (y - x)‖ ≤ 1 + ‖x - a‖ / r := by
    rw [norm_div]
    calc
      ‖y - a‖ / ‖y - x‖ ≤ (‖y - x‖ + ‖x - a‖) / ‖y - x‖ :=
        div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub y x a) hA.le
      _ = 1 + ‖x - a‖ / ‖y - x‖ := by field_simp
      _ ≤ 1 + ‖x - a‖ / r := by
        exact add_le_add le_rfl (div_le_div₀ hd.le le_rfl hr hy)
  have hEq : h / (y - v) ^ 2 =
      (h * (1 / (y - x) - 1 / (y - a))) *
        ((y - x) / (y - v)) ^ 2 * ((y - a) / (y - x)) / (x - a) := by
    field_simp [hyx, hyv, hax, sub_ne_zero.mpr hya]
    ring
  rw [hEq, norm_div, norm_mul, norm_mul, norm_pow]
  calc
    _ ≤ (‖h * (1 / (y - x) - 1 / (y - a))‖ * 2 ^ 2 *
        (1 + ‖x - a‖ / r)) / ‖x - a‖ := by
      apply div_le_div_of_nonneg_right _ hd.le
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hratio 2) (norm_nonneg _))
        hanchor (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Image separation controls the pulled derivative by the original
ordinary pulled Cauchy density at the fixed evaluation point. -/
theorem conformalCauchy_pulled_tail_bound {F : ℂ → ℂ} {x v y h : ℂ} {ε M : ℝ}
    (hε : 0 < ε) (hM : 0 ≤ M) (hy : ε ≤ ‖F y - F x‖)
    (hv : ‖F v - F x‖ ≤ ε / 2) (hDv : ‖deriv F v‖ ≤ M) :
    ‖h * deriv F v * deriv F y / (F v - F y) ^ 2‖ ≤
      (4 * M / ε) * ‖h * deriv F y / (F y - F x)‖ := by
  obtain ⟨hB, hratio, hinv⟩ := cauchy_ratio_half hε hy hv
  have hA : 0 < ‖F y - F x‖ := hε.trans_le hy
  have hFyFx : F y - F x ≠ 0 := norm_ne_zero_iff.mp hA.ne'
  have hFyFv : F y - F v ≠ 0 := norm_ne_zero_iff.mp hB.ne'
  have hEq : h * deriv F v * deriv F y / (F v - F y) ^ 2 =
      (h * deriv F y / (F y - F x)) * deriv F v *
        ((F y - F x) / (F y - F v)) * (1 / (F y - F v)) := by
    rw [sub_sq_comm (F v) (F y)]
    field_simp [hFyFx, hFyFv]
  have hinv' : ‖(1 : ℂ) / (F y - F v)‖ ≤ 2 / ε := by
    simpa only [norm_div, norm_one] using hinv
  rw [hEq, norm_mul, norm_mul, norm_mul]
  calc
    _ ≤ (‖h * deriv F y / (F y - F x)‖ * M * 2) * (2 / ε) := by
      exact mul_le_mul
        (mul_le_mul
          (mul_le_mul_of_nonneg_left hDv (norm_nonneg _)) hratio (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) hM))
        hinv' (norm_nonneg _) (by positivity)
    _ = _ := by ring

end LowDimensionalTopology.Geometry.Quasiconformal
