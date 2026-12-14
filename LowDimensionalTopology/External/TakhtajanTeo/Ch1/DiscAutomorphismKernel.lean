/-
Selected full Blaschke kernel cancellation proof from
xiaodaonaoyangyang-prog/takhtajan_teo_wp,
TakhtajanTeo/Ch1/S8Gamma85.lean, commit
8f343944cb72613d5e5b76e23e6717ee06079637. Apache-2.0.
The finite algebraic identity and its original disc hypotheses are unchanged.
-/
module

public import LowDimensionalTopology.External.LiZhongQC.Lemmas.DiscAutomorphism

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set Metric
open scoped ComplexConjugate

namespace TakhtajanTeo
open LiZhongQC

/-- The derivative factors of a disc automorphism cancel in the disc kernel. -/
theorem s8g_c_mob {c a X Y : ℂ} (hc : ‖c‖ = 1) (ha : ‖a‖ < 1)
    (hX : ‖X‖ < 1) (hY : ‖Y‖ < 1) :
    c * ((1 - a * conj a) / (1 - conj a * X) ^ 2) *
        conj (c * ((1 - a * conj a) / (1 - conj a * Y) ^ 2)) /
        (1 - c * blaschke a X * conj (c * blaschke a Y)) ^ 2 =
      1 / (1 - X * conj Y) ^ 2 := by
  have hcc : c * conj c = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num
  have hX0 := blaschke_den_ne_zero ha hX
  have hY0 := blaschke_den_ne_zero ha hY
  have hY0' : (1 : ℂ) - a * conj Y ≠ 0 := by
    intro h
    apply hY0
    have := congrArg conj h
    simpa [map_sub, map_mul] using this
  have haa : (1 : ℂ) - a * conj a ≠ 0 := one_sub_mul_conj_ne_zero ha
  have hXY : (1 : ℂ) - X * conj Y ≠ 0 := by
    intro h
    have h1 : ‖X * conj Y‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
    rw [norm_mul, Complex.norm_conj] at h1
    nlinarith [norm_nonneg X, norm_nonneg Y]
  have hX0' : (1 : ℂ) - X * conj a ≠ 0 := by rw [mul_comm]; exact hX0
  have hY0'' : (1 : ℂ) - conj Y * a ≠ 0 := by rw [mul_comm]; exact hY0'
  have hkey : (1 : ℂ) - c * blaschke a X * conj (c * blaschke a Y) =
      (1 - a * conj a) * (1 - X * conj Y) /
        ((1 - conj a * X) * (1 - a * conj Y)) := by
    unfold blaschke
    simp only [map_mul, map_div₀, map_sub, map_one, Complex.conj_conj]
    rw [show c * ((X - a) / (1 - conj a * X)) *
        (conj c * ((conj Y - conj a) / (1 - a * conj Y))) =
      (c * conj c) * ((X - a) / (1 - conj a * X) *
        ((conj Y - conj a) / (1 - a * conj Y))) by ring, hcc, one_mul]
    field_simp
    ring
  rw [hkey]
  simp only [map_mul, map_div₀, map_sub, map_one, map_pow, Complex.conj_conj]
  rw [show c * ((1 - a * conj a) / (1 - conj a * X) ^ 2) *
      (conj c * ((1 - conj a * a) / (1 - a * conj Y) ^ 2)) =
    (c * conj c) * ((1 - a * conj a) / (1 - conj a * X) ^ 2 *
      ((1 - conj a * a) / (1 - a * conj Y) ^ 2)) by ring, hcc, one_mul]
  field_simp

end TakhtajanTeo
