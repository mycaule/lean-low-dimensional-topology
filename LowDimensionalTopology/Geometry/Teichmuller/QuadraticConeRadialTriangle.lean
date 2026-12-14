module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticConeDistanceThreshold

/-! A point between the apex and another point lies on the same positive ray. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC

private theorem cone_potential_lower (m : ℕ) (hm : 0 < m) {a b : ℂ} (ha : a ≠ 0) :
    ENNReal.ofReal
      (if Real.cos (Real.pi / (((m : ℝ) + 2) / 2)) * ‖b / a‖ ≤ (b / a).re then
        ‖a‖ ^ (((m : ℝ) + 2) / 2) * ‖(b / a) ^ ((((m : ℝ) + 2) / 2 : ℝ) : ℂ) - 1‖
       else ‖a‖ ^ (((m : ℝ) + 2) / 2) + ‖b‖ ^ (((m : ℝ) + 2) / 2)) ≤
      metricDist univ (phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m)) a b := by
  let c : ℝ := ((m : ℝ) + 2) / 2
  have hc : 1 < c := by
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    dsimp only [c]
    linarith
  let G : ℂ → ℝ := fun w =>
    if Real.cos (Real.pi / c) * ‖w / a‖ ≤ (w / a).re then
      ‖a‖ ^ c * ‖(w / a) ^ (c : ℂ) - 1‖ else ‖a‖ ^ c + ‖w‖ ^ c
  have hGa : G a = 0 := by
    have hsec : Real.cos (Real.pi / c) * ‖a / a‖ ≤ (a / a).re := by
      simpa only [div_self ha, norm_one, mul_one, Complex.one_re] using Real.cos_le_one (Real.pi / c)
    simp only [G, ite_eq_left hsec, div_self ha, Complex.one_cpow, sub_self, norm_zero, mul_zero]
  have hG : ∀ x : ℂ, ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ y : ℂ, ‖y - x‖ < δ →
      |G y - G x| ≤ (c * ‖x‖ ^ (c - 1) + ε) * ‖y - x‖ := by
    intro x ε hε
    exact s25e_cone_pt hc ha (G := G) (fun _ => rfl) x hε
  refine le_iInf₂ fun γ hγ => ?_
  exact s25e_cone_lower m hG hGa hγ

/-- Equality in the radial triangle inequality forces two nonzero cone
points to lie on one positive ray in the original coordinate. -/
theorem quadratic_cone_positive_ray_of_radial_triangle
    (m : ℕ) (hm : 0 < m) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (htriangle : ENNReal.ofReal (‖a‖ ^ (((m : ℝ) + 2) / 2)) +
      metricDist univ (phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m)) a b =
        ENNReal.ofReal (‖b‖ ^ (((m : ℝ) + 2) / 2))) :
    ∃ r : ℝ, 0 < r ∧ b = (r : ℂ) * a := by
  let c : ℝ := ((m : ℝ) + 2) / 2
  let D := metricDist univ (phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m)) a b
  change ENNReal.ofReal (‖a‖ ^ c) + D = ENNReal.ofReal (‖b‖ ^ c) at htriangle
  have hc : 1 < c := by
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    dsimp only [c]
    linarith
  have hA : 0 < ‖a‖ ^ c := Real.rpow_pos_of_pos (norm_pos_iff.mpr ha) c
  have hB : 0 < ‖b‖ ^ c := Real.rpow_pos_of_pos (norm_pos_iff.mpr hb) c
  have hDtop : D ≠ ⊤ := by
    have hle : D ≤ ENNReal.ofReal (‖b‖ ^ c) := le_add_self.trans_eq htriangle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hreal : ‖a‖ ^ c + D.toReal = ‖b‖ ^ c := by
    have h := congrArg ENNReal.toReal htriangle
    rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top hDtop,
      ENNReal.toReal_ofReal hA.le, ENNReal.toReal_ofReal hB.le] at h
  have hsec : Real.cos (Real.pi / c) * ‖b / a‖ < (b / a).re := by
    by_contra hnot
    have heq := (quadratic_cone_distance_eq_radial_iff m hm ha hb).mpr (le_of_not_gt hnot)
    have hD : D.toReal = ‖a‖ ^ c + ‖b‖ ^ c := by
      change (metricDist univ (phiDensity (fun w : ℂ =>
        (((m : ℂ) + 2) / 2) ^ 2 * w ^ m)) a b).toReal = _
      rw [heq, ENNReal.toReal_ofReal (by positivity)]
    linarith
  let z : ℂ := (b / a) ^ (c : ℂ)
  have hnorm : ‖z‖ = ‖b‖ ^ c / ‖a‖ ^ c := by
    change ‖(b / a) ^ (c : ℂ)‖ = _
    rw [Complex.norm_cpow_real, norm_div,
      Real.div_rpow (norm_nonneg _) (norm_nonneg _)]
  have hnormpos : 0 < ‖z‖ := by rw [hnorm]; exact div_pos hB hA
  have hlower : ‖a‖ ^ c * ‖z - 1‖ ≤ D.toReal := by
    have h := cone_potential_lower m hm ha (b := b)
    rw [ite_eq_left hsec.le] at h
    change ENNReal.ofReal (‖a‖ ^ c * ‖z - 1‖) ≤ D at h
    have htoreal := ENNReal.toReal_mono hDtop h
    simpa only [ENNReal.toReal_ofReal (by positivity :
      0 ≤ ‖a‖ ^ c * ‖z - 1‖)] using htoreal
  have hBnorm : ‖b‖ ^ c = ‖a‖ ^ c * ‖z‖ := by rw [hnorm]; field_simp
  have hnormle : 1 + ‖z - 1‖ ≤ ‖z‖ := by
    apply (mul_le_mul_iff_right₀ hA).mp
    nlinarith [hBnorm]
  have hnormge : ‖z‖ ≤ 1 + ‖z - 1‖ := by
    have h := norm_add_le (1 : ℂ) (z - 1)
    have he : (1 : ℂ) + (z - 1) = z := by ring
    rwa [he, norm_one] at h
  have hnormeq := le_antisymm hnormge hnormle
  have hzre : z.re = ‖z‖ := by
    have hsq : ‖z - 1‖ ^ 2 = ‖z‖ ^ 2 + 1 - 2 * z.re := by
      rw [Complex.sq_norm, Complex.sq_norm]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re,
        Complex.sub_im, Complex.one_im, sub_zero]
      ring
    nlinarith
  have hzim : z.im = 0 :=
    Complex.abs_re_eq_norm.mp (by rw [hzre, abs_of_nonneg (norm_nonneg _)])
  have hz : z = (‖z‖ : ℂ) := by
    apply Complex.ext
    · simpa only [Complex.ofReal_re] using hzre
    · simpa only [Complex.ofReal_im] using hzim
  have harg := s25e_sector_strict hc (div_ne_zero hb ha) hsec
  have hinv := (s25e_cpow_cpow_inv hc (div_ne_zero hb ha) harg).2
  have hratio : b / a = ((‖z‖ ^ (1 / c) : ℝ) : ℂ) := by
    calc
      b / a = z ^ ((1 / c : ℝ) : ℂ) := hinv.symm
      _ = (‖z‖ : ℂ) ^ ((1 / c : ℝ) : ℂ) :=
        congrArg (fun w : ℂ => w ^ ((1 / c : ℝ) : ℂ)) hz
      _ = ((‖z‖ ^ (1 / c) : ℝ) : ℂ) := (Complex.ofReal_cpow hnormpos.le _).symm
  refine ⟨‖z‖ ^ (1 / c), Real.rpow_pos_of_pos hnormpos _, ?_⟩
  exact (div_mul_cancel₀ b ha).symm.trans (congrArg (fun w : ℂ => w * a) hratio)

end LowDimensionalTopology.Geometry.Teichmuller
