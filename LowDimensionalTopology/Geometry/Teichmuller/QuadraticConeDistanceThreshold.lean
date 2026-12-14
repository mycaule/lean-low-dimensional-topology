module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticConeRadialCost
public import LowDimensionalTopology.Geometry.Teichmuller.TeichmullerZeroStretchSectors

/-! The exact criterion for a cone geodesic to pass through its apex. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC

private theorem norm_sub_one_lt_of_slit {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ‖z - 1‖ < ‖z‖ + 1 := by
  have hre : -‖z‖ < z.re := by
    rcases Complex.mem_slitPlane_iff.mp hz with hr | hi
    · linarith [norm_nonneg z]
    · have h := (Complex.abs_re_lt_norm.mpr hi)
      exact (abs_lt.mp h).1
  have hsq : ‖z - 1‖ ^ 2 = ‖z‖ ^ 2 + 1 - 2 * z.re := by
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, sub_zero]
    ring
  nlinarith [norm_nonneg (z - 1), norm_nonneg z]

/-- A developed straight chord is strictly shorter than the broken path
through the apex whenever the two rays lie in the strict cone sector. -/
theorem quadratic_cone_distance_lt_radial_of_sector
    (m : ℕ) (hm : 0 < m) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hsec : Real.cos (Real.pi / (((m : ℝ) + 2) / 2)) * ‖b / a‖ < (b / a).re) :
    metricDist univ (phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m)) a b <
      ENNReal.ofReal (‖a‖ ^ (((m : ℝ) + 2) / 2) + ‖b‖ ^ (((m : ℝ) + 2) / 2)) := by
  let c : ℝ := ((m : ℝ) + 2) / 2
  have hc : 1 < c := by
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    dsimp only [c]
    linarith
  have han : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hbn : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have harg := s25e_sector_strict hc (div_ne_zero hb ha) hsec
  have hslit := (s25e_cpow_cpow_inv hc (div_ne_zero hb ha) harg).1
  have hstrict := norm_sub_one_lt_of_slit hslit
  have hscaled : ‖a‖ ^ c * ‖(b / a) ^ (c : ℂ) - 1‖ < ‖a‖ ^ c + ‖b‖ ^ c := by
    have hmul := mul_lt_mul_of_pos_left hstrict (Real.rpow_pos_of_pos han c)
    have hnorm : ‖(b / a) ^ (c : ℂ)‖ = ‖b‖ ^ c / ‖a‖ ^ c := by
      rw [Complex.norm_cpow_real, norm_div, Real.div_rpow hbn.le han.le]
    rw [hnorm] at hmul
    have hcancel : ‖a‖ ^ c * (‖b‖ ^ c / ‖a‖ ^ c + 1) = ‖a‖ ^ c + ‖b‖ ^ c := by
      field_simp
      ring
    rwa [hcancel] at hmul
  let r : ℝ := ‖a‖ + ‖b‖ + 1
  have har : a ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff]
    dsimp only [r]
    linarith
  have hbr : b ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff]
    dsimp only [r]
    linarith
  obtain ⟨γ, hγ, hlen⟩ := s25e_sector_curve m (Nat.succ_le_of_lt hm) har hbr ha hsec
  have hγU : IsPathIn univ a b γ := ⟨hγ.1, hγ.2.1, hγ.2.2.1, subset_univ _⟩
  have hupper : metricDist univ
      (phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m)) a b ≤
        phiLength (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m) γ :=
    iInf₂_le_of_le γ hγU le_rfl
  rw [hlen] at hupper
  exact hupper.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hscaled)

/-- The actual cone distance equals the sum of the radial costs exactly
when neither side provides a shorter developed chord. -/
theorem quadratic_cone_distance_eq_radial_iff
    (m : ℕ) (hm : 0 < m) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    metricDist univ (phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m)) a b =
        ENNReal.ofReal (‖a‖ ^ (((m : ℝ) + 2) / 2) + ‖b‖ ^ (((m : ℝ) + 2) / 2)) ↔
      (b / a).re ≤ Real.cos (Real.pi / (((m : ℝ) + 2) / 2)) * ‖b / a‖ := by
  constructor
  · intro heq
    by_contra hsep
    have hlt := quadratic_cone_distance_lt_radial_of_sector m hm ha hb (lt_of_not_ge hsep)
    exact hlt.ne heq
  · intro hsep
    let c : ℝ := ((m : ℝ) + 2) / 2
    let Q : ℂ → ℂ := fun w => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m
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
    have hGb : G b = ‖a‖ ^ c + ‖b‖ ^ c := by
      change (if Real.cos (Real.pi / c) * ‖b / a‖ ≤ (b / a).re then
        ‖a‖ ^ c * ‖(b / a) ^ (c : ℂ) - 1‖ else ‖a‖ ^ c + ‖b‖ ^ c) = _
      by_cases hsec : Real.cos (Real.pi / c) * ‖b / a‖ ≤ (b / a).re
      · rw [ite_eq_left hsec]
        exact s25e_cone_boundary_val hc ha hb (le_antisymm hsec hsep)
      · exact ite_eq_right hsec
    have hG : ∀ x : ℂ, ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ y : ℂ, ‖y - x‖ < δ →
        |G y - G x| ≤ (c * ‖x‖ ^ (c - 1) + ε) * ‖y - x‖ := by
      intro x ε hε
      exact s25e_cone_pt hc ha (G := G) (fun _ => rfl) x hε
    have hlower : ENNReal.ofReal (‖a‖ ^ c + ‖b‖ ^ c) ≤ metricDist univ (phiDensity Q) a b := by
      unfold metricDist
      refine le_iInf₂ fun γ hγ => ?_
      have h := s25e_cone_lower m hG hGa hγ
      rw [hGb] at h
      exact h
    let r : ℝ := ‖a‖ + ‖b‖ + 1
    have har : a ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff]
      dsimp only [r]
      linarith [norm_nonneg b]
    have hbr : b ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff]
      dsimp only [r]
      linarith [norm_nonneg a]
    obtain ⟨γ, hγ, hlen⟩ := s25e_apex_curve m (Nat.succ_le_of_lt hm) har hbr
    have hγU : IsPathIn univ a b γ := ⟨hγ.1, hγ.2.1, hγ.2.2.1, subset_univ _⟩
    have hupper : metricDist univ (phiDensity Q) a b ≤ ENNReal.ofReal (‖a‖ ^ c + ‖b‖ ^ c) := by
      have hle : metricDist univ (phiDensity Q) a b ≤ phiLength Q γ :=
        iInf₂_le_of_le γ hγU le_rfl
      rw [hlen] at hle
      exact hle
    exact le_antisymm hupper hlower

end LowDimensionalTopology.Geometry.Teichmuller
