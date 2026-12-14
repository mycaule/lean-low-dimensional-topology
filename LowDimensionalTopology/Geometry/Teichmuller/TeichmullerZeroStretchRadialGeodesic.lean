module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticConeDistanceThreshold

/-! Zero stretches preserve the actual shortest radial joins and their clocks. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC

private theorem lipschitzOnWith_Icc_glue {Y : Type*} [PseudoMetricSpace Y]
    {g : ℝ → Y} {s τ t : ℝ} {K : NNReal}
    (hL : LipschitzOnWith K g (Icc s τ)) (hR : LipschitzOnWith K g (Icc τ t)) :
    LipschitzOnWith K g (Icc s t) := by
  have hord (u : ℝ) (hu : u ∈ Icc s t) (v : ℝ) (hv : v ∈ Icc s t)
      (huv : u ≤ v) : dist (g u) (g v) ≤ K * dist u v := by
    by_cases hvτ : v ≤ τ
    · exact hL.dist_le_mul u ⟨hu.1, huv.trans hvτ⟩ v ⟨hv.1, hvτ⟩
    by_cases hτu : τ ≤ u
    · exact hR.dist_le_mul u ⟨hτu, hu.2⟩ v ⟨hτu.trans huv, hv.2⟩
    have huτ : u ≤ τ := (lt_of_not_ge hτu).le
    have hτv : τ ≤ v := (lt_of_not_ge hvτ).le
    calc
      dist (g u) (g v) ≤ dist (g u) (g τ) + dist (g τ) (g v) := dist_triangle _ _ _
      _ ≤ K * dist u τ + K * dist τ v :=
        add_le_add (hL.dist_le_mul u ⟨hu.1, huτ⟩ τ ⟨hu.1.trans huτ, le_rfl⟩)
          (hR.dist_le_mul τ ⟨le_rfl, hτv.trans hv.2⟩ v ⟨hτv, hv.2⟩)
      _ = K * dist u v := by
        rw [Real.dist_eq, Real.dist_eq, Real.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr huτ), abs_of_nonpos (sub_nonpos.mpr hτv),
          abs_of_nonpos (sub_nonpos.mpr huv)]
        ring
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rcases le_total u v with huv | hvu
  · exact hord u hu v hv huv
  · simpa only [dist_comm] using hord v hv u hu hvu

private theorem zeroStretch_ray_linear {k : ℝ} (m : ℕ) {v z : ℂ}
    (hv : ‖v‖ = 1) (hz : ∃ r : ℝ, 0 ≤ r ∧ z = (r : ℂ) * v) :
    teichStretchZero k m z = (teichStretchZero k m v / v) * z := by
  have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
  obtain ⟨r, hr, rfl⟩ := hz
  rcases eq_or_lt_of_le hr with hr0 | hr0
  · rw [← hr0]
    simp only [Complex.ofReal_zero, zero_mul, teichStretchZero, ↓reduceIte, mul_zero]
  · rw [teichStretchZero_ofReal_mul hr0]
    field_simp

/-- A zero stretch is Lipschitz on a supplied two-ray path in the same
parameter, including at the common apex. -/
theorem lipschitzOn_teichStretchZero_radial_join
    {k : ℝ} (m : ℕ) {s τ t : ℝ} {f : ℝ → ℂ} {K : NNReal}
    (hf : LipschitzOnWith K f (Icc s t))
    (vL vR : ℂ) (hvL : ‖vL‖ = 1) (hvR : ‖vR‖ = 1)
    (hrL : ∀ u ∈ Icc s τ, ∃ r : ℝ, 0 ≤ r ∧ f u = (r : ℂ) * vL)
    (hrR : ∀ u ∈ Icc τ t, ∃ r : ℝ, 0 ≤ r ∧ f u = (r : ℂ) * vR)
    (hs : s ≤ τ) (ht : τ ≤ t) :
    ∃ C : NNReal, LipschitzOnWith C (fun u => teichStretchZero k m (f u)) (Icc s t) := by
  let cL := teichStretchZero k m vL / vL
  let cR := teichStretchZero k m vR / vR
  have hside (v : ℂ) (hv : ‖v‖ = 1) (l r : ℝ)
      (hsub : Icc l r ⊆ Icc s t)
      (hray : ∀ u ∈ Icc l r, ∃ ρ : ℝ, 0 ≤ ρ ∧ f u = (ρ : ℂ) * v) :
      LipschitzOnWith (‖teichStretchZero k m v / v‖₊ * K)
        (fun u => teichStretchZero k m (f u)) (Icc l r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu w hw
    rw [zeroStretch_ray_linear m hv (hray u hu), zeroStretch_ray_linear m hv (hray w hw),
      Complex.dist_eq, ← mul_sub, norm_mul]
    change _ ≤ ‖teichStretchZero k m v / v‖ * (K : ℝ) * dist u w
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Complex.dist_eq] using hf.dist_le_mul u (hsub hu) w (hsub hw))
      (norm_nonneg _)
  have hL := hside vL hvL s τ (Icc_subset_Icc le_rfl ht) hrL
  have hR := hside vR hvR τ t (Icc_subset_Icc hs le_rfl) hrR
  let C : NNReal := max (‖cL‖₊ * K) (‖cR‖₊ * K)
  refine ⟨C, lipschitzOnWith_Icc_glue (τ := τ) ?_ ?_⟩
  · exact hL.weaken (le_max_left _ _)
  · exact hR.weaken (le_max_right _ _)

private theorem zeroStretch_ray_image {k : ℝ} (hk0 : 0 ≤ k) (hk : k < 1)
    (m : ℕ) {v : ℂ} (hv : ‖v‖ = 1) {z : ℂ}
    (hz : ∃ r : ℝ, 0 ≤ r ∧ z = (r : ℂ) * v) :
    ∃ r : ℝ, 0 ≤ r ∧ teichStretchZero k m z = (r : ℂ) *
      (teichStretchZero k m v / (‖teichStretchZero k m v‖ : ℂ)) := by
  have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
  have hTv := teichStretchZero_ne_zero hk0 hk m hv0
  have hn : (‖teichStretchZero k m v‖ : ℂ) ≠ 0 := by
    exact_mod_cast (norm_ne_zero_iff.mpr hTv)
  obtain ⟨r, hr, rfl⟩ := hz
  refine ⟨r * ‖teichStretchZero k m v‖, mul_nonneg hr (norm_nonneg _), ?_⟩
  rcases eq_or_lt_of_le hr with hr0 | hr0
  · rw [← hr0]
    simp only [Complex.ofReal_zero, zero_mul, teichStretchZero, ↓reduceIte]
  · rw [teichStretchZero_ofReal_mul hr0]
    push_cast
    field_simp

/-- The same embedded radial path remains a shortest cone path after a zero
stretch. Its original parameter is retained through the apex. -/
theorem teichStretchZero_radial_join_minimum
    {k : ℝ} (hk0 : 0 ≤ k) (hk : k < 1) (m : ℕ) (hm : 0 < m)
    {s τ t : ℝ} (hs : s < τ) (ht : τ < t)
    {f : ℝ → ℂ} {K : NNReal} (hf : LipschitzOnWith K f (Icc s t))
    (hi : InjOn f (Icc s t)) (hτ : f τ = 0)
    (vL vR : ℂ) (hvL : ‖vL‖ = 1) (hvR : ‖vR‖ = 1)
    (hrL : ∀ u ∈ Icc s τ, ∃ r : ℝ, 0 ≤ r ∧ f u = (r : ℂ) * vL)
    (hrR : ∀ u ∈ Icc τ t, ∃ r : ℝ, 0 ≤ r ∧ f u = (r : ℂ) * vR)
    (hmin : (∫⁻ u in Ioo s t,
      phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m) (f u) * ‖deriv f u‖ₑ) =
      metricDist univ (phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m)) (f s) (f t)) :
    (∫⁻ u in Ioo s t,
      phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m) (teichStretchZero k m (f u)) *
        ‖deriv (fun v => teichStretchZero k m (f v)) u‖ₑ) =
      metricDist univ (phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m))
        (teichStretchZero k m (f s)) (teichStretchZero k m (f t)) := by
  let H := teichStretchZero k m
  have hfs : f s ≠ 0 := fun he => hs.ne (hi ⟨le_rfl, (hs.trans ht).le⟩ ⟨hs.le, ht.le⟩
    (he.trans hτ.symm))
  have hft : f t ≠ 0 := fun he => ht.ne' (hi ⟨(hs.trans ht).le, le_rfl⟩ ⟨hs.le, ht.le⟩
    (he.trans hτ.symm))
  have hcost := quadratic_cone_radial_join_integral m hm hs ht hf hi hτ vL vR hvL hvR hrL hrR
  have hsep := (quadratic_cone_distance_eq_radial_iff m hm hfs hft).mp (hmin.symm.trans hcost)
  have hsepH : (H (f t) / H (f s)).re ≤
      Real.cos (Real.pi / (((m : ℝ) + 2) / 2)) * ‖H (f t) / H (f s)‖ := by
    apply le_of_not_gt
    intro h
    exact (not_lt_of_ge hsep) ((teichStretchZero_cone_sector_iff hk0 hk m hfs hft).mp h)
  obtain ⟨C, hC⟩ := lipschitzOn_teichStretchZero_radial_join m hf
    vL vR hvL hvR hrL hrR hs.le ht.le
  have hHi : InjOn (fun u => H (f u)) (Icc s t) := fun u hu v hv he =>
    hi hu hv (eq26_5_injective hk0 hk m he)
  have hHτ : H (f τ) = 0 := by simp only [H, hτ, teichStretchZero, ↓reduceIte]
  have hn (v : ℂ) (hv : ‖v‖ = 1) :
      ‖H v / (‖H v‖ : ℂ)‖ = 1 := by
    have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (teichStretchZero_ne_zero hk0 hk m hv0))]
  exact (quadratic_cone_radial_join_cost m hm hs ht hC hHi hHτ
    (H vL / (‖H vL‖ : ℂ)) (H vR / (‖H vR‖ : ℂ)) (hn vL hvL) (hn vR hvR)
    (fun u hu => zeroStretch_ray_image hk0 hk m hvL (hrL u hu))
    (fun u hu => zeroStretch_ray_image hk0 hk m hvR (hrR u hu)) hsepH).2

end LowDimensionalTopology.Geometry.Teichmuller
