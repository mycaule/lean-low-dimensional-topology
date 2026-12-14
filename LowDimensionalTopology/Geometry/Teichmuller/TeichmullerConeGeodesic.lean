module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticFlatCone
public import LowDimensionalTopology.Geometry.Teichmuller.TeichmullerZeroStretchRadialGeodesic
import all LowDimensionalTopology.Geometry.Teichmuller.TeichmullerZeroStretchRadialGeodesic

/-! Every normalized cone order admits the same shortest-path stretch rule. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC

/-- A stretch preserves a shortest two-ray join at every normalized cone
order, including order zero at an ordinary point. -/
theorem teichStretchZero_radial_join_minimum_all_orders
    {k : ℝ} (hk0 : 0 ≤ k) (hk : k < 1) (m : ℕ)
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
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero] at hmin ⊢
    let H := teichStretchZero k 0
    have hfs : f s ≠ 0 := fun he => hs.ne (hi ⟨le_rfl, (hs.trans ht).le⟩ ⟨hs.le, ht.le⟩
      (he.trans hτ.symm))
    have hcost := quadratic_flat_cone_radial_join_integral hs ht hf hi hτ vL vR hvL hvR hrL hrR
    have hsep := (quadratic_flat_cone_distance_eq_radial_iff hfs).mp (hmin.symm.trans hcost)
    have hft : f t ≠ 0 := fun he => ht.ne' (hi ⟨(hs.trans ht).le, le_rfl⟩ ⟨hs.le, ht.le⟩
      (he.trans hτ.symm))
    have hsepH : (H (f t) / H (f s)).re ≤
        Real.cos (Real.pi / (((0 : ℝ) + 2) / 2)) * ‖H (f t) / H (f s)‖ := by
      apply le_of_not_gt
      intro h
      have hsector :
          Real.cos (Real.pi / (((0 : ℝ) + 2) / 2)) * ‖H (f t) / H (f s)‖ <
              (H (f t) / H (f s)).re ↔
            Real.cos (Real.pi / (((0 : ℝ) + 2) / 2)) * ‖f t / f s‖ < (f t / f s).re := by
        simpa only [Nat.cast_zero] using teichStretchZero_cone_sector_iff hk0 hk 0 hfs hft
      exact (not_lt_of_ge hsep) (hsector.mp h)
    obtain ⟨C, hC⟩ := lipschitzOn_teichStretchZero_radial_join 0 hf
      vL vR hvL hvR hrL hrR hs.le ht.le
    have hHi : InjOn (fun u => H (f u)) (Icc s t) := fun u hu v hv he =>
      hi hu hv (eq26_5_injective hk0 hk 0 he)
    have hHτ : H (f τ) = 0 := by simp only [H, hτ, teichStretchZero, ↓reduceIte]
    have hn (v : ℂ) (hv : ‖v‖ = 1) : ‖H v / (‖H v‖ : ℂ)‖ = 1 := by
      have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr (teichStretchZero_ne_zero hk0 hk 0 hv0))]
    have hpost := quadratic_flat_cone_radial_join_integral hs ht hC hHi hHτ
      (H vL / (‖H vL‖ : ℂ)) (H vR / (‖H vR‖ : ℂ)) (hn vL hvL) (hn vR hvR)
      (fun u hu => zeroStretch_ray_image hk0 hk 0 hvL (hrL u hu))
      (fun u hu => zeroStretch_ray_image hk0 hk 0 hvR (hrR u hu))
    exact hpost.trans ((quadratic_flat_cone_distance_eq_radial_iff
      (teichStretchZero_ne_zero hk0 hk 0 hfs)).mpr hsepH).symm
  · exact teichStretchZero_radial_join_minimum hk0 hk m hm hs ht hf hi hτ
      vL vR hvL hvR hrL hrR hmin

end LowDimensionalTopology.Geometry.Teichmuller
