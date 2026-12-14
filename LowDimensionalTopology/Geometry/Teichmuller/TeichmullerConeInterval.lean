module

public import LowDimensionalTopology.Geometry.Teichmuller.TeichmullerConeGeodesic
public import LowDimensionalTopology.Geometry.Teichmuller.TeichmullerZeroStretchRadialGeodesic
import all LowDimensionalTopology.Geometry.Teichmuller.TeichmullerZeroStretchRadialGeodesic
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticSegmentLocalGeodesic
import all LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticSegmentLocalGeodesic

/-! The stretch rule on an arbitrary interval in two actual radial tails. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC

/-- Any shortest interval inside two supplied radial tails stays shortest
and Lipschitz in its original parameter after the actual cone stretch. -/
theorem teichStretchZero_interval_shortest_of_radial_tails
    {k : ℝ} (hk0 : 0 ≤ k) (hk : k < 1) (m : ℕ)
    {s τ t : ℝ} (hst : s < t)
    {f : ℝ → ℂ} {K : NNReal} (hf : LipschitzOnWith K f (Icc s t))
    (hi : InjOn f (Icc s t)) (hτ : f τ = 0)
    (vL vR : ℂ) (hvL : ‖vL‖ = 1) (hvR : ‖vR‖ = 1)
    (hrL : ∀ u ∈ Icc s t, u ≤ τ → ∃ r : ℝ, 0 ≤ r ∧ f u = (r : ℂ) * vL)
    (hrR : ∀ u ∈ Icc s t, τ ≤ u → ∃ r : ℝ, 0 ≤ r ∧ f u = (r : ℂ) * vR)
    (hmin : (∫⁻ u in Ioo s t,
      phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m) (f u) * ‖deriv f u‖ₑ) =
      metricDist univ (phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m)) (f s) (f t)) :
    ∃ C : NNReal, LipschitzOnWith C (fun u => teichStretchZero k m (f u)) (Icc s t) ∧
      (∫⁻ u in Ioo s t,
        phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m) (teichStretchZero k m (f u)) *
          ‖deriv (fun v => teichStretchZero k m (f v)) u‖ₑ) ≤
        metricDist univ (phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m))
          (teichStretchZero k m (f s)) (teichStretchZero k m (f t)) := by
  let H := teichStretchZero k m
  have hHi : InjOn (fun u => H (f u)) (Icc s t) := fun u hu v hv he =>
    hi hu hv (eq26_5_injective hk0 hk m he)
  have hside (v : ℂ) (hv : ‖v‖ = 1)
      (hray : ∀ u ∈ Icc s t, ∃ r : ℝ, 0 ≤ r ∧ f u = (r : ℂ) * v) :
      ∃ C : NNReal, LipschitzOnWith C (fun u => H (f u)) (Icc s t) ∧
        (∫⁻ u in Ioo s t,
          phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m) (H (f u)) *
            ‖deriv (fun w => H (f w)) u‖ₑ) ≤
          metricDist univ (phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m))
            (H (f s)) (H (f t)) := by
    obtain ⟨C, hC⟩ := lipschitzOn_teichStretchZero_radial_join (k := k) m hf v v hv hv
      (fun u hu => hray u ⟨hu.1, hu.2.trans hst.le⟩) hray le_rfl hst.le
    have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
    have hHv : H v ≠ 0 := teichStretchZero_ne_zero hk0 hk m hv0
    have hn : ‖H v / (‖H v‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hHv)]
    exact ⟨C, hC, model_cost_le_distance_of_ray_image m hst hC hHi
      (H v / (‖H v‖ : ℂ)) hn
      (fun u hu => zeroStretch_ray_image hk0 hk m hv (hray u hu))⟩
  by_cases htτ : t ≤ τ
  · exact hside vL hvL (fun u hu => hrL u hu (hu.2.trans htτ))
  by_cases hτs : τ ≤ s
  · exact hside vR hvR (fun u hu => hrR u hu (hτs.trans hu.1))
  have hsτ : s < τ := lt_of_not_ge hτs
  have hτt : τ < t := lt_of_not_ge htτ
  have hL : ∀ u ∈ Icc s τ, ∃ r : ℝ, 0 ≤ r ∧ f u = (r : ℂ) * vL :=
    fun u hu => hrL u ⟨hu.1, hu.2.trans hτt.le⟩ hu.2
  have hR : ∀ u ∈ Icc τ t, ∃ r : ℝ, 0 ≤ r ∧ f u = (r : ℂ) * vR :=
    fun u hu => hrR u ⟨hsτ.le.trans hu.1, hu.2⟩ hu.1
  obtain ⟨C, hC⟩ := lipschitzOn_teichStretchZero_radial_join m hf vL vR hvL hvR hL hR hsτ.le hτt.le
  exact ⟨C, hC, (teichStretchZero_radial_join_minimum_all_orders
    hk0 hk m hsτ hτt hf hi hτ vL vR hvL hvR hL hR hmin).le⟩

end LowDimensionalTopology.Geometry.Teichmuller
