module

public import LowDimensionalTopology.Geometry.Teichmuller.TeichmullerZeroStretchRadialGeodesic
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticSegmentLocalGeodesic
import all LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticSegmentLocalGeodesic

/-! The order-zero cone has its actual Euclidean distance and radial costs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC

/-- The original weighted-distance infimum is the Euclidean chord at order zero. -/
theorem quadratic_flat_cone_distance (a b : ℂ) :
    metricDist univ (phiDensity (fun w : ℂ => (((0 : ℂ) + 2) / 2) ^ 2 * w ^ 0)) a b =
      ENNReal.ofReal ‖b - a‖ := by
  have hLip : LipschitzWith ‖b - a‖₊ (fun u : ℝ => a + (u : ℂ) * (b - a)) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [Complex.dist_eq]
    have he : a + (u : ℂ) * (b - a) - (a + (v : ℂ) * (b - a)) =
        ((u - v : ℝ) : ℂ) * (b - a) := by push_cast; ring
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.dist_eq]
    exact le_of_eq (mul_comm _ _)
  let γ : LRCurve := ⟨fun u : ℝ => a + (u : ℂ) * (b - a), hLip.locallyLipschitz.locallyLipschitzOn⟩
  have hγ : IsPathIn univ a b γ :=
    ⟨⟨‖b - a‖₊, hLip.lipschitzOnWith⟩, by simp [γ], by simp [γ], subset_univ _⟩
  have hderiv (u : ℝ) : deriv γ.toFun u = b - a :=
    ((hasDerivAt_ofReal_mul (b - a) u).const_add a).deriv
  have hlen : phiLength (fun w : ℂ => (((0 : ℂ) + 2) / 2) ^ 2 * w ^ 0) γ =
      ENNReal.ofReal ‖b - a‖ := by
    simp [phiLength, LRCurve.rhoLength, phiDensity, hderiv, ofReal_norm]
  have hupper : metricDist univ
      (phiDensity (fun w : ℂ => (((0 : ℂ) + 2) / 2) ^ 2 * w ^ 0)) a b ≤
        ENNReal.ofReal ‖b - a‖ :=
    (iInf₂_le_of_le γ hγ le_rfl).trans_eq hlen
  have hlower : ENNReal.ofReal ‖b - a‖ ≤ metricDist univ
      (phiDensity (fun w : ℂ => (((0 : ℂ) + 2) / 2) ^ 2 * w ^ 0)) a b := by
    simpa only [Nat.cast_zero] using model_flat_chord_le_dist a b
  exact le_antisymm hupper hlower

private theorem norm_sub_eq_radial_iff {a b : ℂ} (ha : a ≠ 0) :
    ‖b - a‖ = ‖a‖ + ‖b‖ ↔ (b / a).re ≤ -‖b / a‖ := by
  let z := b / a
  have han : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hnorm : ‖b‖ = ‖a‖ * ‖z‖ := by
    simp only [z, norm_div]
    field_simp
  have hdiff : ‖b - a‖ = ‖a‖ * ‖z - 1‖ := by
    rw [← norm_mul]
    congr 1
    dsimp only [z]
    field_simp
  have hsq : ‖z - 1‖ ^ 2 = ‖z‖ ^ 2 + 1 - 2 * z.re := by
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, sub_zero]
    ring
  constructor
  · intro h
    rw [hnorm, hdiff] at h
    have hsum : ‖z - 1‖ = 1 + ‖z‖ := by nlinarith
    change z.re ≤ -‖z‖
    nlinarith
  · intro h
    change z.re ≤ -‖z‖ at h
    have hre : z.re = -‖z‖ := le_antisymm h (abs_le.mp (Complex.abs_re_le_norm z)).1
    have hsum : ‖z - 1‖ = 1 + ‖z‖ := by nlinarith [norm_nonneg (z - 1), norm_nonneg z]
    rw [hdiff, hnorm, hsum]
    ring

/-- The order-zero distance has the same radial-sector criterion as every
positive-order cone. -/
theorem quadratic_flat_cone_distance_eq_radial_iff {a b : ℂ} (ha : a ≠ 0) :
    metricDist univ (phiDensity (fun w : ℂ => (((0 : ℂ) + 2) / 2) ^ 2 * w ^ 0)) a b =
        ENNReal.ofReal (‖a‖ + ‖b‖) ↔
      (b / a).re ≤ Real.cos (Real.pi / (((0 : ℝ) + 2) / 2)) * ‖b / a‖ := by
  have hinj : ENNReal.ofReal ‖b - a‖ = ENNReal.ofReal (‖a‖ + ‖b‖) ↔
      ‖b - a‖ = ‖a‖ + ‖b‖ := by
    constructor
    · intro h
      have he := congrArg ENNReal.toReal h
      simpa only [ENNReal.toReal_ofReal (norm_nonneg _),
        ENNReal.toReal_ofReal (by positivity : 0 ≤ ‖a‖ + ‖b‖)] using he
    · exact congrArg ENNReal.ofReal
  rw [quadratic_flat_cone_distance, hinj, norm_sub_eq_radial_iff ha]
  norm_num

private theorem flat_ray_integral_eq_chord
    {f : ℝ → ℂ} {s t : ℝ} (hst : s < t) {K : NNReal}
    (hf : LipschitzOnWith K f (Icc s t)) (hi : InjOn f (Icc s t))
    (v : ℂ) (hv : ‖v‖ = 1)
    (himage : ∀ u ∈ Icc s t, ∃ r : ℝ, 0 ≤ r ∧ f u = (r : ℂ) * v) :
    (∫⁻ u in Ioo s t, ‖deriv f u‖ₑ) = ENNReal.ofReal ‖f t - f s‖ := by
  obtain ⟨ρ, d, hρc, hρm, _, hline⟩ := clock_of_injective_ray_image hst.le hf hi v hv himage
  apply flat_line_integral_of_monotone_clock hst hf ρ hρc hρm 0 ((d : ℂ) * v)
  intro u hu
  rw [hline u hu]
  push_cast
  ring

/-- The original Lipschitz clock of an embedded two-ray join has the sum
of its two radial costs also at order zero. -/
theorem quadratic_flat_cone_radial_join_integral
    {s τ t : ℝ} (hs : s < τ) (ht : τ < t)
    {f : ℝ → ℂ} {K : NNReal} (hf : LipschitzOnWith K f (Icc s t))
    (hi : InjOn f (Icc s t)) (hτ : f τ = 0)
    (vL vR : ℂ) (hvL : ‖vL‖ = 1) (hvR : ‖vR‖ = 1)
    (hrL : ∀ u ∈ Icc s τ, ∃ r : ℝ, 0 ≤ r ∧ f u = (r : ℂ) * vL)
    (hrR : ∀ u ∈ Icc τ t, ∃ r : ℝ, 0 ≤ r ∧ f u = (r : ℂ) * vR) :
    (∫⁻ u in Ioo s t,
      phiDensity (fun w : ℂ => (((0 : ℂ) + 2) / 2) ^ 2 * w ^ 0) (f u) * ‖deriv f u‖ₑ) =
        ENNReal.ofReal (‖f s‖ + ‖f t‖) := by
  have hL := flat_ray_integral_eq_chord hs
    (hf.mono (Icc_subset_Icc le_rfl ht.le)) (hi.mono (Icc_subset_Icc le_rfl ht.le)) vL hvL hrL
  have hR := flat_ray_integral_eq_chord ht
    (hf.mono (Icc_subset_Icc hs.le le_rfl)) (hi.mono (Icc_subset_Icc hs.le le_rfl)) vR hvR hrR
  rw [hτ, zero_sub, norm_neg] at hL
  rw [hτ, sub_zero] at hR
  have hsplit : (∫⁻ u in Ioo s t, ‖deriv f u‖ₑ) =
      (∫⁻ u in Ioo s τ, ‖deriv f u‖ₑ) + ∫⁻ u in Ioo τ t, ‖deriv f u‖ₑ := by
    rw [setLIntegral_congr Ioo_ae_eq_Ioc, setLIntegral_congr Ioo_ae_eq_Ioc,
      setLIntegral_congr Ioo_ae_eq_Ioc, ← Ioc_union_Ioc_eq_Ioc hs.le ht.le,
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  norm_num [phiDensity]
  rw [hsplit, hL, hR, ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]

end LowDimensionalTopology.Geometry.Teichmuller
