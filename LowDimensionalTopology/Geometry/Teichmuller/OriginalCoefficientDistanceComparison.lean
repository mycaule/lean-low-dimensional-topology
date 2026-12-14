module

public import LowDimensionalTopology.Geometry.Teichmuller.CoefficientDifferenceEstimate
public import LowDimensionalTopology.Geometry.Teichmuller.NativeCoefficientProjection
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalQCMetric
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# First-order comparisons in the original coefficient distance

The original coefficient norm controls the actual full-log distance locally.
Two coefficient curves with the same value and derivative therefore have
distance `o(t)`. The directional distance limits at any fixed original point
agree, including the existing totalized limit when no limit exists.

The coefficient estimate uses the already imported LiZhongQC APIs attributed
to Wu Xiaobin under Apache-2.0; see `THIRD_PARTY_NOTICES.md`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami

private theorem log_fraction_le_four_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1 / 2) :
    Real.log ((1 + x) / (1 - x)) ≤ 4 * x := by
  have hd : 0 < 1 - x := by linarith
  have hn : 0 < 1 + x := by linarith
  have hq : (1 + x) / (1 - x) ≤ 1 + 4 * x := by
    apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg hx0 (show 0 ≤ 1 - 2 * x by linarith)]
  linarith [Real.log_le_sub_one_of_pos (div_pos hn hd)]

private theorem limUnder_eq_of_sub_tendsto_zero {α : Type*} {l : Filter α} [NeBot l]
    {f g : α → ℝ} (h : Tendsto (fun x => f x - g x) l (𝓝 0)) :
    Filter.limUnder l f = Filter.limUnder l g := by
  by_cases hf : ∃ a, Tendsto f l (𝓝 a)
  · obtain ⟨a, ha⟩ := hf
    have he : (fun x => f x - (f x - g x)) = g := by funext x; ring
    have hg : Tendsto g l (𝓝 a) := by
      simpa only [he, sub_zero] using ha.sub h
    rw [ha.limUnder_eq, hg.limUnder_eq]
  · have hg : ¬ ∃ a, Tendsto g l (𝓝 a) := by
      rintro ⟨a, ha⟩
      apply hf
      refine ⟨a, ?_⟩
      have he : (fun x => f x - g x + g x) = f := by funext x; ring
      simpa only [he, zero_add] using h.add ha
    rw [limUnder_of_not_tendsto hf, limUnder_of_not_tendsto hg]

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {Γ : Subgroup Deck} (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)

local notation "hP" => canonicalHandleGroupPresentation g
local notation "π" => coefficientProjection R hg hgenus hP hΓ hfree hp

/-- The full-log original distance is locally bounded by the actual coefficient norm. -/
theorem fromQCDistance_coefficient_norm_bound (μ ν : Space Γ) {k : ℝ}
    (hk0 : 0 ≤ k) (hk : k < 1) (hμ : ‖μ‖ ≤ k) (hν : ‖ν‖ ≤ k)
    (hsmall : ‖μ - ν‖ < (1 - k ^ 2) / 2) :
    fromQCDistance R (π μ) (π ν) ≤ (4 / (1 - k ^ 2)) * ‖μ - ν‖ := by
  have hμ1 : ‖μ‖ < 1 := hμ.trans_lt hk
  have hν1 : ‖ν‖ < 1 := hν.trans_lt hk
  let μB : Ball Γ := ⟨μ, mem_ball_zero_iff.mpr hμ1⟩
  let νB : Ball Γ := ⟨ν, mem_ball_zero_iff.mpr hν1⟩
  let a : LiZhongQC.TeichGamma Γ := Quotient.mk _ (toSourceGamma μB)
  let b : LiZhongQC.TeichGamma Γ := Quotient.mk _ (toSourceGamma νB)
  have hpm : π μ = coefficientProjectionBall R hg hgenus hP hΓ hfree hp μB := by
    unfold coefficientProjection
    rw [dite_eq_left hμ1]
  have hpn : π ν = coefficientProjectionBall R hg hgenus hP hΓ hfree hp νB := by
    unfold coefficientProjection
    rw [dite_eq_left hν1]
  have hd : fromQCDistance R (π μ) (π ν) = 2 * LiZhongQC.teichDistanceGamma a b := by
    rw [hpm, hpn, fromQCDistance_eq_two_mul_gamma R hg hgenus hP hΓ hfree hp]
    change 2 * LiZhongQC.teichDistanceGamma
      ((gammaEquiv R hg hgenus hP hΓ hfree hp)
        ((gammaEquiv R hg hgenus hP hΓ hfree hp).symm a))
      ((gammaEquiv R hg hgenus hP hΓ hfree hp)
        ((gammaEquiv R hg hgenus hP hΓ hfree hp).symm b)) = _
    rw [(gammaEquiv R hg hgenus hP hΓ hfree hp).apply_symm_apply,
      (gammaEquiv R hg hgenus hP hΓ hfree hp).apply_symm_apply]
  have hδ : LiZhongQC.teichDeltaGamma a b ≤
      LiZhongQC.UniversalTeichmuller.dilatationDiffNorm
        (planeRepresentative μ.val) (planeRepresentative ν.val) := by
    unfold LiZhongQC.teichDeltaGamma
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro d ⟨a', b', _, _, rfl⟩
      exact ENNReal.toReal_nonneg
    · exact ⟨toSourceGamma μB, toSourceGamma νB, rfl, rfl, rfl⟩
  have hc := dilatationDiffNorm_planeRepresentative_le μ.val ν.val hk0 hk
    (show ‖μ.val‖ ≤ k from hμ) (show ‖ν.val‖ ≤ k from hν)
  change LiZhongQC.UniversalTeichmuller.dilatationDiffNorm
    (planeRepresentative μ.val) (planeRepresentative ν.val) ≤ ‖μ - ν‖ / (1 - k ^ 2) at hc
  have hden : 0 < 1 - k ^ 2 := by nlinarith
  have hδ0 : 0 ≤ LiZhongQC.teichDeltaGamma a b := (LiZhongQC.bg_d_teichDelta_spec a b).1
  have hδhalf : LiZhongQC.teichDeltaGamma a b < 1 / 2 := by
    apply (hδ.trans hc).trans_lt
    apply (div_lt_iff₀ hden).mpr
    linarith
  rw [hd, LiZhongQC.teichDistanceGamma]
  calc
    2 * ((1 / 2) * Real.log ((1 + LiZhongQC.teichDeltaGamma a b) /
        (1 - LiZhongQC.teichDeltaGamma a b))) =
      Real.log ((1 + LiZhongQC.teichDeltaGamma a b) /
        (1 - LiZhongQC.teichDeltaGamma a b)) := by ring
    _ ≤ 4 * LiZhongQC.teichDeltaGamma a b := log_fraction_le_four_mul hδ0 hδhalf
    _ ≤ 4 * (‖μ - ν‖ / (1 - k ^ 2)) :=
      mul_le_mul_of_nonneg_left (hδ.trans hc) (by norm_num)
    _ = (4 / (1 - k ^ 2)) * ‖μ - ν‖ := by ring

include hg hgenus in
private theorem fromQCDistance_nonneg (a b : TeichmullerSpace.{0, 0} R) :
    0 ≤ fromQCDistance R a b := by
  let := qcMetricSpace R hg hgenus
  rw [← qcMetricSpace_dist R hg hgenus a b]
  exact dist_nonneg

include hg hgenus in
private theorem abs_fromQCDistance_sub_le (a b c : TeichmullerSpace.{0, 0} R) :
    |fromQCDistance R a b - fromQCDistance R a c| ≤ fromQCDistance R b c := by
  let := qcMetricSpace R hg hgenus
  rw [← qcMetricSpace_dist R hg hgenus a b, ← qcMetricSpace_dist R hg hgenus a c,
    ← qcMetricSpace_dist R hg hgenus b c]
  simpa only [dist_comm b a, dist_comm c a] using abs_dist_sub_le b c a

/-- Equal first-order original coefficient curves have distance `o(t)` for positive t. -/
theorem tendsto_fromQCDistance_coefficient_curves_div_zero
    {f j : ℝ → Space Γ} {v : Space Γ}
    (hf : HasDerivAt f v 0) (hj : HasDerivAt j v 0)
    (hfj : f 0 = j 0) (hunit : ‖f 0‖ < 1) :
    Tendsto (fun t => fromQCDistance R (π (f t)) (π (j t)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let k : ℝ := (‖f 0‖ + 1) / 2
  have hk0 : 0 ≤ k := by dsimp only [k]; positivity
  have hk : k < 1 := by dsimp only [k]; linarith
  have hfk : ‖f 0‖ < k := by dsimp only [k]; linarith
  have hjk : ‖j 0‖ < k := by rw [← hfj]; exact hfk
  have hden : 0 < 1 - k ^ 2 := by nlinarith
  have hdiff : HasDerivAt (fun t => f t - j t) 0 0 := by
    simpa only [Pi.sub_def, sub_self] using hf.sub hj
  have hslope : Tendsto (fun t => ‖f t - j t‖ / t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hs := hdiff.tendsto_slope_zero_right.norm
    have hs' : Tendsto (fun t => ‖t⁻¹ • (f t - j t)‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [zero_add, hfj, sub_self, sub_zero, norm_zero] using hs
    apply hs'.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht,
      div_eq_mul_inv, mul_comm]
  have hdiff0 : Tendsto (fun t => ‖f t - j t‖) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa only [ContinuousAt, Pi.sub_apply, hfj, sub_self, norm_zero] using
      (hf.continuousAt.sub hj.continuousAt).norm
  have hevent : ∀ᶠ t in 𝓝 (0 : ℝ),
      ‖f t‖ < k ∧ ‖j t‖ < k ∧ ‖f t - j t‖ < (1 - k ^ 2) / 2 := by
    filter_upwards [hf.continuousAt.norm.eventually (gt_mem_nhds hfk),
      hj.continuousAt.norm.eventually (gt_mem_nhds hjk),
      hdiff0.eventually (gt_mem_nhds (half_pos hden))] with t hft hjt hsmall
    exact ⟨hft, hjt, hsmall⟩
  have hlim : Tendsto (fun t => (4 / (1 - k ^ 2)) * (‖f t - j t‖ / t))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hslope
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_nonneg (fromQCDistance_nonneg R hg hgenus _ _) ht.le
  · filter_upwards [hevent.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with t ht hpos
    have hb := fromQCDistance_coefficient_norm_bound R hg hgenus hΓ hfree hp
      (f t) (j t) hk0 hk ht.1.le ht.2.1.le ht.2.2
    exact (div_le_div_of_nonneg_right hb hpos.le).trans_eq (by ring)

/-- Directional distance at a fixed actual point depends only on the first-order
coefficient curve, without assuming existence of the totalized limit. -/
theorem limUnder_fromQCDistance_coefficient_curves_eq
    (a : TeichmullerSpace.{0, 0} R) {f j : ℝ → Space Γ} {v : Space Γ}
    (hf : HasDerivAt f v 0) (hj : HasDerivAt j v 0)
    (hfj : f 0 = j 0) (hunit : ‖f 0‖ < 1) :
    Filter.limUnder (𝓝[>] (0 : ℝ)) (fun t => fromQCDistance R a (π (f t)) / t) =
      Filter.limUnder (𝓝[>] (0 : ℝ)) (fun t => fromQCDistance R a (π (j t)) / t) := by
  have hlim := tendsto_fromQCDistance_coefficient_curves_div_zero R hg hgenus hΓ hfree hp
    hf hj hfj hunit
  apply limUnder_eq_of_sub_tendsto_zero
  apply squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos ht]
  exact div_le_div_of_nonneg_right (abs_fromQCDistance_sub_le R hg hgenus a _ _) ht.le

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
