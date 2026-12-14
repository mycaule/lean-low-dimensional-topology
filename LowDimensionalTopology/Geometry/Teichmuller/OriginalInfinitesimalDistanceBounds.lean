module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalInfinitesimalDistanceKernel

/-!
# Bounds for genuine original directional distance limits

A genuine finite positive directional limit is nonnegative, controls the
actual weighted Bers derivative, and is controlled by the original
coefficient norm. The existing totalized function satisfies these bounds
when its defining limit exists. No assertion is made for divergent directions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport

private theorem hasDerivAt_coefficientLine {Γ : Subgroup Deck} (ξ η : Space Γ) :
    HasDerivAt (fun t : ℝ => ξ + (t : ℂ) • η) η 0 := by
  have h : HasDerivAt (fun t : ℝ => ξ + t • η) η 0 := by
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add ξ
  have hsmul (t : ℝ) : t • η = (t : ℂ) • η := by
    apply Subtype.ext
    change (t • η.val : Ambient) = (t : ℂ) • η.val
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) t η.val
  simpa only [hsmul] using h

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {Γ : Subgroup Deck} (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)

local notation "hP" => canonicalHandleGroupPresentation g
local notation "π" => coefficientProjection R hg hgenus hP hΓ hfree hp
local notation "B" => BersWeighted.automorphicProjection hΓ

include hg hgenus in
private theorem originalDistance_nonneg (a b : TeichmullerSpace.{0, 0} R) :
    0 ≤ fromQCDistance R a b := by
  let := qcMetricSpace R hg hgenus
  rw [← qcMetricSpace_dist R hg hgenus a b]
  exact dist_nonneg

/-- A genuine directional limit in the original full-log distance is nonnegative. -/
theorem coefficientDistanceQuotient_limit_nonneg
    (ξ : Ball Γ) (η : Space Γ) (L : ℝ)
    (hL : Tendsto (fun t : ℝ =>
      fromQCDistance R (π ξ.val) (π (ξ.val + (t : ℂ) • η)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 L)) : 0 ≤ L := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hL
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact div_nonneg (originalDistance_nonneg R hg hgenus _ _) ht.le

/-- A genuine original directional limit controls the literal weighted norm
of the actual Bers derivative. -/
theorem bersDerivative_norm_le_three_mul_of_tendsto_coefficientDistanceQuotient
    (ξ : Ball Γ) (η : Space Γ) (L : ℝ)
    (hL : Tendsto (fun t : ℝ =>
      fromQCDistance R (π ξ.val) (π (ξ.val + (t : ℂ) • η)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    ‖nonzeroBersDerivative R hp hg hgenus hΓ ξ η‖ ≤ 3 * L := by
  let line : ℝ → Space Γ := fun t => ξ.val + (t : ℂ) • η
  let d : ℝ → ℝ := fun t => fromQCDistance R (π ξ.val) (π (line t))
  let δ : ℝ → ℝ := fun t => d t + t ^ 2
  have hline : HasDerivAt line η 0 := hasDerivAt_coefficientLine ξ.val η
  have hline0 : line 0 = ξ.val := by simp only [line, Complex.ofReal_zero, zero_smul, add_zero]
  have hB : HasDerivAt (fun t => B (line t))
      (nonzeroBersDerivative R hp hg hgenus hΓ ξ η) 0 := by
    have hd := (hasFDerivAt_automorphicProjection_nonzero R hp hg hgenus hΓ ξ).restrictScalars ℝ
    exact hd.comp_hasDerivAt_of_eq 0 hline hline0.symm
  have hnormSlope : Tendsto (fun t => ‖B (line t) - B ξ.val‖ / t)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖nonzeroBersDerivative R hp hg hgenus hΓ ξ η‖) := by
    have hs : Tendsto (fun t => ‖t⁻¹ • (B (line t) - B ξ.val)‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖nonzeroBersDerivative R hp hg hgenus hΓ ξ η‖) := by
      simpa only [zero_add, hline0] using hB.tendsto_slope_zero_right.norm
    apply hs.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht,
      div_eq_mul_inv, mul_comm]
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hd0 : Tendsto d (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hh : Tendsto (fun t => (d t / t) * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using hL.mul ht
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with t hpos
    exact div_mul_cancel₀ (d t) (ne_of_gt hpos)
  have hδ0 : Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using hd0.add (ht.pow 2)
  have hδquot : Tendsto (fun t => δ t / t) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    have hh : Tendsto (fun t => d t / t + t) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
      simpa only [add_zero] using hL.add ht
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with t hpos
    dsimp only [δ]
    field_simp [ne_of_gt hpos]
  have hunit0 : ‖line 0‖ < 1 := by rw [hline0]; exact Ball.norm_lt_one ξ
  have hunit : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖line t‖ < 1 :=
    (hline.continuousAt.norm.eventually (gt_mem_nhds hunit0)).filter_mono nhdsWithin_le_nhds
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖B (line t) - B ξ.val‖ / t ≤ 3 * (δ t / t) := by
    filter_upwards [self_mem_nhdsWithin, hunit,
      hδ0.eventually (gt_mem_nhds zero_lt_one)] with t hpos hunit hδ1
    let μt : Ball Γ := ⟨line t, mem_ball_zero_iff.mpr hunit⟩
    have hdnonneg : 0 ≤ d t := originalDistance_nonneg R hg hgenus _ _
    have hδpos : 0 < δ t := add_pos_of_nonneg_of_pos hdnonneg (pow_pos hpos 2)
    have hdlt : d t < δ t := lt_add_of_pos_right _ (pow_pos hpos 2)
    have hn := norm_bersProjection_sub_le_three_mul_of_distance_lt R hg hgenus hΓ hfree hp
      ξ μt hδpos hδ1.le hdlt
    rw [norm_sub_rev] at hn
    exact (div_le_div_of_nonneg_right hn hpos.le).trans_eq (by ring)
  have hupper : Tendsto (fun t => 3 * (δ t / t)) (𝓝[>] (0 : ℝ)) (𝓝 (3 * L)) :=
    tendsto_const_nhds.mul hδquot
  exact le_of_tendsto_of_tendsto hnormSlope hupper hbound

/-- On every coefficient norm ball strictly containing the base coefficient,
a genuine original directional limit has an explicit coefficient-norm bound. -/
theorem coefficientDistanceQuotient_limit_le_norm
    (ξ : Ball Γ) (η : Space Γ) (L : ℝ) {k : ℝ}
    (hξk : ‖ξ.val‖ < k) (hk : k < 1)
    (hL : Tendsto (fun t : ℝ =>
      fromQCDistance R (π ξ.val) (π (ξ.val + (t : ℂ) • η)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    L ≤ (4 / (1 - k ^ 2)) * ‖η‖ := by
  let line : ℝ → Space Γ := fun t => ξ.val + (t : ℂ) • η
  have hline : HasDerivAt line η 0 := hasDerivAt_coefficientLine ξ.val η
  have hline0 : line 0 = ξ.val := by simp only [line, Complex.ofReal_zero, zero_smul, add_zero]
  have hk0 : 0 ≤ k := (norm_nonneg ξ.val).trans hξk.le
  have hden : 0 < 1 - k ^ 2 := by nlinarith
  have hlineLimit : Tendsto line (𝓝 0) (𝓝 ξ.val) := by
    simpa only [ContinuousAt, hline0] using hline.continuousAt
  have hc : Tendsto (fun _ : ℝ => ξ.val) (𝓝 0) (𝓝 ξ.val) := tendsto_const_nhds
  have hdiff0 : Tendsto (fun t => ‖ξ.val - line t‖) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hc.sub hlineLimit).norm
  have hlinek : ∀ᶠ t in 𝓝 (0 : ℝ), ‖line t‖ < k :=
    hline.continuousAt.norm.eventually (gt_mem_nhds (by
      change ‖line 0‖ < k
      rw [hline0]
      exact hξk))
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      fromQCDistance R (π ξ.val) (π (line t)) / t ≤ (4 / (1 - k ^ 2)) * ‖η‖ := by
    filter_upwards [self_mem_nhdsWithin, hlinek.filter_mono nhdsWithin_le_nhds,
      (hdiff0.eventually (gt_mem_nhds (half_pos hden))).filter_mono nhdsWithin_le_nhds]
      with t hpos hnorm hsmall
    have hn := fromQCDistance_coefficient_norm_bound R hg hgenus hΓ hfree hp
      ξ.val (line t) hk0 hk hξk.le hnorm.le hsmall
    have hsub : ξ.val - line t = -((t : ℂ) • η) := by dsimp only [line]; abel
    have hsubnorm : ‖ξ.val - line t‖ = t * ‖η‖ := by
      rw [hsub, norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    calc
      fromQCDistance R (π ξ.val) (π (line t)) / t ≤
          ((4 / (1 - k ^ 2)) * ‖ξ.val - line t‖) / t :=
        div_le_div_of_nonneg_right hn hpos.le
      _ = (4 / (1 - k ^ 2)) * ‖η‖ := by
        rw [hsubnorm, mul_div_assoc, mul_div_cancel_left₀ _ (ne_of_gt hpos)]
  exact le_of_tendsto_of_tendsto hL tendsto_const_nhds hbound

/-- The genuine original directional limit has both the actual Bers lower
bound and the original coefficient upper bound. -/
theorem coefficientDistanceQuotient_genuine_limit_bounds
    (ξ : Ball Γ) (η : Space Γ) (L : ℝ) {k : ℝ}
    (hξk : ‖ξ.val‖ < k) (hk : k < 1)
    (hL : Tendsto (fun t : ℝ =>
      fromQCDistance R (π ξ.val) (π (ξ.val + (t : ℂ) • η)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    0 ≤ L ∧ ‖nonzeroBersDerivative R hp hg hgenus hΓ ξ η‖ ≤ 3 * L ∧
      L ≤ (4 / (1 - k ^ 2)) * ‖η‖ :=
  ⟨coefficientDistanceQuotient_limit_nonneg R hg hgenus hΓ hfree hp ξ η L hL,
    bersDerivative_norm_le_three_mul_of_tendsto_coefficientDistanceQuotient
      R hg hgenus hΓ hfree hp ξ η L hL,
    coefficientDistanceQuotient_limit_le_norm R hg hgenus hΓ hfree hp ξ η L hξk hk hL⟩

/-- The existing infinitesimal function satisfies these estimates whenever
its own defining positive directional limit genuinely exists. -/
theorem coefficientInfinitesimalTeichmullerFunction_bounds_of_tendsto
    (ξ : Ball Γ) (η : Space Γ) (L : ℝ) {k : ℝ}
    (hξk : ‖ξ.val‖ < k) (hk : k < 1)
    (hL : Tendsto (fun t : ℝ =>
      fromQCDistance R (π ξ.val) (π (ξ.val + (t : ℂ) • η)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    0 ≤ coefficientInfinitesimalTeichmullerFunction R hg hgenus hΓ hfree hp ξ η ∧
      ‖nonzeroBersDerivative R hp hg hgenus hΓ ξ η‖ ≤
        3 * coefficientInfinitesimalTeichmullerFunction R hg hgenus hΓ hfree hp ξ η ∧
      coefficientInfinitesimalTeichmullerFunction R hg hgenus hΓ hfree hp ξ η ≤
        (4 / (1 - k ^ 2)) * ‖η‖ := by
  rw [coefficientInfinitesimalTeichmullerFunction_eq_of_tendsto R hg hgenus hΓ hfree hp ξ η L hL]
  exact coefficientDistanceQuotient_genuine_limit_bounds R hg hgenus hΓ hfree hp ξ η L hξk hk hL

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
