module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalInfinitesimalDistanceDescent
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalBersDistanceComparison

/-!
# Vanishing original distance variation and the actual Bers kernel

A genuine zero positive directional distance limit is equivalent to a zero
actual Bers derivative. In kernel directions the limit exists and the
original totalized infinitesimal function is zero. No limit existence in
other directions or converse for a merely totalized zero value is asserted.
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

include hg hgenus in
private theorem originalDistance_comm (a b : TeichmullerSpace.{0, 0} R) :
    fromQCDistance R a b = fromQCDistance R b a := by
  let := qcMetricSpace R hg hgenus
  rw [← qcMetricSpace_dist R hg hgenus a b, ← qcMetricSpace_dist R hg hgenus b a]
  exact dist_comm a b

/-- An actual Bers-kernel direction has a genuine zero directional distance
limit in the original full-log metric. -/
theorem tendsto_coefficientDistanceQuotient_zero_of_bersDerivative_eq_zero
    (ξ : Ball Γ) (η : Space Γ)
    (hker : nonzeroBersDerivative R hp hg hgenus hΓ ξ η = 0) :
    Tendsto (fun t : ℝ =>
      fromQCDistance R (π ξ.val) (π (ξ.val + (t : ℂ) • η)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let S := originalBersCoefficientSection hΓ ξ
  let D := originalBersCoefficientSectionDerivative R hp hg hgenus hΓ ξ
  let f : ℝ → Space Γ := fun t => S (B (ξ.val + (t : ℂ) • η))
  have hf' : HasDerivAt f (D (nonzeroBersDerivative R hp hg hgenus hΓ ξ η)) 0 := by
    have hsec : HasFDerivAt S D (B ξ.val) :=
      hasFDerivAt_originalBersCoefficientSection R hp hg hgenus hΓ ξ
    have hd := hsec.comp ξ.val
      (hasFDerivAt_automorphicProjection_nonzero R hp hg hgenus hΓ ξ)
    exact (hd.restrictScalars ℝ).comp_hasDerivAt_of_eq 0
      (hasDerivAt_coefficientLine ξ.val η) (by simp)
  have hf : HasDerivAt f 0 0 := by simpa only [hker, map_zero] using hf'
  have hf0 : f 0 = ξ.val := by
    change S (B (ξ.val + (0 : ℂ) • η)) = ξ.val
    rw [zero_smul, add_zero]
    exact originalBersCoefficientSection_base hΓ ξ
  have hunit : ‖f 0‖ < 1 := by rw [hf0]; exact Ball.norm_lt_one ξ
  have hlim := tendsto_fromQCDistance_coefficient_curves_div_zero R hg hgenus hΓ hfree hp
    hf (hasDerivAt_const (0 : ℝ) ξ.val) hf0 hunit
  have hline : Tendsto (fun t : ℝ => ξ.val + (t : ℂ) • η) (𝓝 0) (𝓝 ξ.val) := by
    simpa only [ContinuousAt, Complex.ofReal_zero, zero_smul, add_zero] using
      (hasDerivAt_coefficientLine ξ.val η).continuousAt
  have hproj : ∀ᶠ t in 𝓝[>] (0 : ℝ), π (f t) = π (ξ.val + (t : ℂ) • η) :=
    (hline.eventually (coefficientProjection_originalBersCoefficientSection_eventually
      R hg hgenus hΓ hfree hp ξ ξ rfl)).filter_mono nhdsWithin_le_nhds
  apply hlim.congr'
  filter_upwards [hproj] with t ht
  rw [ht, originalDistance_comm R hg hgenus]

/-- A genuine zero original directional distance limit forces the actual
nonzero Bers derivative to vanish. -/
theorem bersDerivative_eq_zero_of_tendsto_coefficientDistanceQuotient_zero
    (ξ : Ball Γ) (η : Space Γ)
    (hL : Tendsto (fun t : ℝ =>
      fromQCDistance R (π ξ.val) (π (ξ.val + (t : ℂ) • η)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    nonzeroBersDerivative R hp hg hgenus hΓ ξ η = 0 := by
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
      simpa only [zero_mul] using hL.mul ht
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with t hpos
    exact div_mul_cancel₀ (d t) (ne_of_gt hpos)
  have hδ0 : Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using hd0.add (ht.pow 2)
  have hδquot : Tendsto (fun t => δ t / t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hh : Tendsto (fun t => d t / t + t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [zero_add] using hL.add ht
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
  have hupper : Tendsto (fun t => 3 * (δ t / t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hδquot
  have hzero : Tendsto (fun t => ‖B (line t) - B ξ.val‖ / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply squeeze_zero' ?_ hbound hupper
    filter_upwards [self_mem_nhdsWithin] with t hpos
    exact div_nonneg (norm_nonneg _) hpos.le
  exact norm_eq_zero.mp (tendsto_nhds_unique hnormSlope hzero)

/-- The actual Bers kernel is exactly the directions with a genuine zero
positive first variation of the original full-log distance. -/
theorem tendsto_coefficientDistanceQuotient_zero_iff
    (ξ : Ball Γ) (η : Space Γ) :
    Tendsto (fun t : ℝ =>
      fromQCDistance R (π ξ.val) (π (ξ.val + (t : ℂ) • η)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) ↔
        nonzeroBersDerivative R hp hg hgenus hΓ ξ η = 0 :=
  ⟨bersDerivative_eq_zero_of_tendsto_coefficientDistanceQuotient_zero
      R hg hgenus hΓ hfree hp ξ η,
    tendsto_coefficientDistanceQuotient_zero_of_bersDerivative_eq_zero
      R hg hgenus hΓ hfree hp ξ η⟩

/-- On actual Bers-kernel directions the original totalized function is zero,
because its defining directional limit genuinely exists and equals zero. -/
theorem coefficientInfinitesimalTeichmullerFunction_eq_zero_of_bersDerivative_eq_zero
    (ξ : Ball Γ) (η : Space Γ)
    (hker : nonzeroBersDerivative R hp hg hgenus hΓ ξ η = 0) :
    coefficientInfinitesimalTeichmullerFunction R hg hgenus hΓ hfree hp ξ η = 0 :=
  coefficientInfinitesimalTeichmullerFunction_eq_of_tendsto R hg hgenus hΓ hfree hp ξ η 0
    (tendsto_coefficientDistanceQuotient_zero_of_bersDerivative_eq_zero
      R hg hgenus hΓ hfree hp ξ η hker)

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
