module

public import LowDimensionalTopology.Geometry.Surfaces.LegendreReciprocalAlgebra
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The reciprocal Legendre involution in the original one-point-compactification topology. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped OnePoint

namespace LowDimensionalTopology.Geometry.Surfaces.Legendre

private theorem continuousAt_affineReciprocal (l : LegendreParameter)
    (a : LegendreAffineCurve l) (ha : a.val.1 ≠ 0) : ContinuousAt (affineReciprocal l) a := by
  apply tendsto_subtype_rng.mpr
  have hz : ContinuousAt (fun b : LegendreAffineCurve l => b.val.1) a :=
    (continuous_projection l).continuousAt
  have hw : ContinuousAt (fun b : LegendreAffineCurve l => b.val.2) a :=
    (continuous_snd.comp continuous_subtype_val).continuousAt
  exact (continuousAt_const.div hz ha).prodMk
    ((continuousAt_const.mul hw).div (hz.pow 2) (pow_ne_zero 2 ha))

private theorem tendsto_affineReciprocal_cocompact (l : LegendreParameter) :
    Tendsto (affineReciprocal l) (cocompact (LegendreAffineCurve l)) (𝓝 (zeroPoint l)) := by
  have hz : Tendsto (projection l) (cocompact (LegendreAffineCurve l)) (cocompact ℂ) :=
    (isProperMap_iff_tendsto_cocompact.mp (isProperMap_projection l)).2
  have hzi : Tendsto (fun a : LegendreAffineCurve l => (projection l a)⁻¹)
      (cocompact (LegendreAffineCurve l)) (𝓝 (0 : ℂ)) := by
    apply tendsto_inv₀_cobounded.comp
    simpa only [Metric.cobounded_eq_cocompact] using hz
  have hz' : Tendsto (fun a : LegendreAffineCurve l => (affineReciprocal l a).val.1)
      (cocompact (LegendreAffineCurve l)) (𝓝 (0 : ℂ)) := by
    simpa only [affineReciprocal, projection, div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds.mul hzi : Tendsto (fun a => l.val * (projection l a)⁻¹) _ (𝓝 (l.val * 0)))
  have hc : Tendsto (fun a : LegendreAffineCurve l => cubic l (affineReciprocal l a).val.1)
      (cocompact (LegendreAffineCurve l)) (𝓝 (0 : ℂ)) := by
    have hh : Tendsto (fun a : LegendreAffineCurve l => cubic l (affineReciprocal l a).val.1)
        (cocompact (LegendreAffineCurve l)) (𝓝 (cubic l 0)) :=
      (continuous_cubic l).continuousAt.tendsto.comp hz'
    simpa only [cubic, zero_mul] using hh
  have hwNorm (a : LegendreAffineCurve l) : ‖(affineReciprocal l a).val.2‖ =
      Real.sqrt ‖cubic l (affineReciprocal l a).val.1‖ := by
    change ‖(affineReciprocal l a).val.2‖ = Real.sqrt ‖(affineReciprocal l a).val.1 *
      ((affineReciprocal l a).val.1 - 1) * ((affineReciprocal l a).val.1 - l.val)‖
    rw [← (affineReciprocal l a).property, norm_pow, Real.sqrt_sq (norm_nonneg _)]
  have hw' : Tendsto (fun a : LegendreAffineCurve l => (affineReciprocal l a).val.2)
      (cocompact (LegendreAffineCurve l)) (𝓝 (0 : ℂ)) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [hwNorm, norm_zero, Real.sqrt_zero] using hc.norm.sqrt
  exact tendsto_subtype_rng.mpr (hz'.prodMk_nhds hw')

private theorem continuousAt_reciprocalFun_infty (l : LegendreParameter) :
    ContinuousAt (reciprocalFun l) ∞ := by
  apply OnePoint.continuousAt_infty'.mpr
  have hz : Tendsto (projection l) (cocompact (LegendreAffineCurve l)) (cocompact ℂ) :=
    (isProperMap_iff_tendsto_cocompact.mp (isProperMap_projection l)).2
  have hn : ∀ᶠ a : LegendreAffineCurve l in cocompact (LegendreAffineCurve l), a.val.1 ≠ 0 := by
    simpa only [projection, mem_compl_iff, mem_singleton_iff] using
      hz.eventually (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact
  have he : (fun a : LegendreAffineCurve l => (affineReciprocal l a : LegendreCompactCurve l)) =ᶠ[
      cocompact (LegendreAffineCurve l)] (fun a => reciprocalFun l (a : LegendreCompactCurve l)) := by
    filter_upwards [hn] with a ha
    exact (reciprocalFun_coe_of_fst_ne_zero l a ha).symm
  rw [coclosedCompact_eq_cocompact]
  exact Tendsto.congr' he
    (OnePoint.continuous_coe.continuousAt.tendsto.comp (tendsto_affineReciprocal_cocompact l))

private theorem continuousAt_reciprocalFun_zeroPoint (l : LegendreParameter) :
    ContinuousAt (reciprocalFun l) (zeroPoint l : LegendreCompactCurve l) := by
  apply OnePoint.continuousAt_coe.mpr
  change Tendsto (fun a : LegendreAffineCurve l => reciprocalFun l (a : LegendreCompactCurve l))
    (𝓝 (zeroPoint l)) (𝓝 (reciprocalFun l (zeroPoint l : LegendreCompactCurve l)))
  rw [reciprocalFun_zeroPoint]
  apply OnePoint.hasBasis_nhds_infty.tendsto_right_iff.mpr
  intro K hK
  obtain ⟨R, hR⟩ := hK.2.exists_bound_of_continuousOn (continuous_projection l).continuousOn
  let B : ℝ := max R 0 + 1
  have hB : 0 < B := by dsimp only [B]; positivity
  let ε : ℝ := ‖l.val‖ / B
  have hε : 0 < ε := div_pos (norm_pos_iff.mpr l.property.1) hB
  have hsmall : ∀ᶠ a : LegendreAffineCurve l in 𝓝 (zeroPoint l), ‖a.val.1‖ < ε := by
    have hca : ContinuousAt (projection l) (zeroPoint l) := (continuous_projection l).continuousAt
    have hh := hca.preimage_mem_nhds (ball_mem_nhds (0 : ℂ) hε)
    filter_upwards [hh] with a ha
    simpa only [mem_preimage, projection, mem_ball, dist_zero_right] using ha
  filter_upwards [hsmall] with a ha
  by_cases haz : a.val.1 = 0
  · have he := eq_zeroPoint_of_projection_zero l a haz
    rw [he, reciprocalFun_zeroPoint]
    exact Or.inr rfl
  · rw [reciprocalFun_coe_of_fst_ne_zero l a haz]
    apply Or.inl
    refine ⟨affineReciprocal l a, ?_, rfl⟩
    intro hka
    have hb : ‖l.val / a.val.1‖ ≤ B :=
      (hR (affineReciprocal l a) hka).trans (by dsimp only [B]; linarith [le_max_left R 0])
    have hp : 0 < ‖a.val.1‖ := norm_pos_iff.mpr haz
    rw [norm_div] at hb
    have hmul := (div_le_iff₀ hp).mp hb
    have hlt := (lt_div_iff₀ hB).mp ha
    nlinarith

/-- The compact reciprocal formula is continuous in the original topology. -/
theorem continuous_reciprocalFun (l : LegendreParameter) : Continuous (reciprocalFun l) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  induction z using OnePoint.rec with
  | infty => exact continuousAt_reciprocalFun_infty l
  | coe a =>
    by_cases ha : a.val.1 = 0
    · rw [eq_zeroPoint_of_projection_zero l a ha]
      exact continuousAt_reciprocalFun_zeroPoint l
    · apply OnePoint.continuousAt_coe.mpr
      change Tendsto (fun b : LegendreAffineCurve l => reciprocalFun l (b : LegendreCompactCurve l))
        (𝓝 a) (𝓝 (reciprocalFun l (a : LegendreCompactCurve l)))
      rw [reciprocalFun_coe_of_fst_ne_zero l a ha]
      have hn : ∀ᶠ b : LegendreAffineCurve l in 𝓝 a, b.val.1 ≠ 0 :=
        (continuous_projection l).continuousAt.eventually_ne ha
      have he : (fun b : LegendreAffineCurve l => (affineReciprocal l b : LegendreCompactCurve l)) =ᶠ[
          𝓝 a] (fun b => reciprocalFun l (b : LegendreCompactCurve l)) := by
        filter_upwards [hn] with b hb
        exact (reciprocalFun_coe_of_fst_ne_zero l b hb).symm
      exact Tendsto.congr' he
        (OnePoint.continuous_coe.continuousAt.tendsto.comp (continuousAt_affineReciprocal l a ha))

/-- The actual reciprocal homeomorphism exchanges infinity with the zero branch point. -/
def reciprocal (l : LegendreParameter) : LegendreCompactCurve l ≃ₜ LegendreCompactCurve l where
  toFun := reciprocalFun l
  invFun := reciprocalFun l
  left_inv := reciprocalFun_involutive l
  right_inv := reciprocalFun_involutive l
  continuous_toFun := continuous_reciprocalFun l
  continuous_invFun := continuous_reciprocalFun l

@[simp] theorem reciprocal_infty (l : LegendreParameter) :
    reciprocal l ∞ = (zeroPoint l : LegendreCompactCurve l) := rfl

@[simp] theorem reciprocal_zeroPoint (l : LegendreParameter) :
    reciprocal l (zeroPoint l : LegendreCompactCurve l) = ∞ := reciprocalFun_zeroPoint l

theorem reciprocal_involutive (l : LegendreParameter) : Function.Involutive (reciprocal l) :=
  reciprocalFun_involutive l

theorem reciprocal_coe_of_fst_ne_zero (l : LegendreParameter)
    (a : LegendreAffineCurve l) (ha : a.val.1 ≠ 0) :
    ∃ b : LegendreAffineCurve l, reciprocal l (a : LegendreCompactCurve l) = (b : LegendreCompactCurve l) ∧
      b.val.1 = l.val / a.val.1 ∧ b.val.2 = l.val * a.val.2 / a.val.1 ^ 2 :=
  ⟨affineReciprocal l a, reciprocalFun_coe_of_fst_ne_zero l a ha, rfl, rfl⟩

theorem reciprocal_infty_ne_infty (l : LegendreParameter) : reciprocal l ∞ ≠ ∞ :=
  OnePoint.coe_ne_infty _

end LowDimensionalTopology.Geometry.Surfaces.Legendre
