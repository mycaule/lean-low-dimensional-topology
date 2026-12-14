module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NegativeCrossingTwistSigns
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.TwoCrossingTwistLength

/-! Both angular directions retain the actual two-crossing length growth.
The negative-time case uses the positive matrix cone in the same oriented clock. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian Surfaces Teichmuller.AngularTwist
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Two actual disjoint cuts crossed by the same positive full-period
geodesic give twice the physical angular time as a length lower bound. -/
theorem two_crossing_axisTwist_length_lower_neg
    {γ : ℝ → ℍ} (hγ : IsHGeodesicParam γ)
    (D : Deck) (hD : realSLMobius D ≠ 1) (htD : 4 < (Matrix.trace D.val) ^ 2)
    (T : ℝ) (hT : 0 < T) (hperiod : ∀ u, γ (u + T) = D • γ u)
    (B C : Deck) (x y : ℝ)
    (hx : γ x ∈ range (stripClock B)) (hy : γ y ∈ range (stripClock C))
    (hneB : range γ ≠ range (stripClock B)) (hneC : range γ ≠ range (stripClock C))
    (hdis : ((HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ B)).HDisjoint
      ((HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ C)))
    (t : ℝ) (ht : t < 0)
    (htW : 4 < (Matrix.trace
      (axisTwistMatrix B (crossingSpeed γ B x) t *
        axisTwistMatrix C (crossingSpeed γ C y) t * D).val) ^ 2) :
    2 * (-t) ≤ LiZhongQC.translationLength D + LiZhongQC.translationLength
      (axisTwistMatrix B (crossingSpeed γ B x) t *
        axisTwistMatrix C (crossingSpeed γ C y) t * D) := by
  obtain ⟨Q, c, hnorm⟩ := hγ.exists_positive_SL_clock_normalizer D hD htD T hT hperiod
  let U := axisTwistMatrix B (crossingSpeed γ B x) t
  let V := axisTwistMatrix C (crossingSpeed γ C y) t
  let Uq := Q * U * Q⁻¹
  let Vq := Q * V * Q⁻¹
  let P := Uq * Vq
  let Dq := Q * D * Q⁻¹
  have hUsign := axisTwistMatrix_positive_of_negative_clock_time Q c hnorm B x hx hneB t ht
  have hVsign := axisTwistMatrix_positive_of_negative_clock_time Q c hnorm C y hy hneC t ht
  obtain ⟨hU, htU, hUaxis, hUlen⟩ := axisTwistMatrix_axis_and_length B (crossingSpeed γ B x) t
    (crossingSpeed_eq_half_or_neg_half _ _ _) ht.ne
  obtain ⟨hV, htV, hVaxis, hVlen⟩ := axisTwistMatrix_axis_and_length C (crossingSpeed γ C y) t
    (crossingSpeed_eq_half_or_neg_half _ _ _) ht.ne
  have hUq : realSLMobius Uq ≠ 1 := hSL_nontrivial_conjugation U Q hU
  have hVq : realSLMobius Vq ≠ 1 := hSL_nontrivial_conjugation V Q hV
  have htUq : 4 < (Matrix.trace Uq.val) ^ 2 := by dsimp only [Uq]; rwa [hSL_trace_conjugation]
  have htVq : 4 < (Matrix.trace Vq.val) ^ 2 := by dsimp only [Vq]; rwa [hSL_trace_conjugation]
  have hUline : hHyperbolicAxis U hU htU =
      (HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ B) := by
    apply HalfPlaneLine.carrier_injective
    rw [← hUaxis]
    exact translated_imaginaryAxisParam_range B
  have hVline : hHyperbolicAxis V hV htV =
      (HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ C) := by
    apply HalfPlaneLine.carrier_injective
    rw [← hVaxis]
    exact translated_imaginaryAxisParam_range C
  have hdisUV : (hHyperbolicAxis U hU htU).HDisjoint (hHyperbolicAxis V hV htV) := by
    rwa [hUline, hVline]
  have hdisq : (hHyperbolicAxis Uq hUq htUq).HDisjoint (hHyperbolicAxis Vq hVq htVq) := by
    rw [hHyperbolicAxis_conjugation U Q hU htU, hHyperbolicAxis_conjugation V Q hV htV]
    apply (hHyperbolicAxis U hU htU).hDisjoint_realGL_image (hHyperbolicAxis V hV htV)
      _ _ (Matrix.SpecialLinearGroup.mapGL ℝ Q) (by change 0 < Q.val.det; rw [Q.det_coe]; norm_num)
      (HalfPlaneLine.realGLMap_carrier _ _).symm (HalfPlaneLine.realGLMap_carrier _ _).symm hdisUV
  have hPbound : 2 * (-t) ≤ hTranslationLength (hSLIsometry P) := by
    have h := hTranslationLength_add_le_positive_disjoint_product Uq Vq hUq hVq
      htUq htVq hUsign hVsign hdisq
    rw [hSL_translationLength_conjugation, hSL_translationLength_conjugation,
      hUlen, hVlen, abs_of_neg ht] at h
    linarith
  have hPhyp := qc_isHyperbolic_of_hTranslationLength_pos P (by linarith)
  have htP : 4 < (Matrix.trace P.val) ^ 2 := by
    have h : 2 < |Matrix.trace P.val| := by
      simpa only [LiZhongQC.IsHyperbolic, LiZhongQC.slTrace, Matrix.trace_fin_two] using hPhyp
    nlinarith [sq_abs (Matrix.trace P.val)]
  have hP := realSLMobius_ne_one_of_trace_sq_gt_four P htP
  obtain ⟨p, hpP, hp0⟩ := hHyperbolicAxis_meets_vertical_of_positive_entries P hP htP
    (positive_product_entries Uq Vq hUsign hVsign)
  have hDq := hSL_nontrivial_conjugation D Q hD
  have htDq : 4 < (Matrix.trace Dq.val) ^ 2 := by dsimp only [Dq]; rwa [hSL_trace_conjugation]
  have hpDq : p ∈ (hHyperbolicAxis Dq hDq htDq).carrier := by
    rw [hHyperbolicAxis_conjugation D Q hD htD, HalfPlaneLine.realGLMap_carrier]
    obtain ⟨u, hu⟩ : p ∈ range imaginaryAxisParam := imaginaryAxisParam_range ▸ hp0
    refine ⟨γ (u - c), ?_, ?_⟩
    · rw [← (equivariant_hGeodesic_axis_and_period D hD htD hγ T hperiod).1]
      exact mem_range_self _
    · change Q • γ (u - c) = p
      rw [hnorm, sub_add_cancel, hu]
  have hword : P * Dq = Q * (U * V * D) * Q⁻¹ := by dsimp only [P, Uq, Vq, Dq]; group
  have htword : 4 < (Matrix.trace (P * Dq).val) ^ 2 := by
    rw [hword, hSL_trace_conjugation]
    exact htW
  have h := hTranslationLength_abs_sub_le_product_of_axes_meet P Dq hP hDq htP htDq
    htword p hpP hpDq
  have hlow : hTranslationLength (hSLIsometry P) ≤ hTranslationLength (hSLIsometry Dq) +
      hTranslationLength (hSLIsometry (P * Dq)) := by
    linarith [le_abs_self (hTranslationLength (hSLIsometry P) - hTranslationLength (hSLIsometry Dq))]
  rw [hword, hSL_translationLength_conjugation, hSL_translationLength_conjugation] at hlow
  have hDhyp := qc_isHyperbolic_of_hTranslationLength_pos D (hHyperbolic_translationLength_pos D hD htD)
  have hWhyp : LiZhongQC.IsHyperbolic (U * V * D) := by
    change 2 < |LiZhongQC.slTrace (U * V * D)|
    rw [LiZhongQC.slTrace, ← Matrix.trace_fin_two]
    nlinarith [sq_abs (Matrix.trace (U * V * D).val), abs_nonneg (Matrix.trace (U * V * D).val)]
  rw [liZhong_translationLength_eq_native D hDhyp, liZhong_translationLength_eq_native _ hWhyp]
  exact hPbound.trans hlow

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Two actual disjoint cuts crossed by the same positive full-period
geodesic give twice the physical angular time as a length lower bound. -/
theorem two_crossing_axisTwist_abs_length_lower
    {γ : ℝ → ℍ} (hγ : IsHGeodesicParam γ)
    (D : Deck) (hD : realSLMobius D ≠ 1) (htD : 4 < (Matrix.trace D.val) ^ 2)
    (T : ℝ) (hT : 0 < T) (hperiod : ∀ u, γ (u + T) = D • γ u)
    (B C : Deck) (x y : ℝ)
    (hx : γ x ∈ range (stripClock B)) (hy : γ y ∈ range (stripClock C))
    (hneB : range γ ≠ range (stripClock B)) (hneC : range γ ≠ range (stripClock C))
    (hdis : ((HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ B)).HDisjoint
      ((HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ C)))
    (t : ℝ) (ht : t ≠ 0)
    (htW : 4 < (Matrix.trace
      (axisTwistMatrix B (crossingSpeed γ B x) t *
        axisTwistMatrix C (crossingSpeed γ C y) t * D).val) ^ 2) :
    2 * |t| ≤ LiZhongQC.translationLength D + LiZhongQC.translationLength
      (axisTwistMatrix B (crossingSpeed γ B x) t *
        axisTwistMatrix C (crossingSpeed γ C y) t * D) := by
  rcases ht.lt_or_gt with ht | ht
  · simpa only [abs_of_neg ht] using two_crossing_axisTwist_length_lower_neg
      hγ D hD htD T hT hperiod B C x y hx hy hneB hneC hdis t ht htW
  · simpa only [abs_of_pos ht] using two_crossing_axisTwist_length_lower
      hγ D hD htD T hT hperiod B C x y hx hy hneB hneC hdis t ht htW

end LowDimensionalTopology.Geometry.Hyperbolic
