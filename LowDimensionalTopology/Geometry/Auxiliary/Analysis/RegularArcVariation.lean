/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.RectifiableWeightedLength
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.LocalBoundedVariation

/-! The variation clock of an embedded plane arc with locally regular image.
The initial clock need only be continuous and strictly monotone. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace LowDimensionalTopology.Geometry.Auxiliary.RegularArc

variable {f g : ℝ → ℂ} {r : ℝ → ℝ} {a b : ℝ}

/-- A local regular parametrization of the image makes the original
curve rectifiable, including singular increasing changes of parameter. -/
theorem variation_eq (hab : a ≤ b) (hf : EqOn f (g ∘ r) (Icc a b))
    (hr : ContinuousOn r (Icc a b)) (hm : MonotoneOn r (Icc a b)) :
    eVariationOn f (Icc a b) = eVariationOn g (Icc (r a) (r b)) := by
  rw [eVariationOn.congr hf, eVariationOn.comp_eq_of_monotoneOn g r hm,
    ContinuousOn.image_Icc_of_monotoneOn hab hr hm]

theorem boundedVariation (hab : a ≤ b) (hf : EqOn f (g ∘ r) (Icc a b))
    (hr : ContinuousOn r (Icc a b)) (hm : MonotoneOn r (Icc a b))
    (hg : ∀ u ∈ Icc (r a) (r b), ContDiffAt ℝ 1 g u) :
    BoundedVariationOn f (Icc a b) := by
  have hg' : ContDiffOn ℝ 1 g (Icc (r a) (r b)) := fun u hu => (hg u hu).contDiffWithinAt
  obtain ⟨K, hK⟩ := hg'.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  unfold BoundedVariationOn
  rw [variation_eq hab hf hr hm]
  exact hK.comp_boundedVariationOn (mapsTo_id _) (BoundedVariationOn.id_Icc _ _)

theorem variation_integral (hab : a ≤ b) (hf : EqOn f (g ∘ r) (Icc a b))
    (hr : ContinuousOn r (Icc a b)) (hm : MonotoneOn r (Icc a b))
    (hg : ∀ u ∈ Icc (r a) (r b), ContDiffAt ℝ 1 g u) :
    (eVariationOn f (Icc a b)).toReal = ∫ u in r a..r b, ‖deriv g u‖ := by
  have hrab := hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have hg' : ContDiffOn ℝ 1 g (Icc (r a) (r b)) := fun u hu => (hg u hu).contDiffWithinAt
  obtain ⟨K, hK⟩ := hg'.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hac : AbsolutelyContinuousOnInterval g (r a) (r b) :=
    LipschitzOnWith.absolutelyContinuousOnInterval (by rw [uIcc_of_le hrab]; exact hK)
  rw [variation_eq hab hf hr hm, LiZhongQC.s26v_b_eVariation_eq hrab hac,
    intervalIntegral.integral_of_le hrab, integral_Ioc_eq_integral_Ioo,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _ => norm_nonneg _))
      (measurable_deriv g).norm.aestronglyMeasurable]
  simp only [ofReal_norm]

/-- With variation proportional to time, a monotone coordinate on a
regular image arc acquires an everywhere positive derivative. -/
theorem derivative_coordinate_eq
    (hBV : BoundedVariationOn f (Icc 0 1))
    {l : ℝ} (hl : 0 < l) (hlength : ∀ u ∈ Icc (0 : ℝ) 1,
      variationOnFromTo f (Icc 0 1) 0 u = l * u)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hf : EqOn f (g ∘ r) (Icc a b))
    (hr : ContinuousOn r (Icc a b)) (hm : MonotoneOn r (Icc a b))
    (hg : ∀ u ∈ Icc (r a) (r b), ContDiffAt ℝ 1 g u ∧ deriv g u ≠ 0)
    {t : ℝ} (ht : t ∈ Ioo a b) : HasDerivAt r (‖deriv g (r t)‖ / l)⁻¹ t := by
  have hab := (ht.1.trans ht.2).le
  have hmon (u : ℝ) (hu : u ∈ Icc a b) : r u ∈ Icc (r a) (r b) :=
    ⟨hm (left_mem_Icc.mpr hab) hu hu.1, hm hu (right_mem_Icc.mpr hab) hu.2⟩
  have hrt := hmon t (Ioo_subset_Icc_self ht)
  let V := fun y => (l * a + ∫ z in r a..y, ‖deriv g z‖) / l
  have hV : ∀ᶠ u in 𝓝 t, V (r u) = u := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
    have hsub : Icc a u ⊆ Icc a b := Icc_subset_Icc le_rfl hu.2
    have hsub' : Icc a u ⊆ Icc 0 1 := hsub.trans (Icc_subset_Icc ha hb)
    have hadd := variationOnFromTo.add hBV.locallyBoundedVariationOn
      (left_mem_Icc.mpr zero_le_one) (hsub' (left_mem_Icc.mpr hu.1))
        (hsub' (right_mem_Icc.mpr hu.1))
    rw [hlength a (hsub' (left_mem_Icc.mpr hu.1)),
      hlength u (hsub' (right_mem_Icc.mpr hu.1)), variationOnFromTo.eq_of_le _ _ hu.1,
      inter_eq_self_of_subset_right hsub', variation_integral hu.1 (hf.mono hsub) (hr.mono hsub)
        (hm.mono hsub) (fun z hz => (hg z ⟨hz.1, hz.2.trans (hmon u hu).2⟩).1)] at hadd
    exact (div_eq_iff hl.ne').mpr (hadd.trans (mul_comm _ _))
  have hc (z : ℝ) (hz : z ∈ Icc (r a) (r b)) : ContinuousAt (fun x => ‖deriv g x‖) z :=
    ((hg z hz).1.derivWithin (m := 0) (by simp)).continuousAt.norm
  have hi : IntervalIntegrable (fun x => ‖deriv g x‖) volume (r a) (r t) :=
    ContinuousOn.intervalIntegrable_of_Icc hrt.1 fun z hz =>
      (hc z ⟨hz.1, hz.2.trans hrt.2⟩).continuousWithinAt
  have hd : HasDerivAt V (‖deriv g (r t)‖ / l) (r t) :=
    ((intervalIntegral.integral_hasDerivAt_right hi
      (measurable_deriv g).norm.stronglyMeasurable.stronglyMeasurableAtFilter
      (hc _ hrt)).const_add _).div_const _
  have hv := div_pos (norm_pos_iff.mpr (hg _ hrt).2) hl
  exact HasDerivAt.of_local_left_inverse
    (hr.continuousAt (Icc_mem_nhds ht.1 ht.2)) hd hv.ne' hV

theorem derivative_coordinate
    (hBV : BoundedVariationOn f (Icc 0 1))
    {l : ℝ} (hl : 0 < l) (hlength : ∀ u ∈ Icc (0 : ℝ) 1,
      variationOnFromTo f (Icc 0 1) 0 u = l * u)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hf : EqOn f (g ∘ r) (Icc a b))
    (hr : ContinuousOn r (Icc a b)) (hm : MonotoneOn r (Icc a b))
    (hg : ∀ u ∈ Icc (r a) (r b), ContDiffAt ℝ 1 g u ∧ deriv g u ≠ 0)
    {t : ℝ} (ht : t ∈ Ioo a b) : ∃ v : ℝ, 0 < v ∧ HasDerivAt r v t := by
  have hrt : r t ∈ Icc (r a) (r b) := by
    rw [← ContinuousOn.image_Icc_of_monotoneOn (ht.1.trans ht.2).le hr hm]
    exact mem_image_of_mem _ (Ioo_subset_Icc_self ht)
  exact ⟨_, inv_pos.mpr (div_pos (norm_pos_iff.mpr (hg _ hrt).2) hl),
    derivative_coordinate_eq hBV hl hlength ha hb hf hr hm hg ht⟩

end LowDimensionalTopology.Geometry.Auxiliary.RegularArc
