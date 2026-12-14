/-
The normalized first variation, its kernel continuity and inversion change of
variables are due to Wu Xiaobin, Li-Zhong-QC-formalization, fixed commit
1c0d5473c020b66ed5106331a38a61536760b9b2 (Apache-2.0). The full coefficient
inversion below adapts the existing proof of ahI_var_invConj by retaining the
entire coefficient instead of its exterior cutoff.
-/
module

public import LowDimensionalTopology.External.LiZhongQC.Ch02.S13_Representation
public import Mathlib.Analysis.Normed.Field.Lemmas

/-! # Continuity and normalization at infinity of the actual first variation -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Filter Topology MeasureTheory Metric Bornology
open scoped ComplexConjugate Real

namespace LowDimensionalTopology.Geometry.Quasiconformal

open LiZhongQC

/-- The existing L1 kernel continuity gives continuity of the actual integral variation. -/
theorem ahVar_continuous_of_bounded {μ : ℂ → ℂ} {k : ℝ} (hk : 0 ≤ k)
    (hμ : IsBeltramiCoeff μ univ k) : Continuous (ahVar μ) := by
  rw [continuous_iff_continuousAt]
  intro w
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hc : 0 < k / π + 1 := by positivity
  obtain ⟨δ, hδ, hkernel⟩ := ah_ker_continuous w (ε / (k / π + 1)) (by positivity)
  refine ⟨δ, hδ, fun a ha => ?_⟩
  rw [dist_eq_norm] at ha ⊢
  have hI := hkernel a ha
  have hI0 : 0 ≤ ∫ ζ, ‖ahKer a ζ - ahKer w ζ‖ :=
    integral_nonneg fun _ => norm_nonneg _
  calc
    ‖ahVar μ a - ahVar μ w‖ ≤
        (k / π) * ∫ ζ, ‖ahKer a ζ - ahKer w ζ‖ := by
      convert ahF_var_sub_bound a w hμ using 1
      ring
    _ ≤ (k / π + 1) * ∫ ζ, ‖ahKer a ζ - ahKer w ζ‖ :=
      mul_le_mul_of_nonneg_right (by linarith) hI0
    _ < ε := by
      have h := (lt_div_iff₀ hc).mp hI
      simpa only [mul_comm] using h

/-- The literal coefficient under the coordinate inversion. -/
def invertedVariationCoefficient (μ : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  μ ζ⁻¹ * (ζ ^ 2 / conj ζ ^ 2)

theorem invertedVariationCoefficient_bounded {μ : ℂ → ℂ} {k : ℝ} (hk : 0 ≤ k)
    (hμ : IsBeltramiCoeff μ univ k) :
    IsBeltramiCoeff (invertedVariationCoefficient μ) univ k := by
  obtain ⟨hm, hb⟩ := hμ
  rw [Measure.restrict_univ] at hm hb
  constructor
  · rw [Measure.restrict_univ]
    have hm' : Measurable (fun ζ : ℂ => hm.mk μ ζ⁻¹ * (ζ ^ 2 / conj ζ ^ 2)) :=
      (hm.stronglyMeasurable_mk.measurable.comp measurable_inv).mul
        ((measurable_id.pow_const 2).div (Complex.continuous_conj.measurable.pow_const 2))
    refine hm'.aestronglyMeasurable.congr ?_
    filter_upwards [nx_ae_inv hm.ae_eq_mk] with ζ hζ
    simp only [invertedVariationCoefficient, hζ]
  · rw [Measure.restrict_univ]
    filter_upwards [nx_ae_inv hb] with ζ hζ
    rw [invertedVariationCoefficient, norm_mul]
    calc
      ‖μ ζ⁻¹‖ * ‖ζ ^ 2 / conj ζ ^ 2‖ ≤ k * 1 :=
        mul_le_mul hζ (nxI1_norm_sq_div_conj_sq_le ζ) (norm_nonneg _) hk
      _ = k := mul_one k

/-- The existing normalized kernel inversion identity for the entire coefficient. -/
theorem ahVar_inversion (μ : ℂ → ℂ) {w : ℂ} (hw : w ≠ 0) :
    ahVar (invertedVariationCoefficient μ) w⁻¹ = -ahVar μ w / w ^ 2 := by
  have hpt : ∀ ξ : ℂ, ξ ≠ 0 → ξ ≠ 1 → ξ ≠ w →
      ((‖ξ‖ ^ 4)⁻¹ : ℝ) • (invertedVariationCoefficient μ ξ⁻¹ * ahKer w⁻¹ ξ⁻¹) =
        -(w ^ 2)⁻¹ * (μ ξ * ahKer w ξ) := by
    intro ξ h0 h1 hξw
    have hn : (((‖ξ‖ ^ 4)⁻¹ : ℝ) : ℂ) = ((ξ * conj ξ) ^ 2)⁻¹ := by
      rw [Complex.mul_conj, ← Complex.sq_norm]
      push_cast
      ring
    have hc : conj ξ ≠ 0 := (map_ne_zero _).mpr h0
    have hξ1 : ξ - 1 ≠ 0 := sub_ne_zero.mpr h1
    have hξw' : ξ - w ≠ 0 := sub_ne_zero.mpr hξw
    have h1ξ : 1 - ξ ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have hwξ : w - ξ ≠ 0 := sub_ne_zero.mpr (Ne.symm hξw)
    have e1 : ξ⁻¹ - 1 = (1 - ξ) / ξ := by field_simp
    have e2 : ξ⁻¹ - w⁻¹ = (w - ξ) / (ξ * w) := by field_simp
    rw [Complex.real_smul, hn, invertedVariationCoefficient, inv_inv,
      ahKer, ahKer, map_inv₀, e1, e2]
    field_simp
    ring
  have hae : ∀ᵐ ξ : ℂ, ξ ≠ 0 ∧ ξ ≠ 1 ∧ ξ ≠ w := by
    have h3 : ∀ b : ℂ, ∀ᵐ ξ : ℂ, ξ ≠ b :=
      fun b => compl_mem_ae_iff.2 (measure_singleton b)
    filter_upwards [h3 0, h3 1, h3 w] with ξ ha hb hc
    exact ⟨ha, hb, hc⟩
  have hint : ∫ ζ, invertedVariationCoefficient μ ζ * ahKer w⁻¹ ζ =
      -(w ^ 2)⁻¹ * ∫ ξ, μ ξ * ahKer w ξ := by
    rw [ahI_integral_comp_inv
      (fun ζ => invertedVariationCoefficient μ ζ * ahKer w⁻¹ ζ), ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae] with ξ hξ
    exact hpt ξ hξ.1 hξ.2.1 hξ.2.2
  rw [ahVar, ahVar, hint]
  ring

/-- The same actual normalized first variation has the required subquadratic growth. -/
theorem ahVar_div_sq_tendsto_zero {μ : ℂ → ℂ} {k : ℝ} (hk : 0 ≤ k)
    (hμ : IsBeltramiCoeff μ univ k) :
    Tendsto (fun z : ℂ => ahVar μ z / z ^ 2) (cocompact ℂ) (𝓝 0) := by
  rw [← Metric.cobounded_eq_cocompact]
  have hμi := invertedVariationCoefficient_bounded hk hμ
  have hlim := ((ahVar_continuous_of_bounded hk hμi).tendsto 0).comp
    (tendsto_inv₀_cobounded : Tendsto (fun z : ℂ => z⁻¹) (cobounded ℂ) (𝓝 0))
  have hlim' : Tendsto (fun z : ℂ => -ahVar (invertedVariationCoefficient μ) z⁻¹)
      (cobounded ℂ) (𝓝 0) := by
    simpa [ahVar, ahKer] using hlim.neg
  apply hlim'.congr'
  filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz
  rw [ahVar_inversion μ hz]
  ring

end LowDimensionalTopology.Geometry.Quasiconformal
