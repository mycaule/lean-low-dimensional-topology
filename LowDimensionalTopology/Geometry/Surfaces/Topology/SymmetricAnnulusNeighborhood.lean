module
public import LowDimensionalTopology.External.LiZhongQC.Ch01.S04_ModulusExtremalLength
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.Atlas
public import Mathlib.Topology.MetricSpace.Thickening

/-! Symmetric round annuli inside actual neighbourhoods of the unit circle. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Metric
namespace LowDimensionalTopology.Geometry.Surfaces

/-- Every open neighbourhood of the whole unit circle contains a symmetric
round annulus preserved by complex reciprocation. -/
theorem exists_symmetric_annulus_subset_open (V : Set ℂ) (hV : IsOpen V)
    (hunit : sphere (0 : ℂ) 1 ⊆ V) :
    ∃ a : ℝ, 1 < a ∧ LiZhongQC.annulus a⁻¹ a ⊆ V := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hV hunit
  let t : ℝ := min (δ / 2) (1 / 2)
  have ht : 0 < t := lt_min (by linarith) (by norm_num)
  have htδ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have ha : 0 < 1 + t := by linarith
  refine ⟨1 + t, by linarith, ?_⟩
  intro z hz
  have hz0 : 0 < ‖z‖ := (inv_pos.mpr ha).trans hz.1
  have hlo : 1 - t < (1 + t)⁻¹ := by
    rw [← one_div, lt_div_iff₀ ha]
    nlinarith
  have hclose : |‖z‖ - 1| < δ := by
    rw [abs_lt]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  let w : ℂ := ‖z‖⁻¹ • z
  have hwn : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hz0.ne']
  have hzw : z = ‖z‖ • w := by
    rw [smul_smul, mul_inv_cancel₀ hz0.ne', one_smul]
  have hdiff : ‖z‖ • w - w = (‖z‖ - 1) • w := by rw [sub_smul, one_smul]
  have hd : dist z w = |‖z‖ - 1| := by
    calc
      dist z w = ‖‖z‖ • w - w‖ := by rw [← hzw, dist_eq_norm]
      _ = |‖z‖ - 1| := by rw [hdiff, norm_smul, hwn, mul_one, Real.norm_eq_abs]
  exact hsub (mem_thickening_iff.mpr ⟨w, mem_sphere_zero_iff_norm.mpr hwn, hd ▸ hclose⟩)

/-- Complex reciprocation on its actual punctured-plane domain. -/
def complexReciprocalChart : OpenPartialHomeomorph ℂ ℂ where
  toFun z := z⁻¹
  invFun z := z⁻¹
  source := {0}ᶜ
  target := {0}ᶜ
  map_source' := fun z hz => inv_ne_zero (by simpa using hz)
  map_target' := fun z hz => inv_ne_zero (by simpa using hz)
  left_inv' := fun _ _ => inv_inv _
  right_inv' := fun _ _ => inv_inv _
  continuousOn_toFun := continuousOn_inv₀
  continuousOn_invFun := continuousOn_inv₀
  open_source := isOpen_compl_singleton
  open_target := isOpen_compl_singleton

/-- Reciprocation is analytic on that actual open domain. -/
theorem complexReciprocalChart_analytic :
    AnalyticOnNhd ℂ complexReciprocalChart complexReciprocalChart.source := by
  intro z hz
  exact analyticAt_inv (show z ≠ 0 from hz)

/-- The symmetric annulus has the same membership after reciprocation. -/
theorem mem_symmetric_annulus_inv_iff {a : ℝ} (ha : 1 < a) (z : ℂ) :
    z⁻¹ ∈ LiZhongQC.annulus a⁻¹ a ↔ z ∈ LiZhongQC.annulus a⁻¹ a := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  change a⁻¹ < ‖z⁻¹‖ ∧ ‖z⁻¹‖ < a ↔ a⁻¹ < ‖z‖ ∧ ‖z‖ < a
  rw [norm_inv]
  by_cases hz : z = 0
  · subst z
    simp only [norm_zero, inv_zero]
  · have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [inv_lt_inv₀ ha0 hz0, inv_lt_comm₀ hz0 ha0]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₂, h₁⟩

end LowDimensionalTopology.Geometry.Surfaces
