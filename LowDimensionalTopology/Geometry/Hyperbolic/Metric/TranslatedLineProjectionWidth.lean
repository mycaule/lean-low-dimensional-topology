module

public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.VerticalAxisProjection
public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.CommonOrthogonals

/-! A complete geodesic disjoint from a vertical axis and its own axial
translate has projection width at most that translation length. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic

private theorem circles_meet_of_squared_triangle
    (c d r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hlo : (r - s) ^ 2 < (d - c) ^ 2)
    (hhi : (d - c) ^ 2 < (r + s) ^ 2) :
    ∃ z : ℍ, z ∈ (HalfPlaneLine.circle c r hr).carrier ∧
      z ∈ (HalfPlaneLine.circle d s hs).carrier := by
  let D := d - c
  have hD : D ≠ 0 := by intro he; change (r - s) ^ 2 < D ^ 2 at hlo; rw [he] at hlo; nlinarith [sq_nonneg (r - s)]
  let x := c + (D ^ 2 + r ^ 2 - s ^ 2) / (2 * D)
  let Y := r ^ 2 - (x - c) ^ 2
  have hprod : 0 < ((r + s) ^ 2 - D ^ 2) * (D ^ 2 - (r - s) ^ 2) :=
    mul_pos (sub_pos.mpr hhi) (sub_pos.mpr hlo)
  have hYid : 4 * D ^ 2 * Y = ((r + s) ^ 2 - D ^ 2) * (D ^ 2 - (r - s) ^ 2) := by
    dsimp only [Y, x]
    field_simp
    ring
  have hY : 0 < Y := by nlinarith [sq_nonneg D]
  let z : ℍ := ⟨⟨x, Real.sqrt Y⟩, Real.sqrt_pos.mpr hY⟩
  have hxc : 2 * D * (x - c) = D ^ 2 + r ^ 2 - s ^ 2 := by
    dsimp only [x]
    field_simp
    ring
  refine ⟨z, norm_sub_real_eq_of_sq hr ?_, norm_sub_real_eq_of_sq hs ?_⟩
  · change (x - c) ^ 2 + Real.sqrt Y ^ 2 = r ^ 2
    rw [Real.sq_sqrt hY.le]
    dsimp only [Y]
    ring
  · change (x - d) ^ 2 + Real.sqrt Y ^ 2 = s ^ 2
    rw [Real.sq_sqrt hY.le]
    dsimp only [Y]
    have hdc : d = c + D := by dsimp only [D]; ring
    rw [hdc]
    nlinarith [hxc]

theorem verticalDilation_image_circle (k : ℝ) (hk : 0 < k)
    (c r : ℝ) (hr : 0 < r) :
    (verticalDilationSL k hk • · : ℍ → ℍ) '' (HalfPlaneLine.circle c r hr).carrier =
      (HalfPlaneLine.circle (k * c) (k * r) (mul_pos hk hr)).carrier := by
  have hmem (z : ℍ) : verticalDilationSL k hk • z ∈
      (HalfPlaneLine.circle (k * c) (k * r) (mul_pos hk hr)).carrier ↔
      z ∈ (HalfPlaneLine.circle c r hr).carrier := by
    change ‖(verticalDilationSL k hk • z : ℍ) - ((k * c : ℝ) : ℂ)‖ = k * r ↔ _
    rw [verticalDilationSL_coe]
    have he : (k : ℂ) * (z : ℂ) - ((k * c : ℝ) : ℂ) = (k : ℂ) * ((z : ℂ) - (c : ℂ)) := by
      push_cast
      ring
    rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
    exact ⟨mul_left_cancel₀ hk.ne', congrArg (k * ·)⟩
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (hmem w).mpr hw
  · intro hz
    refine ⟨(verticalDilationSL k hk)⁻¹ • z, ?_, smul_inv_smul _ _⟩
    apply (hmem _).mp
    simpa only [smul_inv_smul] using hz

private theorem disjoint_dilation_circle_endpoint_bound
    (c r : ℝ) (hr : 0 < r) (hcr : r ^ 2 < c ^ 2)
    (k : ℝ) (hk : 1 < k)
    (hdis : Disjoint (HalfPlaneLine.circle c r hr).carrier
      ((verticalDilationSL k (zero_lt_one.trans hk) • · : ℍ → ℍ) ''
        (HalfPlaneLine.circle c r hr).carrier)) :
    |c| + r ≤ k * (|c| - r) := by
  rw [verticalDilation_image_circle] at hdis
  by_contra h
  have hgap : (k - 1) * |c| < (k + 1) * r := by nlinarith [lt_of_not_ge h]
  have hlow : (r - k * r) ^ 2 < (k * c - c) ^ 2 := by
    have hp := mul_pos (sq_pos_of_pos (sub_pos.mpr hk)) (sub_pos.mpr hcr)
    nlinarith
  have hhigh : (k * c - c) ^ 2 < (r + k * r) ^ 2 := by
    have hs := (sq_lt_sq₀ (mul_nonneg (sub_pos.mpr hk).le (abs_nonneg c))
      (mul_nonneg (by linarith) hr.le)).mpr hgap
    nlinarith [sq_abs c]
  obtain ⟨z, hz, hz'⟩ := circles_meet_of_squared_triangle c (k * c) r (k * r)
    hr (mul_pos (zero_lt_one.trans hk) hr) hlow hhigh
  exact disjoint_left.mp hdis hz hz'

theorem HalfPlaneLine.verticalAxisProjectionCoordinate_diameter_le
    (B : HalfPlaneLine) (hB : (HalfPlaneLine.vertical 0).HDisjoint B)
    (ell : ℝ) (hell : 0 < ell)
    (hdis : Disjoint B.carrier
      ((verticalDilationSL (Real.exp ell) (Real.exp_pos _) • · : ℍ → ℍ) '' B.carrier))
    (z w : ℍ) (hz : z ∈ B.carrier) (hw : w ∈ B.carrier) :
    dist (verticalAxisProjectionCoordinate z) (verticalAxisProjectionCoordinate w) ≤ ell := by
  obtain ⟨c, r, hr, rfl, hcr⟩ := vertical_hDisjoint_circle_data B hB
  have ha : 0 < |c| - r := by nlinarith [sq_abs c, abs_nonneg c]
  have hend := disjoint_dilation_circle_endpoint_bound c r hr hcr
    (Real.exp ell) (Real.one_lt_exp_iff.mpr hell) hdis
  have hnorm (u : ℍ) (hu : u ∈ (HalfPlaneLine.circle c r hr).carrier) :
      |c| - r ≤ ‖(u : ℂ)‖ ∧ ‖(u : ℂ)‖ ≤ |c| + r := by
    have h₁ := norm_sub_norm_le (c : ℂ) (u : ℂ)
    have h₂ := norm_add_le ((u : ℂ) - (c : ℂ)) (c : ℂ)
    rw [norm_sub_rev, hu, Complex.norm_real, Real.norm_eq_abs] at h₁
    rw [sub_add_cancel, hu, Complex.norm_real, Real.norm_eq_abs] at h₂
    exact ⟨by linarith, by linarith⟩
  have hzN := hnorm z hz
  have hwN := hnorm w hw
  have hlog (u v : ℍ) (hu : ‖(u : ℂ)‖ ≤ |c| + r)
      (hv : |c| - r ≤ ‖(v : ℂ)‖) :
      verticalAxisProjectionCoordinate u - verticalAxisProjectionCoordinate v ≤ ell := by
    have hmul : ‖(u : ℂ)‖ ≤ Real.exp ell * ‖(v : ℂ)‖ :=
      hu.trans (hend.trans (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le))
    have hh := Real.log_le_log (norm_coe_halfPlane_pos u) hmul
    rw [Real.log_mul (Real.exp_ne_zero _) (norm_coe_halfPlane_pos v).ne', Real.log_exp] at hh
    exact sub_le_iff_le_add.mpr (by simpa only [verticalAxisProjectionCoordinate, add_comm] using hh)
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hlog z w hzN.2 hwN.1, hlog w z hwN.2 hzN.1]

end LowDimensionalTopology.Geometry.Hyperbolic
