/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.SignedSeamClocks

/-! Actual common-perpendicular feet give consistently oriented signed clocks
on the original complete lines, with their exact two-point distance formula. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped UpperHalfPlane MatrixGroups
namespace LowDimensionalTopology.Geometry.Hyperbolic

private theorem orthogonal_vertical_circle (L : HalfPlaneLine) (p : ℍ)
    (hp : L.OrthogonalAt (HalfPlaneLine.vertical 0) p) :
    L = HalfPlaneLine.circle 0 p.im p.im_pos := by
  have hc := (L.orthogonalAt_iff_coefficients (HalfPlaneLine.vertical 0) p hp.1 hp.2.1).mp hp
  cases L with
  | vertical a => exact False.elim hc
  | circle c r hr =>
      change c = 0 at hc
      have hre : p.re = 0 := hp.2.1
      have hrad := norm_sub_real_eq_radius_sq hp.1
      have hrp : r = p.im := by rw [hc, hre] at hrad; nlinarith [p.im_pos]
      subst c
      subst r
      rfl

/-- Normalize the actual perpendicular, use the same concentric-circle clock
on its two cuffs, and pull everything back through that genuine isometry.
The signed parameters range over all real numbers. -/
theorem exists_commonPerpendicular_signed_clocks
    (L M K : HalfPlaneLine) (p q : ℍ)
    (hp : L.OrthogonalAt K p) (hq : M.OrthogonalAt K q) :
    ∃ α β : ℝ → ℍ, IsHGeodesicParam α ∧ IsHGeodesicParam β ∧
      range α = L.carrier ∧ range β = M.carrier ∧ α 0 = p ∧ β 0 = q ∧
      ∀ x y : ℝ, Real.cosh (dist (α x) (β y)) = Real.cosh (x - y) +
        (Real.cosh (dist p q) - 1) * Real.cosh x * Real.cosh y := by
  obtain ⟨g, _, hKi⟩ := K.exists_mobius_map (HalfPlaneLine.vertical 0)
  obtain ⟨L', hL⟩ := realGL_image_hLine g L
  obtain ⟨M', hM⟩ := realGL_image_hLine g M
  have hp' : L'.OrthogonalAt (HalfPlaneLine.vertical 0) (g • p) :=
    L.orthogonalAt_isometry_image K L' (HalfPlaneLine.vertical 0) (g • ·) (realGL_isometry g) hL hKi hp
  have hq' : M'.OrthogonalAt (HalfPlaneLine.vertical 0) (g • q) :=
    M.orthogonalAt_isometry_image K M' (HalfPlaneLine.vertical 0) (g • ·) (realGL_isometry g) hM hKi hq
  have hLc := orthogonal_vertical_circle L' (g • p) hp'
  have hMc := orthogonal_vertical_circle M' (g • q) hq'
  let α : ℝ → ℍ := fun x => g⁻¹ • semicircleSeamClock (g • p).im (g • p).im_pos x
  let β : ℝ → ℍ := fun y => g⁻¹ • semicircleSeamClock (g • q).im (g • q).im_pos y
  have hαrange : range α = L.carrier := by
    change range ((g⁻¹ • · : ℍ → ℍ) ∘ semicircleSeamClock (g • p).im (g • p).im_pos) = _
    rw [range_comp, semicircleSeamClock_range, ← hLc]
    exact realGL_inverse_image_eq g hL
  have hβrange : range β = M.carrier := by
    change range ((g⁻¹ • · : ℍ → ℍ) ∘ semicircleSeamClock (g • q).im (g • q).im_pos) = _
    rw [range_comp, semicircleSeamClock_range, ← hMc]
    exact realGL_inverse_image_eq g hM
  have hαzero : α 0 = p := by
    have he : semicircleSeamClock (g • p).im (g • p).im_pos 0 = g • p := by
      rw [semicircleSeamClock_zero]
      apply UpperHalfPlane.ext_re_im
      · exact hp'.2.1.symm
      · rfl
    change g⁻¹ • _ = p
    rw [he, inv_smul_smul]
  have hβzero : β 0 = q := by
    have he : semicircleSeamClock (g • q).im (g • q).im_pos 0 = g • q := by
      rw [semicircleSeamClock_zero]
      apply UpperHalfPlane.ext_re_im
      · exact hq'.2.1.symm
      · rfl
    change g⁻¹ • _ = q
    rw [he, inv_smul_smul]
  have hd (x y : ℝ) : dist (α x) (β y) =
      dist (semicircleSeamClock (g • p).im (g • p).im_pos x)
        (semicircleSeamClock (g • q).im (g • q).im_pos y) := (realGL_isometry g⁻¹).dist_eq _ _
  refine ⟨α, β,
    ⟨(realGL_isometry g⁻¹).comp (semicircleSeamClock_isometry _ _), hαrange.symm ▸ L.isHLine⟩,
    ⟨(realGL_isometry g⁻¹).comp (semicircleSeamClock_isometry _ _), hβrange.symm ▸ M.isHLine⟩,
    hαrange, hβrange, hαzero, hβzero, ?_⟩
  intro x y
  have he := cosh_dist_semicircleSeamClocks (g • p).im (g • q).im (g • p).im_pos (g • q).im_pos x y
  rw [← hd x y, ← hd 0 0, hαzero, hβzero] at he
  exact he

end LowDimensionalTopology.Geometry.Hyperbolic
