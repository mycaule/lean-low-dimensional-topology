/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Topology.PairOfPantsModel
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Arbitrarily small one-sided connected neighbourhoods at the original pants boundary

A genuine affine normalization and Mathlib's complex polar-coordinate chart
produce arbitrarily small ambient neighbourhoods at a positive-radius circle.
Their strict inner and outer sides are actual continuous images of convex
radial half-balls. At each of the three original pants circles the other two
strict inequalities persist locally, so this gives the exact one-sided
preconnected-neighbourhood condition for the unchanged open planar pants.

The reused polar-coordinate proof is Mathlib's
`Mathlib.Analysis.SpecialFunctions.PolarCoord` by Sébastien Gouëzel, under
Mathlib's Apache 2.0 license; no external source is copied or dependency added.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
namespace LowDimensionalTopology.Geometry.Surfaces

/-- At every point of a genuine positive-radius round circle there are
arbitrarily small ambient neighbourhoods whose strict inner and outer sides
are both preconnected. No local-side certificate is an input. -/
theorem roundCircle_exists_small_two_sided_preconnected
    (c x : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hxρ : ‖x - c‖ = ρ)
    (O : Set ℂ) (hO : O ∈ 𝓝 x) :
    ∃ W : Set ℂ, W ∈ 𝓝 x ∧ W ⊆ O ∧
      IsPreconnected (W ∩ {z | ‖z - c‖ < ρ}) ∧
      IsPreconnected (W ∩ {z | ρ < ‖z - c‖}) := by
  have hxc : x - c ≠ 0 := norm_ne_zero_iff.mp (by rw [hxρ]; exact hρ.ne')
  let H : ℂ ≃ₜ ℂ := (Homeomorph.addRight (-c)).trans
    (Homeomorph.mulRight₀ (x - c)⁻¹ (inv_ne_zero hxc))
  have hHx : H x = 1 := by
    change (x + -c) * (x - c)⁻¹ = 1
    simpa only [sub_eq_add_neg] using mul_inv_cancel₀ hxc
  let f : OpenPartialHomeomorph ℂ (ℝ × ℝ) := H.transOpenPartialHomeomorph Complex.polarCoord
  have hx : x ∈ f.source := by
    change H x ∈ Complex.polarCoord.source
    rw [hHx, Complex.polarCoord_source]
    change (0 : ℝ) < (1 : ℂ).re ∨ (1 : ℂ).im ≠ 0
    norm_num
  have hnorm (z : ℂ) : (f z).1 = ‖z - c‖ / ρ := by
    change (Complex.polarCoord (H z)).1 = _
    rw [Complex.polarCoord_apply]
    change ‖(z + -c) * (x - c)⁻¹‖ = _
    rw [norm_mul, norm_inv, hxρ]
    rfl
  have hT : O ∩ f.source ∈ 𝓝 x := inter_mem hO (f.open_source.mem_nhds hx)
  have himage : f '' (O ∩ f.source) ∩ f.target ∈ 𝓝 (f x) :=
    inter_mem (f.image_mem_nhds hx hT) (f.open_target.mem_nhds (f.map_source hx))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp himage
  let B : Set (ℝ × ℝ) := ball (f x) δ
  let W : Set ℂ := f.symm '' B
  have hBtarget : B ⊆ f.target := fun _ hw => (hball hw).2
  have hW : W ∈ 𝓝 x := by
    have hh := f.symm.image_mem_nhds (f.map_source hx) (ball_mem_nhds (f x) hδ)
    rwa [f.left_inv hx] at hh
  have hWO : W ⊆ O := by
    rintro z ⟨w, hw, rfl⟩
    obtain ⟨v, hv, hev⟩ := (hball hw).1
    rw [← hev, f.left_inv hv.2]
    exact hv.1
  have hfirst (w : ℝ × ℝ) (hw : w ∈ B) : w.1 = ‖f.symm w - c‖ / ρ := by
    rw [← hnorm, f.right_inv (hBtarget hw)]
  have hlt (w : ℝ × ℝ) (hw : w ∈ B) : ‖f.symm w - c‖ < ρ ↔ w.1 < 1 := by
    rw [hfirst w hw]
    exact (div_lt_one hρ).symm
  have hgt (w : ℝ × ℝ) (hw : w ∈ B) : ρ < ‖f.symm w - c‖ ↔ 1 < w.1 := by
    rw [hfirst w hw]
    exact (one_lt_div hρ).symm
  have himage_lt : f.symm '' (B ∩ (Iio (1 : ℝ) ×ˢ (univ : Set ℝ))) =
      W ∩ {z | ‖z - c‖ < ρ} := by
    ext z
    constructor
    · rintro ⟨w, ⟨hw, hs⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, (hlt w hw).mpr hs.1⟩
    · rintro ⟨⟨w, hw, rfl⟩, hs⟩
      exact ⟨w, ⟨hw, (hlt w hw).mp hs, mem_univ _⟩, rfl⟩
  have himage_gt : f.symm '' (B ∩ (Ioi (1 : ℝ) ×ˢ (univ : Set ℝ))) =
      W ∩ {z | ρ < ‖z - c‖} := by
    ext z
    constructor
    · rintro ⟨w, ⟨hw, hs⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, (hgt w hw).mpr hs.1⟩
    · rintro ⟨⟨w, hw, rfl⟩, hs⟩
      exact ⟨w, ⟨hw, (hgt w hw).mp hs, mem_univ _⟩, rfl⟩
  refine ⟨W, hW, hWO, ?_, ?_⟩
  · rw [← himage_lt]
    exact ((convex_ball (f x) δ).inter ((convex_Iio (𝕜 := ℝ) 1).prod convex_univ)).isPreconnected.image
      f.symm (f.symm.continuousOn.mono (fun _ hw => hBtarget hw.1))
  · rw [← himage_gt]
    exact ((convex_ball (f x) δ).inter ((convex_Ioi (𝕜 := ℝ) 1).prod convex_univ)).isPreconnected.image
      f.symm (f.symm.continuousOn.mono (fun _ hw => hBtarget hw.1))


/-- At every actual point of the planar pants frontier, every ambient
neighbourhood contains a neighbourhood whose intersection with the same
original open pants is preconnected. Only the true circle frontier is used. -/
theorem pantsPlanarRegion_frontier_small_preconnected
    (x : ℂ) (hx : x ∈ frontier pantsPlanarRegion)
    (O : Set ℂ) (hO : O ∈ 𝓝 x) :
    ∃ W : Set ℂ, W ∈ 𝓝 x ∧ W ⊆ O ∧ IsPreconnected (W ∩ pantsPlanarRegion) := by
  rw [frontier_pantsPlanarRegion] at hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨h₀, h₁, h₂⟩ := pantsModel_norm_separation x
  have hp : Continuous (fun w : ℂ => ‖w + 1‖) := by fun_prop
  have hm : Continuous (fun w : ℂ => ‖w - 1‖) := by fun_prop
  fin_cases i
  · have hx' : ‖x‖ = 2 := by simpa [pantsModelBoundaryCircle] using hi
    let U : Set ℂ := {w | (1 : ℝ) / 2 < ‖w + 1‖ ∧ (1 : ℝ) / 2 < ‖w - 1‖}
    have hU : IsOpen U :=
      (isOpen_lt continuous_const hp).inter (isOpen_lt continuous_const hm)
    have hxU : x ∈ U := ⟨by linarith, by linarith⟩
    obtain ⟨W, hW, hWU, hinner, _⟩ := roundCircle_exists_small_two_sided_preconnected
      0 x 2 (by norm_num) (by simpa only [sub_zero] using hx')
      (O ∩ U) (inter_mem hO (hU.mem_nhds hxU))
    refine ⟨W, hW, hWU.trans inter_subset_left, ?_⟩
    have heq : W ∩ pantsPlanarRegion = W ∩ {w | ‖w - (0 : ℂ)‖ < 2} := by
      ext w
      constructor
      · exact fun hw => ⟨hw.1, by simpa only [mem_ofPred_eq, sub_zero] using hw.2.1⟩
      · intro hw
        exact ⟨hw.1, by simpa only [mem_ofPred_eq, sub_zero] using hw.2, (hWU hw.1).2⟩
    rw [heq]
    exact hinner
  · have hx' : ‖x + 1‖ = (1 : ℝ) / 2 := by simpa [pantsModelBoundaryCircle] using hi
    let U : Set ℂ := {w | ‖w‖ < 2 ∧ (1 : ℝ) / 2 < ‖w - 1‖}
    have hU : IsOpen U :=
      (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const hm)
    have hxU : x ∈ U := ⟨by linarith, by linarith⟩
    obtain ⟨W, hW, hWU, _, houter⟩ := roundCircle_exists_small_two_sided_preconnected
      (-1) x ((1 : ℝ) / 2) (by norm_num) (by simpa only [sub_neg_eq_add] using hx')
      (O ∩ U) (inter_mem hO (hU.mem_nhds hxU))
    refine ⟨W, hW, hWU.trans inter_subset_left, ?_⟩
    have heq : W ∩ pantsPlanarRegion = W ∩ {w | (1 : ℝ) / 2 < ‖w - (-1 : ℂ)‖} := by
      ext w
      constructor
      · exact fun hw => ⟨hw.1, by simpa only [mem_ofPred_eq, sub_neg_eq_add] using hw.2.2.1⟩
      · intro hw
        exact ⟨hw.1, (hWU hw.1).2.1, by simpa only [mem_ofPred_eq, sub_neg_eq_add] using hw.2, (hWU hw.1).2.2⟩
    rw [heq]
    exact houter
  · have hx' : ‖x - 1‖ = (1 : ℝ) / 2 := by simpa [pantsModelBoundaryCircle] using hi
    let U : Set ℂ := {w | ‖w‖ < 2 ∧ (1 : ℝ) / 2 < ‖w + 1‖}
    have hU : IsOpen U :=
      (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const hp)
    have hxU : x ∈ U := ⟨by linarith, by linarith⟩
    obtain ⟨W, hW, hWU, _, houter⟩ := roundCircle_exists_small_two_sided_preconnected
      1 x ((1 : ℝ) / 2) (by norm_num) hx'
      (O ∩ U) (inter_mem hO (hU.mem_nhds hxU))
    refine ⟨W, hW, hWU.trans inter_subset_left, ?_⟩
    have heq : W ∩ pantsPlanarRegion = W ∩ {w | (1 : ℝ) / 2 < ‖w - (1 : ℂ)‖} := by
      ext w
      constructor
      · exact fun hw => ⟨hw.1, hw.2.2.2⟩
      · exact fun hw => ⟨hw.1, (hWU hw.1).2.1, (hWU hw.1).2.2, hw.2⟩
    rw [heq]
    exact houter

end LowDimensionalTopology.Geometry.Surfaces
