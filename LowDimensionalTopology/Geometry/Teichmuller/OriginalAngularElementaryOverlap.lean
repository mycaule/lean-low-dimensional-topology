/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCompactExteriorAnalytic

/-! Outside the proved compact angular support, the literal elementary
map has an actual real-SL germ: identity on the right and the full positive
radial dilation on the left. These are actual overlap maps for the raw atlas. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- The SAME elementary angular map is exactly the actual full dilation
on the left outside its compact support. -/
theorem elementaryMap_eq_full_dilation_off_left_support
    (s : ℝ) (hs : 0 < s) (t : ℝ) (z : ℍ)
    (hz : z ∉ closedCanonicalSlopeBand s) (hneg : z.re ≤ 0) :
    elementaryMap (canonicalBandWidth s hs) t z = verticalDilationSL (Real.exp (-t)) (Real.exp_pos _) • z := by
  let θ := canonicalBandWidth s hs
  let a : {r : ℝ // 0 < r} := ⟨Real.exp t, Real.exp_pos _⟩
  let b : {r : ℝ // 0 < r} := ⟨Real.exp (-t), Real.exp_pos _⟩
  have hscale (u : ℝ) (w : ℍ) : verticalDilationSL (Real.exp u) (Real.exp_pos _) • w =
      (⟨Real.exp u, Real.exp_pos _⟩ : {r : ℝ // 0 < r}) • w := by
    apply UpperHalfPlane.ext
    rw [verticalDilationSL_coe, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
  have hfix := bookAngularHalfCollarCorrection_eq_self_off_support s hs (-t) 0 z hneg hz
  simp only [bookAngularHalfCollarCorrection, ite_true, leftAngularHalfCollarCorrection,
    Homeomorph.trans_apply, Homeomorph.smul_apply, elementaryAngularHomeomorph, neg_neg] at hfix
  change elementaryMap θ t (verticalDilationSL (Real.exp t) (Real.exp_pos _) • z) = z at hfix
  rw [hscale, elementaryMap_pos_real_smul] at hfix
  have hab : a * b = 1 := by
    apply Subtype.ext
    change Real.exp t * Real.exp (-t) = 1
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have he : elementaryMap θ t z = b • z := by
    apply (UpperHalfPlane.isometry_pos_mul a).injective
    change a • elementaryMap θ t z = a • (b • z)
    rw [← mul_smul, hab, one_smul]
    exact hfix
  exact he.trans (hscale (-t) z).symm

set_option backward.isDefEq.respectTransparency false in
/-- The actual elementary map is exactly the identity on the other
physical side outside its same compact support. -/
theorem elementaryMap_eq_self_off_right_support
    (s : ℝ) (hs : 0 < s) (t : ℝ) (z : ℍ)
    (hz : z ∉ closedCanonicalSlopeBand s) (hpos : 0 ≤ z.re) :
    elementaryMap (canonicalBandWidth s hs) t z = z := by
  have hfix := bookAngularHalfCollarCorrection_eq_self_off_support s hs (-t) 1 z hpos hz
  have he : bookAngularHalfCollarCorrection (canonicalBandWidth s hs) (-t) 0 1 =
      elementaryAngularHomeomorph (canonicalBandWidth s hs) t := by
    unfold bookAngularHalfCollarCorrection
    rw [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
    unfold rightAngularHalfCollarCorrection
    rw [neg_neg]
  rw [he] at hfix
  exact hfix

set_option backward.isDefEq.respectTransparency false in
/-- Every point off the actual closed support has a genuine real-SL
neighborhood germ of the original elementary angular map. -/
theorem elementaryMap_exists_realSL_germ_off_support
    (s : ℝ) (hs : 0 < s) (t : ℝ) (z : ℍ) (hz : z ∉ closedCanonicalSlopeBand s) :
    ∃ A : Deck, elementaryMap (canonicalBandWidth s hs) t =ᶠ[𝓝 z] (A • · : ℍ → ℍ) := by
  have hnonzero : z.re ≠ 0 := by
    intro he
    apply hz
    change |Real.sinh s * z.re| ≤ z.im / 2
    rw [he, mul_zero, abs_zero]
    exact (div_pos z.im_pos (by norm_num)).le
  rcases lt_or_gt_of_ne hnonzero with hn | hp
  · refine ⟨verticalDilationSL (Real.exp (-t)) (Real.exp_pos _), ?_⟩
    have ho : IsOpen ((closedCanonicalSlopeBand s)ᶜ ∩ {w : ℍ | w.re < 0}) :=
      (closedCanonicalSlopeBand_isClosed s).isOpen_compl.inter
        (isOpen_lt UpperHalfPlane.continuous_re continuous_const)
    filter_upwards [ho.mem_nhds ⟨hz, hn⟩] with w hw
    exact elementaryMap_eq_full_dilation_off_left_support s hs t w hw.1 hw.2.le
  · refine ⟨1, ?_⟩
    have ho : IsOpen ((closedCanonicalSlopeBand s)ᶜ ∩ {w : ℍ | 0 < w.re}) :=
      (closedCanonicalSlopeBand_isClosed s).isOpen_compl.inter
        (isOpen_lt continuous_const UpperHalfPlane.continuous_re)
    filter_upwards [ho.mem_nhds ⟨hz, hp⟩] with w hw
    simpa only [one_smul] using elementaryMap_eq_self_off_right_support s hs t w hw.1 hw.2.le

set_option backward.isDefEq.respectTransparency false in
/-- The smaller compact-support band is preserved by every actual
elementary angular map, not just by its nonzero coefficient. -/
theorem elementaryMap_mem_closedCanonicalSlopeBand_iff
    (s : ℝ) (hs : 0 < s) (t : ℝ) (z : ℍ) :
    elementaryMap (canonicalBandWidth s hs) t z ∈ closedCanonicalSlopeBand s ↔ z ∈ closedCanonicalSlopeBand s := by
  obtain ⟨a, ha⟩ := elementaryMap_exists_positive_radial_factor (canonicalBandWidth s hs) t z
  rw [ha]
  exact positive_radial_mem_slopeBand_iff s a z

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
