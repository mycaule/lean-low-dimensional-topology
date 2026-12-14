/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalChamberSupports
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.AnnularSixFeetData

/-! True native Klein half-plane supports identify the original annular
chamber, prove its hyperbolic convexity, and place every original mirror
inside it. Actual endpoint normal-product inequalities retain that same
chamber whenever the first endpoint is off all three original mirrors. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set InnerProductGeometry
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- The signed normal support is a genuine affine half-plane in the
actual native Klein coordinate. -/
theorem HalfPlaneLine.normal_product_nonneg_iff_klein
    (L : HalfPlaneLine) (c : ℝ) (z : ℍ) :
    0 ≤ L.normalTimeAt z * c ↔
      inner ℝ (c • L.incenterNormal) (halfPlaneKleinCoordinate z) ≤ c * L.incenterOffset := by
  have he : L.normalTimeAt z * c = halfPlaneKleinHeight z *
      (c * L.incenterOffset - inner ℝ (c • L.incenterNormal) (halfPlaneKleinCoordinate z)) := by
    rw [L.normalTimeAt_eq_affine, hKleinAffine, real_inner_smul_left]
    ring
  rw [he, mul_nonneg_iff_of_pos_left (halfPlaneKleinHeight_pos z), sub_nonneg]

/-- Every actual native segment preserves its two endpoints' closed
support-side inequalities for a given genuine mirror. -/
theorem HalfPlaneLine.normal_product_nonneg_on_segment
    (L : HalfPlaneLine) (c : ℝ) (a b z : ℍ)
    (ha : 0 ≤ L.normalTimeAt a * c) (hb : 0 ≤ L.normalTimeAt b * c)
    (hz : z ∈ closedHSegment a b) : 0 ≤ L.normalTimeAt z * c := by
  apply (L.normal_product_nonneg_iff_klein c z).mpr
  have hconv : Convex ℝ {w : ℂ | inner ℝ (c • L.incenterNormal) w ≤ c * L.incenterOffset} :=
    convex_halfSpace_le (innerSL ℝ (c • L.incenterNormal)).toLinearMap.isLinear _
  apply hconv.segment_subset ((L.normal_product_nonneg_iff_klein c a).mp ha)
    ((L.normal_product_nonneg_iff_klein c b).mp hb)
  rw [← halfPlaneKlein_image_closedHSegment]
  exact mem_image_of_mem halfPlaneKleinCoordinate hz

theorem circle_normalTimeAt_nonneg_iff_norm_le (c r : ℝ) (hr : 0 < r) (z : ℍ) :
    0 ≤ (HalfPlaneLine.circle c r hr).normalTimeAt z ↔ ‖(z : ℂ) - (c : ℂ)‖ ≤ r := by
  constructor
  · intro h
    rw [circle_normalTimeAt_eq_norm, le_div_iff₀ (by positivity : 0 < 2 * r * z.im)] at h
    nlinarith [norm_nonneg ((z : ℂ) - (c : ℂ))]
  · exact circle_normalTimeAt_nonneg_of_norm_le c r hr z

theorem circle_normalTimeAt_nonpos_iff_le_norm (c r : ℝ) (hr : 0 < r) (z : ℍ) :
    (HalfPlaneLine.circle c r hr).normalTimeAt z ≤ 0 ↔ r ≤ ‖(z : ℂ) - (c : ℂ)‖ := by
  constructor
  · intro h
    rw [circle_normalTimeAt_eq_norm, div_le_iff₀ (by positivity : 0 < 2 * r * z.im)] at h
    nlinarith [norm_nonneg ((z : ℂ) - (c : ℂ))]
  · exact circle_normalTimeAt_nonpos_of_le_norm c r hr z

variable (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
  (hin : 1 + r < x) (hout : x + r < E)
local notation "S" => annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr

/-- The actual weak chamber is exactly the three prescribed closed mirror
sides. This uses the original numerical circles and their signed normals. -/
theorem annularClosedMirrorChamber_iff_normal_signs (z : ℍ) :
    z ∈ annularClosedMirrorChamber E r x ↔
      (S 0).normalTimeAt z ≤ 0 ∧ 0 ≤ (S 1).normalTimeAt z ∧ (S 2).normalTimeAt z ≤ 0 := by
  change (1 ≤ ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ ≤ E ∧ r ≤ ‖(z : ℂ) - (x : ℂ)‖) ↔
    (HalfPlaneLine.circle 0 1 zero_lt_one).normalTimeAt z ≤ 0 ∧
    0 ≤ (HalfPlaneLine.circle 0 E (zero_lt_one.trans hE)).normalTimeAt z ∧
    (HalfPlaneLine.circle x r hr).normalTimeAt z ≤ 0
  rw [circle_normalTimeAt_nonpos_iff_le_norm, circle_normalTimeAt_nonneg_iff_norm_le,
    circle_normalTimeAt_nonpos_iff_le_norm]
  simp only [Complex.ofReal_zero, sub_zero]

include hE hr in
/-- The actual chamber contains every genuine segment between its own
points, derived from the three true Klein support half-planes. -/
theorem annularClosedMirrorChamber_hConvex : HConvex (annularClosedMirrorChamber E r x) := by
  intro a ha b hb z hz
  rw [annularClosedMirrorChamber_iff_normal_signs E r x hE hr] at ha hb ⊢
  have h0 := (S 0).normal_product_nonneg_on_segment (-1) a b z (by nlinarith [ha.1])
    (by nlinarith [hb.1]) hz
  have h1 := (S 1).normal_product_nonneg_on_segment 1 a b z (by simpa only [mul_one] using ha.2.1)
    (by simpa only [mul_one] using hb.2.1) hz
  have h2 := (S 2).normal_product_nonneg_on_segment (-1) a b z (by nlinarith [ha.2.2])
    (by nlinarith [hb.2.2]) hz
  exact ⟨by nlinarith, by simpa only [mul_one] using h1, by nlinarith⟩

/-- If a point is strictly off all three mirrors in the actual chamber,
the three endpoint normal-product inequalities force the other point into
that same chamber. -/
theorem annularClosedMirrorChamber_mem_of_normal_products
    (u v : ℍ) (hu : u ∈ annularClosedMirrorChamber E r x)
    (hne : ∀ i : Fin 3, u ∉ (S i).carrier)
    (hprod : ∀ i : Fin 3, 0 ≤ (S i).normalTimeAt u * (S i).normalTimeAt v) :
    v ∈ annularClosedMirrorChamber E r x := by
  rw [annularClosedMirrorChamber_iff_normal_signs E r x hE hr] at hu ⊢
  have hn (i : Fin 3) : (S i).normalTimeAt u ≠ 0 :=
    fun he => hne i (((S i).normalTimeAt_eq_zero_iff u).mp he)
  have h0 : (S 0).normalTimeAt u < 0 := lt_of_le_of_ne hu.1 (hn 0)
  have h1 : 0 < (S 1).normalTimeAt u := lt_of_le_of_ne hu.2.1 (hn 1).symm
  have h2 : (S 2).normalTimeAt u < 0 := lt_of_le_of_ne hu.2.2 (hn 2)
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    exact (not_lt_of_ge (hprod 0)) (mul_neg_of_neg_of_pos h0 (lt_of_not_ge h))
  · by_contra h
    exact (not_lt_of_ge (hprod 1)) (mul_neg_of_pos_of_neg h1 (lt_of_not_ge h))
  · by_contra h
    exact (not_lt_of_ge (hprod 2)) (mul_neg_of_neg_of_pos h2 (lt_of_not_ge h))


include hin hout in
/-- Every point of each original mirror lies in the prescribed closed
chamber, by the original strict annular placement and the true norm triangle
inequalities. -/
theorem annularMirrors_carrier_subset_closedChamber (i : Fin 3) :
    (S i).carrier ⊆ annularClosedMirrorChamber E r x := by
  have hx : 0 < x := (add_pos zero_lt_one hr).trans hin
  have hnormx : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  intro z hz
  have hzx : ‖(z : ℂ)‖ ≤ ‖(z : ℂ) - (x : ℂ)‖ + x := by
    have h := norm_add_le ((z : ℂ) - (x : ℂ)) (x : ℂ)
    rwa [sub_add_cancel, hnormx] at h
  have hxz : x ≤ ‖(z : ℂ) - (x : ℂ)‖ + ‖(z : ℂ)‖ := by
    have h := norm_add_le ((x : ℂ) - (z : ℂ)) (z : ℂ)
    rwa [sub_add_cancel, hnormx, norm_sub_rev] at h
  fin_cases i
  · have hn : ‖(z : ℂ)‖ = 1 := by
      change ‖(z : ℂ) - (0 : ℂ)‖ = 1 at hz
      simpa only [sub_zero] using hz
    exact ⟨hn.ge, by linarith, by linarith⟩
  · have hn : ‖(z : ℂ)‖ = E := by
      change ‖(z : ℂ) - (0 : ℂ)‖ = E at hz
      simpa only [sub_zero] using hz
    exact ⟨by linarith, hn.le, by linarith⟩
  · have hn : ‖(z : ℂ) - (x : ℂ)‖ = r := hz
    exact ⟨by linarith, by linarith, hn.ge⟩

end LowDimensionalTopology.Geometry.Hyperbolic
