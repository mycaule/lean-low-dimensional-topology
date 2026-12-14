module

public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalNielsenClips
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularMirrorCapGeometry
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularDirichletContainment

/-! Original mirror support sides of the actual closed annular chamber,
and its doubled cover of the existing four-cap complement. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian LowDimensionalTopology.Geometry.Polygon

theorem circle_normalTimeAt_eq_norm (c r : ℝ) (hr : 0 < r) (z : ℍ) :
    (HalfPlaneLine.circle c r hr).normalTimeAt z =
      (r ^ 2 - ‖(z : ℂ) - (c : ℂ)‖ ^ 2) / (2 * r * z.im) := by
  have hs : ‖(z : ℂ) - (c : ℂ)‖ ^ 2 = (z.re - c) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im]
    ring
  rw [HalfPlaneLine.normalTimeAt_circle, hs]
  ring

theorem circle_normalTimeAt_nonneg_of_norm_le (c r : ℝ) (hr : 0 < r)
    (z : ℍ) (hz : ‖(z : ℂ) - (c : ℂ)‖ ≤ r) :
    0 ≤ (HalfPlaneLine.circle c r hr).normalTimeAt z := by
  rw [circle_normalTimeAt_eq_norm]
  apply div_nonneg _ (by positivity)
  nlinarith [norm_nonneg ((z : ℂ) - (c : ℂ))]

theorem circle_normalTimeAt_nonpos_of_le_norm (c r : ℝ) (hr : 0 < r)
    (z : ℍ) (hz : r ≤ ‖(z : ℂ) - (c : ℂ)‖) :
    (HalfPlaneLine.circle c r hr).normalTimeAt z ≤ 0 := by
  rw [circle_normalTimeAt_eq_norm]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  nlinarith

theorem circle_normalTimeAt_pos_of_norm_lt (c r : ℝ) (hr : 0 < r)
    (z : ℍ) (hz : ‖(z : ℂ) - (c : ℂ)‖ < r) :
    0 < (HalfPlaneLine.circle c r hr).normalTimeAt z := by
  rw [circle_normalTimeAt_eq_norm]
  apply div_pos _ (by positivity)
  nlinarith [norm_nonneg ((z : ℂ) - (c : ℂ))]

theorem circle_normalTimeAt_neg_of_lt_norm (c r : ℝ) (hr : 0 < r)
    (z : ℍ) (hz : r < ‖(z : ℂ) - (c : ℂ)‖) :
    (HalfPlaneLine.circle c r hr).normalTimeAt z < 0 := by
  rw [circle_normalTimeAt_eq_norm]
  apply div_neg_of_neg_of_pos _ (by positivity)
  nlinarith

/-- The same literal weak chamber, including all three mirrors. -/
def annularClosedMirrorChamber (E r x : ℝ) : Set ℍ :=
  {z : ℍ | 1 ≤ ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ ≤ E ∧ r ≤ ‖(z : ℂ) - (x : ℂ)‖}

/-- Every point in the actual chamber lies on the same indicated support
side as the opposite vertex of each of its three original mirror edges. -/
theorem annularSixFeet_chamber_odd_side_normal_nonneg
    (E r x : ℝ) (hE : 1 < E) (hr : 0 < r) (hin : 1 + r < x) (hout : x + r < E)
    (K12 K23 K31 : HalfPlaneLine) (p12 p21 p23 p32 p31 p13 : ℍ)
    (h21 : (annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr 1).OrthogonalAt K12 p21)
    (h32 : (annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr 2).OrthogonalAt K23 p32)
    (h13 : (annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr 0).OrthogonalAt K31 p13)
    (Q : RightHexagon) (hvertex : Q.vertex = ![p12, p21, p23, p32, p31, p13])
    (hside : Q.side = ![K12,
      annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr 1, K23,
      annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr 2, K31,
      annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr 0])
    (i : Fin 6) (hi : i = 1 ∨ i = 3 ∨ i = 5) (z : ℍ)
    (hz : z ∈ annularClosedMirrorChamber E r x) :
    0 ≤ (Q.side i).normalTimeAt z * (Q.side i).normalTimeAt (Q.vertex (i + 2)) := by
  let S := annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr
  have hx : 0 ≤ x := by linarith
  have hn32 : ‖(p32 : ℂ) - (x : ℂ)‖ = r := h32.1
  have hn13 : ‖(p13 : ℂ)‖ = 1 := by
    have hh := h13.1
    change ‖(p13 : ℂ) - (0 : ℂ)‖ = 1 at hh
    simpa only [sub_zero] using hh
  have hn21 : ‖(p21 : ℂ)‖ = E := by
    have hh := h21.1
    change ‖(p21 : ℂ) - (0 : ℂ)‖ = E at hh
    simpa only [sub_zero] using hh
  have h32lt : ‖(p32 : ℂ)‖ < E := by
    have ht := norm_add_le ((p32 : ℂ) - (x : ℂ)) (x : ℂ)
    rw [sub_add_cancel, hn32, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx] at ht
    linarith
  have h13gt : r < ‖(p13 : ℂ) - (x : ℂ)‖ := by
    have ht := norm_add_le ((x : ℂ) - (p13 : ℂ)) (p13 : ℂ)
    rw [sub_add_cancel, norm_sub_rev, hn13, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hx] at ht
    linarith
  rcases hi with rfl | rfl | rfl
  · rw [hside, hvertex]
    change 0 ≤ (S 1).normalTimeAt z * (S 1).normalTimeAt p32
    apply mul_nonneg
    · exact circle_normalTimeAt_nonneg_of_norm_le 0 E (zero_lt_one.trans hE) z
        (by simpa only [Complex.ofReal_zero, sub_zero] using hz.2.1)
    · exact (circle_normalTimeAt_pos_of_norm_lt 0 E (zero_lt_one.trans hE) p32
        (by simpa only [Complex.ofReal_zero, sub_zero] using h32lt)).le
  · rw [hside, hvertex]
    change 0 ≤ (S 2).normalTimeAt z * (S 2).normalTimeAt p13
    exact mul_nonneg_of_nonpos_of_nonpos
      (circle_normalTimeAt_nonpos_of_le_norm x r hr z hz.2.2)
      (circle_normalTimeAt_neg_of_lt_norm x r hr p13 h13gt).le
  · rw [hside, hvertex]
    change 0 ≤ (S 0).normalTimeAt z * (S 0).normalTimeAt p21
    exact mul_nonneg_of_nonpos_of_nonpos
      (circle_normalTimeAt_nonpos_of_le_norm 0 1 zero_lt_one z
        (by simpa only [Complex.ofReal_zero, sub_zero] using hz.1))
      (circle_normalTimeAt_neg_of_lt_norm 0 1 zero_lt_one p21
        (by simpa only [Complex.ofReal_zero, sub_zero, hn21] using hE)).le

/-- The existing complement of four open bad caps is contained in the
same closed chamber and its actual unit-mirror image. -/
theorem annular_four_bad_cap_complement_subset_doubleChamber (E r x : ℝ) :
    let σ := (HalfPlaneLine.circle 0 1 zero_lt_one).reflection
    let AO := {z : ℍ | E < ‖(z : ℂ)‖}
    let AB := {z : ℍ | ‖(z : ℂ) - (x : ℂ)‖ < r}
    (AO ∪ AB ∪ σ '' AO ∪ σ '' AB)ᶜ ⊆
      annularClosedMirrorChamber E r x ∪ σ '' annularClosedMirrorChamber E r x := by
  let σ := (HalfPlaneLine.circle 0 1 zero_lt_one).reflection
  let AO := {z : ℍ | E < ‖(z : ℂ)‖}
  let AB := {z : ℍ | ‖(z : ℂ) - (x : ℂ)‖ < r}
  change (AO ∪ AB ∪ σ '' AO ∪ σ '' AB)ᶜ ⊆
    annularClosedMirrorChamber E r x ∪ σ '' annularClosedMirrorChamber E r x
  intro z hz
  have hE : ‖(z : ℂ)‖ ≤ E := not_lt.mp (fun h => hz (Or.inl (Or.inl (Or.inl h))))
  have hr : r ≤ ‖(z : ℂ) - (x : ℂ)‖ := not_lt.mp (fun h => hz (Or.inl (Or.inl (Or.inr h))))
  by_cases hunit : 1 ≤ ‖(z : ℂ)‖
  · exact Or.inl ⟨hunit, hE, hr⟩
  · right
    have hsq (u : ℍ) : σ (σ u) = u :=
      (HalfPlaneLine.circle 0 1 zero_lt_one).reflection_involutive u
    have hzpos : 0 < ‖(z : ℂ)‖ := by
      apply norm_pos_iff.mpr
      intro he
      exact z.im_ne_zero (by simpa using congrArg Complex.im he)
    have hrad : 1 ≤ ‖(σ z : ℂ)‖ := by
      rw [unitCircle_reflection_norm]
      have hh : (1 : ℝ)⁻¹ ≤ ‖(z : ℂ)‖⁻¹ :=
        (inv_le_inv₀ zero_lt_one hzpos).mpr (not_le.mp hunit).le
      simpa only [inv_one] using hh
    have hσE : ‖(σ z : ℂ)‖ ≤ E := by
      apply not_lt.mp
      intro h
      exact hz (Or.inl (Or.inr ⟨σ z, h, hsq z⟩))
    have hσr : r ≤ ‖(σ z : ℂ) - (x : ℂ)‖ := by
      apply not_lt.mp
      intro h
      exact hz (Or.inr ⟨σ z, h, hsq z⟩)
    exact ⟨σ z, ⟨hrad, hσE, hσr⟩, hsq z⟩

end LowDimensionalTopology.Geometry.Hyperbolic
