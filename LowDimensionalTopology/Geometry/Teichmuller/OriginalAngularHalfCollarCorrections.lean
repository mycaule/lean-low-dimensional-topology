/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCollarUntwisting

/-! The two actual elementary inverse corrections used on the two sides
of a cut cuff. The right correction is the identity outside the right half
of the angular band, and the left correction is the identity outside its
left half. Their full axis clocks are respectively `r + t/2` and `r - t/2`.
These are genuine maps with the original book's negative shear sign. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Hyperbolic Fuchsian
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)

/-- The actual elementary angular homeomorphism, whose inverse uses `-t`. -/
def elementaryAngularHomeomorph (θ : Width) (t : ℝ) : ℍ ≃ₜ ℍ where
  toFun := elementaryMap θ t
  invFun := elementaryMap θ (-t)
  left_inv := (elementaryMap_inverse_continuous θ t).2.1
  right_inv := (elementaryMap_inverse_continuous θ t).2.2.1
  continuous_toFun := (elementaryMap_inverse_continuous θ t).1
  continuous_invFun := (elementaryMap_inverse_continuous θ (-t)).1

/-- The correction on the actual right side of the positively oriented axis. -/
def rightAngularHalfCollarCorrection (θ : Width) (t : ℝ) : ℍ ≃ₜ ℍ :=
  elementaryAngularHomeomorph θ (-t)

/-- The correction on the actual left side includes the full negative
translation before applying the same elementary inverse. -/
def leftAngularHalfCollarCorrection (θ : Width) (t : ℝ) : ℍ ≃ₜ ℍ :=
  (Homeomorph.smul (verticalDilationSL (Real.exp (-t)) (Real.exp_pos _))).trans
    (elementaryAngularHomeomorph θ (-t))

/-- The original elementary map commutes with every positive radial dilation. -/
theorem elementaryMap_pos_real_smul (θ : Width) (t : ℝ)
    (a : {r : ℝ // 0 < r}) (z : ℍ) :
    elementaryMap θ t (a • z) = a • elementaryMap θ t z := by
  classical
  have harg : Complex.arg ((a • z : ℍ) : ℂ) = Complex.arg (z : ℂ) := by
    rw [UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
    exact Complex.arg_real_mul _ a.property
  apply UpperHalfPlane.ext
  rw [coe_elementaryMap, harg]
  simp only [UpperHalfPlane.coe_pos_real_smul, Complex.real_smul, coe_elementaryMap]
  split_ifs <;> ring

/-- The same map is a positive radial dilation at every point. -/
theorem elementaryMap_exists_positive_radial_factor (θ : Width) (t : ℝ) (z : ℍ) :
    ∃ a : {r : ℝ // 0 < r}, elementaryMap θ t z = a • z := by
  classical
  unfold elementaryMap
  split_ifs
  · exact ⟨1, (one_smul _ z).symm⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- Neither actual elementary correction exchanges the two physical sides. -/
theorem elementaryMap_preserves_real_sides (θ : Width) (t : ℝ) (z : ℍ) :
    ((elementaryMap θ t z).re < 0 ↔ z.re < 0) ∧
      (0 < (elementaryMap θ t z).re ↔ 0 < z.re) := by
  obtain ⟨a, ha⟩ := elementaryMap_exists_positive_radial_factor θ t z
  have hre : (elementaryMap θ t z).re = (a : ℝ) * z.re := by
    rw [ha, ← UpperHalfPlane.coe_re, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      UpperHalfPlane.coe_re]
  rw [hre]
  constructor
  · simpa only [mul_zero] using (mul_lt_mul_iff_right₀ a.property :
      (a : ℝ) * z.re < (a : ℝ) * 0 ↔ z.re < 0)
  · simpa only [mul_zero] using (mul_lt_mul_iff_right₀ a.property :
      (a : ℝ) * 0 < (a : ℝ) * z.re ↔ 0 < z.re)

/-- The right-side correction is exactly the identity beyond its own band. -/
theorem rightAngularHalfCollarCorrection_eq_self
    (θ : Width) (t : ℝ) (z : ℍ)
    (hz : Complex.arg (z : ℂ) < Real.pi / 2 - (θ : ℝ)) :
    rightAngularHalfCollarCorrection θ t z = z := by
  classical
  exact ite_eq_left hz

/-- The left-side correction is exactly the identity beyond its own band. -/
theorem leftAngularHalfCollarCorrection_eq_self
    (θ : Width) (t : ℝ) (z : ℍ)
    (hz : Real.pi / 2 + (θ : ℝ) < Complex.arg (z : ℂ)) :
    leftAngularHalfCollarCorrection θ t z = z := by
  have hv (w : ℍ) : verticalDilationSL (Real.exp (-t)) (Real.exp_pos _) • w =
      (⟨Real.exp (-t), Real.exp_pos _⟩ : {r : ℝ // 0 < r}) • w := by
    apply UpperHalfPlane.ext
    rw [verticalDilationSL_coe, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
  change elementaryMap θ (-t) (verticalDilationSL (Real.exp (-t)) (Real.exp_pos _) • z) = z
  rw [hv, elementaryMap_pos_real_smul]
  have he : (elementaryMap θ (-t) z : ℂ) = (z : ℂ) * (Real.exp t : ℂ) := by
    rw [coe_elementaryMap, ite_eq_right (by linarith [θ.property.1]),
      ite_eq_right (not_le.mpr hz), neg_neg]
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_pos_real_smul, Complex.real_smul, he,
    mul_comm (z : ℂ), ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  simp only [neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]

/-- The actual elementary map translates its complete positively oriented
axis clock by `-t/2`, with the book's full translation parameter `t`. -/
theorem elementaryMap_imaginaryAxisParam (θ : Width) (t r : ℝ) :
    elementaryMap θ t (imaginaryAxisParam r) = imaginaryAxisParam (r - t / 2) := by
  classical
  have harg : Complex.arg (imaginaryAxisParam r : ℂ) = Real.pi / 2 := by
    rw [imaginaryAxisParam_coe, Complex.arg_real_mul _ (Real.exp_pos _), Complex.arg_I]
  have hnot : ¬ Real.pi / 2 < Real.pi / 2 - (θ : ℝ) := by linarith [θ.property.1]
  have hle : Real.pi / 2 ≤ Real.pi / 2 + (θ : ℝ) := by linarith [θ.property.1]
  have hshear : shear θ t * (θ : ℝ) = -t / 2 := by
    dsimp only [shear]
    field_simp [θ.property.1.ne']
  apply UpperHalfPlane.ext
  rw [coe_elementaryMap, harg, ite_eq_right hnot, ite_eq_left hle]
  simp only [sub_self, zero_add, hshear]
  rw [imaginaryAxisParam_coe, imaginaryAxisParam_coe, mul_assoc,
    mul_comm Complex.I, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

/-- The right half-collar correction has the exact positive half-clock. -/
theorem rightAngularHalfCollarCorrection_axis_clock (θ : Width) (t r : ℝ) :
    rightAngularHalfCollarCorrection θ t (imaginaryAxisParam r) =
      imaginaryAxisParam (r + t / 2) := by
  change elementaryMap θ (-t) (imaginaryAxisParam r) = _
  rw [elementaryMap_imaginaryAxisParam]
  congr 1
  ring

/-- The left half-collar correction has the exact negative half-clock. -/
theorem leftAngularHalfCollarCorrection_axis_clock (θ : Width) (t r : ℝ) :
    leftAngularHalfCollarCorrection θ t (imaginaryAxisParam r) =
      imaginaryAxisParam (r - t / 2) := by
  have hv : verticalDilationSL (Real.exp (-t)) (Real.exp_pos _) • imaginaryAxisParam r =
      imaginaryAxisParam (r - t) := by
    apply UpperHalfPlane.ext
    rw [verticalDilationSL_coe, imaginaryAxisParam_coe, imaginaryAxisParam_coe,
      ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  change elementaryMap θ (-t)
    (verticalDilationSL (Real.exp (-t)) (Real.exp_pos _) • imaginaryAxisParam r) = _
  rw [hv, elementaryMap_imaginaryAxisParam]
  congr 1
  ring

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
