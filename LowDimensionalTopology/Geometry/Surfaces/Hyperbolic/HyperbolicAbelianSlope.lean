/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalEmbeddedGeodesicNormalization
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoherentPeripheralMatrices

/-! The signed slope in an actual axis-normalizing coordinate is a continuous
open invariant of every isometry commuting with the given hyperbolic period. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane OnePoint

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian

/-- Changing the real coordinate to signed slope is a genuine whole
half-plane homeomorphism. -/
def halfPlaneSlopeHomeomorph : ℍ ≃ₜ ℍ where
  toFun z := ⟨⟨z.re / z.im, z.im⟩, z.im_pos⟩
  invFun z := ⟨⟨z.re * z.im, z.im⟩, z.im_pos⟩
  left_inv z := by
    apply UpperHalfPlane.ext
    apply Complex.ext
    · exact div_mul_cancel₀ z.re z.im_ne_zero
    · rfl
  right_inv z := by
    apply UpperHalfPlane.ext
    apply Complex.ext
    · exact mul_div_cancel_right₀ z.re z.im_ne_zero
    · rfl
  continuous_toFun := by
    apply Continuous.upperHalfPlaneMk
    have hc := Continuous.add
      (Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_re.div UpperHalfPlane.continuous_im
        (fun z => z.im_ne_zero)))
      ((Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).mul
        (continuous_const (y := Complex.I)))
    convert hc using 1
    funext z
    apply Complex.ext <;> simp
  continuous_invFun := by
    apply Continuous.upperHalfPlaneMk
    have hc := Continuous.add
      (Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_re.mul UpperHalfPlane.continuous_im))
      ((Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).mul
        (continuous_const (y := Complex.I)))
    convert hc using 1
    funext z
    apply Complex.ext <;> simp

theorem halfPlane_signedSlope_continuous : Continuous (fun z : ℍ => z.re / z.im) :=
  UpperHalfPlane.continuous_re.div UpperHalfPlane.continuous_im (fun z => z.im_ne_zero)

theorem halfPlane_signedSlope_isOpenMap : IsOpenMap (fun z : ℍ => z.re / z.im) :=
  UpperHalfPlane.isOpenMap_re.comp halfPlaneSlopeHomeomorph.isOpenMap

/-- A genuine hyperbolic period cannot have projective order two. -/
theorem realSL_hyperbolic_projective_sq_ne_one
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : realSLMobius A ≠ 1) (htA : 4 < (Matrix.trace A.val) ^ 2) :
    (realSLMobius A) ^ 2 ≠ 1 := by
  intro hp
  have ho : orderOf (realSLMobius A) = 2 := orderOf_eq_prime_iff.mpr ⟨hp, hA⟩
  have hz := (mobius_orderOf_eq_two_iff_squaredTrace_eq_zero _ hA).mp ho
  rw [realSLMobius_squaredTrace] at hz
  have hr : (Matrix.trace A.val) ^ 2 = 0 := Complex.ofReal_injective hz
  linarith

/-- Every projectively commuting nonidentity map has the same two fixed
points as the specified genuine hyperbolic period. -/
theorem realSL_hyperbolic_same_fixedPoints_of_commute
    (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : realSLMobius A ≠ 1) (htA : 4 < (Matrix.trace A.val) ^ 2)
    (hB : realSLMobius B ≠ 1) (hc : Commute (realSLMobius A) (realSLMobius B)) :
    MobiusSameFixedPoints (realSLMobius A) (realSLMobius B) := by
  rcases (mobius_commute_iff_preserves_fixed_points_and_configuration
    (realSLMobius A) (realSLMobius B) hA hB).2.mp hc with hs | hbad
  · exact hs
  · exact (realSL_hyperbolic_projective_sq_ne_one A hA htA hbad.2.1).elim

/-- Signed slope in the specified actual hyperbolic normalizer is invariant
under every projectively commuting real determinant-one matrix. -/
theorem realSL_signedSlope_invariant_of_commute
    (A B S : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : realSLMobius A ≠ 1) (htA : 4 < (Matrix.trace A.val) ^ 2)
    (k : ℝ) (hk : 0 < k)
    (hn : realSLMobius (S * A * S⁻¹) =
      mobiusScaling (Units.mk0 (k : ℂ) (Complex.ofReal_ne_zero.mpr hk.ne')))
    (hc : Commute (realSLMobius A) (realSLMobius B)) (z : ℍ) :
    (S • (B • z) : ℍ).re / (S • (B • z) : ℍ).im =
      (S • z : ℍ).re / (S • z : ℍ).im := by
  by_cases hB : realSLMobius B = 1
  · have hb : B • z = z := by
      apply halfPlaneBoundaryPoint_injective
      change (((B • z : ℍ) : ℂ) : ExtendedComplex) = ((z : ℂ) : ExtendedComplex)
      rw [← realSLMobius_action, hB]
      rfl
    rw [hb]
  · have hs := realSL_hyperbolic_same_fixedPoints_of_commute A B hA htA hB hc
    have hfixed (t : ExtendedComplex)
        (ht : (realSLMobius (S * A * S⁻¹)).val t = t) :
        (realSLMobius (S * B * S⁻¹)).val t = t := by
      let u : ExtendedComplex := (realSLMobius S).val.symm t
      have huA : (realSLMobius A).val u = u :=
        (realSLMobius_conjugate_fixed_iff A S u).mp (by
          simpa only [u, Equiv.apply_symm_apply] using ht)
      have huB := (hs u).mp huA
      simpa only [u, Equiv.apply_symm_apply] using
        (realSLMobius_conjugate_fixed_iff B S u).mpr huB
    have hzero : (realSLMobius (S * B * S⁻¹)).val (0 : ℂ) = (0 : ℂ) := by
      apply hfixed
      rw [hn, mobiusScaling_coe]
      simp
    have hinfty : (realSLMobius (S * B * S⁻¹)).val ∞ = ∞ := by
      apply hfixed
      rw [hn, mobiusScaling_infty]
    obtain ⟨t, ht, hscale⟩ := realSLMobius_zero_infty_dilation (S * B * S⁻¹) hzero hinfty
    have hact (u : ℍ) : (S * B * S⁻¹) • u = verticalDilationSL t ht • u := by
      apply UpperHalfPlane.ext
      apply OnePoint.coe_injective
      rw [← realSLMobius_action, hscale, mobiusScaling_coe, verticalDilationSL_coe]
      rfl
    have hconj : (S * B * S⁻¹) • (S • z) = S • (B • z) := by
      simp only [mul_smul, inv_smul_smul]
    rw [← hconj, hact]
    have he := verticalDilationSL_coe t ht (S • z)
    have hre := congrArg Complex.re he
    have him := congrArg Complex.im he
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
    change (verticalDilationSL t ht • (S • z)).re = t * (S • z : ℍ).re at hre
    change (verticalDilationSL t ht • (S • z)).im = t * (S • z : ℍ).im at him
    rw [hre, him]
    exact mul_div_mul_left _ _ ht.ne'

end LowDimensionalTopology.Geometry.Surfaces
