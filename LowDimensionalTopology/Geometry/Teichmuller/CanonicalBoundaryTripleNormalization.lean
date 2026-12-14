/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Fuchsian.Basic.FuchsianNormalization

/-! The ordered three-point normalization has a genuine sign condition.
After sending the first and third endpoints to zero and infinity by a real
determinant-one matrix, the middle endpoint can be sent to one by another
such matrix exactly when its actual real coordinate is positive. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane OnePoint

namespace LowDimensionalTopology.Geometry.Teichmuller
open Hyperbolic Mobius Fuchsian

/-- The necessary and sufficient sign for a positive real three-point
normalizer, with every endpoint kept in its prescribed ordered slot. -/
theorem realSLMobius_ordered_triple_normalizer_iff
    (a b c : ExtendedComplex) (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hQa : (realSLMobius Q).val a = (0 : ℂ))
    (hQc : (realSLMobius Q).val c = ∞)
    (x : ℝ) (hQb : (realSLMobius Q).val b = ((x : ℂ) : ExtendedComplex)) :
    (∃ U : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      (realSLMobius U).val a = (0 : ℂ) ∧
      (realSLMobius U).val b = (1 : ℂ) ∧ (realSLMobius U).val c = ∞) ↔ 0 < x := by
  constructor
  · rintro ⟨U, hUa, hUb, hUc⟩
    let V := U * Q⁻¹
    have hVa : (realSLMobius V).val (0 : ℂ) = (0 : ℂ) := by
      conv_lhs => rw [← hQa]
      change (realSLMobius (U * Q⁻¹)).val ((realSLMobius Q).val a) = _
      rw [map_mul, map_inv]
      change (realSLMobius U).val ((realSLMobius Q).val.symm ((realSLMobius Q).val a)) = _
      rw [Equiv.symm_apply_apply, hUa]
    have hVc : (realSLMobius V).val ∞ = ∞ := by
      conv_lhs => rw [← hQc]
      change (realSLMobius (U * Q⁻¹)).val ((realSLMobius Q).val c) = _
      rw [map_mul, map_inv]
      change (realSLMobius U).val ((realSLMobius Q).val.symm ((realSLMobius Q).val c)) = _
      rw [Equiv.symm_apply_apply, hUc]
    have hVb : (realSLMobius V).val (x : ℂ) = (1 : ℂ) := by
      rw [← hQb]
      change (realSLMobius (U * Q⁻¹)).val ((realSLMobius Q).val b) = _
      rw [map_mul, map_inv]
      change (realSLMobius U).val ((realSLMobius Q).val.symm ((realSLMobius Q).val b)) = _
      rw [Equiv.symm_apply_apply, hUb]
    obtain ⟨k, hk⟩ := mobius_fix_zero_infty_eq_scaling (realSLMobius V) hVa hVc
    obtain ⟨r, hr, hkr⟩ := scaling_preserves_halfPlane_positive k
      (hk ▸ realSLMobius_image_openHalfPlane V)
    rw [hk, mobiusScaling_coe, hkr] at hVb
    have hreal := congrArg Complex.re (OnePoint.coe_eq_coe.mp hVb)
    simp only [Units.val_mk0, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.one_re] at hreal
    nlinarith
  · intro hx
    let D := verticalDilationSL (1 / x) (one_div_pos.mpr hx)
    have hD := realSLMobius_verticalDilation (1 / x) (one_div_pos.mpr hx)
    refine ⟨D * Q, ?_, ?_, ?_⟩
    · rw [map_mul]
      change (realSLMobius D).val ((realSLMobius Q).val a) = _
      rw [hQa, hD, mobiusScaling_coe]
      simp
    · rw [map_mul]
      change (realSLMobius D).val ((realSLMobius Q).val b) = _
      rw [hQb, hD, mobiusScaling_coe]
      apply OnePoint.coe_injective
      simp only [Units.val_mk0, ← Complex.ofReal_mul]
      norm_cast
      exact one_div_mul_cancel hx.ne'
    · rw [map_mul]
      change (realSLMobius D).val ((realSLMobius Q).val c) = _
      rw [hQc, hD, mobiusScaling_infty]

/-- A negative middle coordinate is an actual obstruction to the fixed
ordered positive normalization, independent of any choice of matrix signs. -/
theorem realSLMobius_no_ordered_triple_normalizer_of_negative
    (a b c : ExtendedComplex) (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hQa : (realSLMobius Q).val a = (0 : ℂ))
    (hQc : (realSLMobius Q).val c = ∞)
    (x : ℝ) (hQb : (realSLMobius Q).val b = ((x : ℂ) : ExtendedComplex)) (hx : x < 0) :
    ¬ ∃ U : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      (realSLMobius U).val a = (0 : ℂ) ∧
      (realSLMobius U).val b = (1 : ℂ) ∧ (realSLMobius U).val c = ∞ := by
  rw [realSLMobius_ordered_triple_normalizer_iff a b c Q hQa hQc x hQb]
  exact not_lt_of_ge hx.le

end LowDimensionalTopology.Geometry.Teichmuller
