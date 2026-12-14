/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.ParabolicEllipticNormalForms

/-! The actual ideal-endpoint meaning of a nonvanishing transition coefficient. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped OnePoint

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Mobius

/-- The top-left entry vanishes exactly when the actual projective real
matrix takes infinity to zero. -/
theorem realSLMobius_infty_eq_zero_iff (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (realSLMobius A).val ∞ = ((0 : ℂ) : ExtendedComplex) ↔ A 0 0 = 0 := by
  rw [realSLMobius, MonoidHom.comp_apply, invariantDisc_specialLinear_action,
    fractionalLinear_infty]
  change (if (A 1 0 : ℂ) = 0 then ∞ else
    ((A 0 0 / A 1 0 : ℂ) : ExtendedComplex)) = ((0 : ℂ) : ExtendedComplex) ↔ A 0 0 = 0
  by_cases hc : A 1 0 = 0
  · have ha : A 0 0 ≠ 0 := by
      intro ha
      have hd := A.det_coe
      simp only [Matrix.det_fin_two, ha, hc, zero_mul, mul_zero, sub_zero] at hd
      norm_num at hd
    simp [hc, ha]
  · simp [hc, div_eq_zero_iff]

/-- Distinct outgoing and incoming ideal endpoints give a nonzero genuine
matrix transition entry, independently of the chosen SL signs. -/
theorem normalizer_transition_entry_ne_zero_iff
    (Q R : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (Q⁻¹ * R) 0 0 ≠ 0 ↔
      (realSLMobius R).val ∞ ≠ (realSLMobius Q).val ((0 : ℂ) : ExtendedComplex) := by
  have he : (realSLMobius (Q⁻¹ * R)).val ∞ = ((0 : ℂ) : ExtendedComplex) ↔
      (realSLMobius R).val ∞ = (realSLMobius Q).val ((0 : ℂ) : ExtendedComplex) := by
    rw [map_mul, map_inv]
    change (realSLMobius Q).val.symm ((realSLMobius R).val ∞) = (0 : ℂ) ↔ _
    constructor
    · intro h
      have hh := congrArg (realSLMobius Q).val h
      simpa only [Equiv.apply_symm_apply] using hh
    · intro h
      apply (realSLMobius Q).val.injective
      rw [Equiv.apply_symm_apply, h]
  exact not_congr ((realSLMobius_infty_eq_zero_iff _).symm.trans he)

end LowDimensionalTopology.Geometry.Hyperbolic
