/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Products.TwistNormalizerWord

/-! Passing the actual twist-word length slope through projective conjugacy. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped OnePoint

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Mobius

/-- Complex projective conjugacy preserves the real translation-length
formula, including the unrestricted signs of its two determinant-one lifts. -/
theorem translationLength_eq_of_projective_conjugate
    (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ) (F : complexMobiusGroup)
    (h : realSLMobius A = F * realSLMobius B * F⁻¹) :
    LiZhongQC.translationLength A = LiZhongQC.translationLength B := by
  have hs := congrArg mobiusSquaredTrace h
  rw [mobiusSquaredTrace_conjugation, realSLMobius_squaredTrace,
    realSLMobius_squaredTrace] at hs
  have he : (Matrix.trace A.val) ^ 2 = (Matrix.trace B.val) ^ 2 :=
    Complex.ofReal_injective (by simpa only [Complex.ofReal_pow] using hs)
  have ha : |Matrix.trace A.val| = |Matrix.trace B.val| := by
    exact abs_eq_abs.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp he)
  simp only [LiZhongQC.translationLength, LiZhongQC.slTrace, ← Matrix.trace_fin_two, he, ha]

/-- A genuinely constructed deformed holonomy projectively conjugate to the
ordered crossing word has the same exact asymptotic length slope. -/
theorem tendsto_translationLength_div_of_projective_twist_word
    (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (Qs : List (Matrix.SpecialLinearGroup (Fin 2) ℝ))
    (B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hchain : (Q :: Qs ++ [B * Q]).IsChain (fun U V =>
      (realSLMobius V).val ∞ ≠ (realSLMobius U).val ((0 : ℂ) : ExtendedComplex)))
    (A : ℝ → Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (F : ℝ → complexMobiusGroup)
    (hconj : ∀ t : ℝ, realSLMobius (A t) = F t *
      realSLMobius (conjugatedTwistWord (Q :: Qs) B t) * (F t)⁻¹) :
    Tendsto (fun t : ℝ => LiZhongQC.translationLength (A t) / t)
      atTop (𝓝 ((Qs.length + 1 : ℕ) : ℝ)) := by
  have he (t : ℝ) := translationLength_eq_of_projective_conjugate
    (A t) (conjugatedTwistWord (Q :: Qs) B t) (F t) (hconj t)
  simpa only [he] using tendsto_conjugatedTwistWord_translationLength_div_of_endpoints Q Qs B hchain

end LowDimensionalTopology.Geometry.Hyperbolic
