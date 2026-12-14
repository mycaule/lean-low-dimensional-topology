/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFixedWordConjugacy
public import LowDimensionalTopology.External.TauCeti.LinearAlgebra.Matrix.Commute
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-! The actual simultaneous peripheral comparison is unique and therefore
retains its deck-translation law under independent choices. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius Fuchsian

/-- A projective centralizer of a nonzero-trace period centralizes its
literal SL matrix. Its possible negative representative is excluded by trace. -/
theorem realSL_centralizes_of_projective_centralizes
    (P A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (htr : Matrix.trace A.val ≠ 0)
    (hP : realSLMobius (P * A * P⁻¹) = realSLMobius A) : Commute P A := by
  have he : P * A * P⁻¹ = A := by
    rcases (realSLMobius_eq_iff_sign _ _).mp hP with h | h
    · exact h.symm
    · have ht := congrArg (fun B : Matrix.SpecialLinearGroup (Fin 2) ℝ => Matrix.trace B.val) h
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, hSL_trace_conjugation] at ht
      exact False.elim (htr (by linarith only [ht]))
  change P * A = A * P
  calc
    _ = (P * A * P⁻¹) * P := by group
    _ = _ := congrArg (fun B => B * P) he

/-- An SL matrix simultaneously centralizing two noncommuting projective
periods is projectively the identity. -/
theorem realSL_pair_centralizer_eq_one
    (P A B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (htrA : Matrix.trace A.val ≠ 0) (htrB : Matrix.trace B.val ≠ 0)
    (hAB : ¬ Commute (realSLMobius A) (realSLMobius B))
    (hPA : realSLMobius (P * A * P⁻¹) = realSLMobius A)
    (hPB : realSLMobius (P * B * P⁻¹) = realSLMobius B) : realSLMobius P = 1 := by
  have hA := realSL_centralizes_of_projective_centralizes P A htrA hPA
  have hB := realSL_centralizes_of_projective_centralizes P B htrB hPB
  have hAm : Commute P.val A.val := congrArg Subtype.val hA.eq
  have hBm : Commute P.val B.val := congrArg Subtype.val hB.eq
  have hscalar : P.val ∈ Set.range (Matrix.scalar (Fin 2)) := by
    by_contra hn
    have hab := TauCeti.commute_of_commute_fin_two hn hAm hBm
    have hs : Commute A B := by
      change A * B = B * A
      exact Subtype.ext hab.eq
    exact hAB (hs.map realSLMobius)
  obtain ⟨h01, h10, hdiag⟩ := TauCeti.mem_range_scalar_fin_two_iff.mp hscalar
  have hsq : (P.val 0 0) ^ 2 = 1 := by
    have hd := P.property
    rw [Matrix.det_fin_two, h01, h10, hdiag] at hd
    rw [← hdiag] at hd
    simpa only [zero_mul, sub_zero, pow_two] using hd
  rcases sq_eq_one_iff.mp hsq with hp | hp
  · have he : P = 1 := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [h01, h10, ← hdiag, hp]
    rw [he, map_one]
  · have he : P = -1 := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [h01, h10, ← hdiag, hp]
    rw [he, realSLMobius_neg, map_one]

set_option maxHeartbeats 600000 in
/-- Simultaneous conjugacy of the SAME two actual noncommuting words
uniquely determines the covering comparison projectively. -/
theorem realSL_peripheral_comparison_unique
    (A B D E C F : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (htrA : Matrix.trace A.val ≠ 0) (htrB : Matrix.trace B.val ≠ 0)
    (hAB : ¬ Commute (realSLMobius A) (realSLMobius B))
    (hCA : realSLMobius (C * A * C⁻¹) = realSLMobius D)
    (hCB : realSLMobius (C * B * C⁻¹) = realSLMobius E)
    (hFA : realSLMobius (F * A * F⁻¹) = realSLMobius D)
    (hFB : realSLMobius (F * B * F⁻¹) = realSLMobius E) :
    realSLMobius C = realSLMobius F := by
  let P := F⁻¹ * C
  have hPA : realSLMobius (P * A * P⁻¹) = realSLMobius A := by
    calc
      _ = realSLMobius (F⁻¹ * (C * A * C⁻¹) * F) := by congr 1; dsimp only [P]; group
      _ = realSLMobius (F⁻¹ * (F * A * F⁻¹) * F) := by
        simpa only [map_mul, map_inv] using congrArg
          (fun z => (realSLMobius F)⁻¹ * z * realSLMobius F) (hCA.trans hFA.symm)
      _ = _ := by congr 1; group
  have hPB : realSLMobius (P * B * P⁻¹) = realSLMobius B := by
    calc
      _ = realSLMobius (F⁻¹ * (C * B * C⁻¹) * F) := by congr 1; dsimp only [P]; group
      _ = realSLMobius (F⁻¹ * (F * B * F⁻¹) * F) := by
        simpa only [map_mul, map_inv] using congrArg
          (fun z => (realSLMobius F)⁻¹ * z * realSLMobius F) (hCB.trans hFB.symm)
      _ = _ := by congr 1; group
  have hP := realSL_pair_centralizer_eq_one P A B htrA htrB hAB hPA hPB
  change realSLMobius (F⁻¹ * C) = 1 at hP
  rw [map_mul, map_inv] at hP
  exact (inv_mul_eq_one.mp hP).symm

/-- The two genuine elements of a rank-two free basis do not commute. -/
theorem peripheral_free_basis_not_commute
    {G : Type*} [Group G] (b : FreeGroupBasis (Fin 2) G) : ¬ Commute (b 0) (b 1) := by
  intro h
  have hr := h.map b.repr.toMonoidHom
  change Commute (b.repr (b 0)) (b.repr (b 1)) at hr
  rw [b.repr_apply_coe, b.repr_apply_coe] at hr
  have hne : (0 : Fin 2) ≠ 1 := by decide
  exact hne (FreeGroup.eq_of_commute_of_of hr)

/-- A comparison reselected on a deck-translated pants chamber is the
actual transported comparison, as soon as both compare the same two words.
This is choice independence, not an assumed equivariance certificate. -/
theorem realSL_peripheral_comparison_deck_translate
    (A B D E C F γ δ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (htrA : Matrix.trace A.val ≠ 0) (htrB : Matrix.trace B.val ≠ 0)
    (hAB : ¬ Commute (realSLMobius A) (realSLMobius B))
    (hCA : realSLMobius (C * A * C⁻¹) = realSLMobius D)
    (hCB : realSLMobius (C * B * C⁻¹) = realSLMobius E)
    (hFA : realSLMobius (F * (γ * A * γ⁻¹) * F⁻¹) = realSLMobius (δ * D * δ⁻¹))
    (hFB : realSLMobius (F * (γ * B * γ⁻¹) * F⁻¹) = realSLMobius (δ * E * δ⁻¹)) :
    realSLMobius F = realSLMobius (δ * C * γ⁻¹) := by
  have hDA : realSLMobius ((δ⁻¹ * F * γ) * A * (δ⁻¹ * F * γ)⁻¹) = realSLMobius D := by
    calc
      _ = realSLMobius (δ⁻¹ * (F * (γ * A * γ⁻¹) * F⁻¹) * δ) := by congr 1; group
      _ = realSLMobius (δ⁻¹ * (δ * D * δ⁻¹) * δ) := by
        simpa only [map_mul, map_inv] using congrArg
          (fun z => (realSLMobius δ)⁻¹ * z * realSLMobius δ) hFA
      _ = _ := by congr 1; group
  have hDB : realSLMobius ((δ⁻¹ * F * γ) * B * (δ⁻¹ * F * γ)⁻¹) = realSLMobius E := by
    calc
      _ = realSLMobius (δ⁻¹ * (F * (γ * B * γ⁻¹) * F⁻¹) * δ) := by congr 1; group
      _ = realSLMobius (δ⁻¹ * (δ * E * δ⁻¹) * δ) := by
        simpa only [map_mul, map_inv] using congrArg
          (fun z => (realSLMobius δ)⁻¹ * z * realSLMobius δ) hFB
      _ = _ := by congr 1; group
  have he := realSL_peripheral_comparison_unique A B D E (δ⁻¹ * F * γ) C
    htrA htrB hAB hDA hDB hCA hCB
  have h := congrArg (fun z => realSLMobius δ * z * (realSLMobius γ)⁻¹) he
  simpa only [map_mul, map_inv, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left,
    mul_inv_cancel, mul_one] using h

/-- The literal matrix representatives of a genuine rank-two peripheral
basis are projectively noncommuting; no noncommutativity certificate is
required from its consumer. -/
theorem original_peripheral_basis_projective_not_commute
    (G : Subgroup complexMobiusGroup) (b : FreeGroupBasis (Fin 2) G)
    (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : Hyperbolic.discCayleyMobius A = (b 0).val)
    (hB : Hyperbolic.discCayleyMobius B = (b 1).val) :
    ¬ Commute (realSLMobius A) (realSLMobius B) := by
  intro h
  have hd : Commute (Hyperbolic.discCayleyMobius A) (Hyperbolic.discCayleyMobius B) := by
    change (cayleyMobius * realSLMobius A * cayleyMobius⁻¹) *
        (cayleyMobius * realSLMobius B * cayleyMobius⁻¹) =
      (cayleyMobius * realSLMobius B * cayleyMobius⁻¹) *
        (cayleyMobius * realSLMobius A * cayleyMobius⁻¹)
    calc
      _ = cayleyMobius * (realSLMobius A * realSLMobius B) * cayleyMobius⁻¹ := by group
      _ = cayleyMobius * (realSLMobius B * realSLMobius A) * cayleyMobius⁻¹ := by rw [h.eq]
      _ = _ := by group
  have hb : Commute (b 0) (b 1) := by
    change b 0 * b 1 = b 1 * b 0
    apply Subtype.ext
    simpa only [Subgroup.coe_mul, ← hA, ← hB] using hd.eq
  exact peripheral_free_basis_not_commute b hb

/-- Choice independence for the SAME genuine peripheral basis, with the
trace hypotheses supplied by its actual hyperbolic full periods. -/
theorem original_peripheral_basis_comparison_unique
    (G : Subgroup complexMobiusGroup) (b : FreeGroupBasis (Fin 2) G)
    (A B D E C F : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : Hyperbolic.discCayleyMobius A = (b 0).val)
    (hB : Hyperbolic.discCayleyMobius B = (b 1).val)
    (htA : 4 < (Matrix.trace A.val) ^ 2) (htB : 4 < (Matrix.trace B.val) ^ 2)
    (hCA : realSLMobius (C * A * C⁻¹) = realSLMobius D)
    (hCB : realSLMobius (C * B * C⁻¹) = realSLMobius E)
    (hFA : realSLMobius (F * A * F⁻¹) = realSLMobius D)
    (hFB : realSLMobius (F * B * F⁻¹) = realSLMobius E) :
    realSLMobius C = realSLMobius F := by
  have htrA : Matrix.trace A.val ≠ 0 := by intro h; rw [h] at htA; norm_num at htA
  have htrB : Matrix.trace B.val ≠ 0 := by intro h; rw [h] at htB; norm_num at htB
  exact realSL_peripheral_comparison_unique A B D E C F htrA htrB
    (original_peripheral_basis_projective_not_commute G b A B hA hB) hCA hCB hFA hFB

end LowDimensionalTopology.Geometry.Teichmuller
