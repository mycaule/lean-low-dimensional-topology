/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalGivenPeripheralComparison
public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.CommonOrthogonals

/-! Conjugate actual common feet from a specified pants peripheral pair
onto a specified global cuff axis, retaining the actual neighboring matrix. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic

open Surfaces Mobius Fuchsian

/-- A projective conjugacy to a specified matrix or its inverse carries
the same genuine unoriented axis onto the specified axis. -/
theorem actual_axis_image_of_projective_conjugacy
    (A B K : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : realSLMobius A ≠ 1) (hB : realSLMobius B ≠ 1)
    (htA : 4 < (Matrix.trace A.val) ^ 2) (htB : 4 < (Matrix.trace B.val) ^ 2)
    (he : realSLMobius (K * A * K⁻¹) = realSLMobius B ∨
      realSLMobius (K * A * K⁻¹) = realSLMobius B⁻¹) :
    (K • · : ℍ → ℍ) '' (hHyperbolicAxis A hA htA).carrier =
      (hHyperbolicAxis B hB htB).carrier := by
  have hn := hSL_nontrivial_conjugation A K hA
  have ht : 4 < (Matrix.trace (K * A * K⁻¹).val) ^ 2 := by rwa [hSL_trace_conjugation]
  have haxis : hHyperbolicAxis (K * A * K⁻¹) hn ht = hHyperbolicAxis B hB htB := by
    rcases he with he | he
    · exact hHyperbolicAxis_eq_of_realSLMobius_eq _ _ hn hB ht htB he
    · have hBi : realSLMobius B⁻¹ ≠ 1 := by rw [map_inv]; exact inv_ne_one.mpr hB
      have htBi : 4 < (Matrix.trace (B⁻¹).val) ^ 2 := by rwa [hSL_trace_inverse]
      exact (hHyperbolicAxis_eq_of_realSLMobius_eq _ _ hn hBi ht htBi he).trans
        (hHyperbolicAxis_inverse B hB htB)
  rw [← haxis, hHyperbolicAxis_conjugation, HalfPlaneLine.realGLMap_carrier]
  rfl

/-- An actual common perpendicular for the specified pair is transported
to the specified main axis and the SAME conjugated neighboring word.
Both given points and the distinction of the axes are retained. -/
theorem actual_common_feet_conjugate_to_main_axis
    (A₀ A₁ B K : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA₀ : realSLMobius A₀ ≠ 1) (hA₁ : realSLMobius A₁ ≠ 1) (hB : realSLMobius B ≠ 1)
    (htA₀ : 4 < (Matrix.trace A₀.val) ^ 2) (htA₁ : 4 < (Matrix.trace A₁.val) ^ 2)
    (htB : 4 < (Matrix.trace B.val) ^ 2)
    (he : realSLMobius (K * A₀ * K⁻¹) = realSLMobius B ∨
      realSLMobius (K * A₀ * K⁻¹) = realSLMobius B⁻¹)
    (u v : ℍ) (N : HalfPlaneLine) (hne : u ≠ v)
    (horth₀ : (hHyperbolicAxis A₀ hA₀ htA₀).OrthogonalAt N u)
    (horth₁ : (hHyperbolicAxis A₁ hA₁ htA₁).OrthogonalAt N v)
    (haxisne : hHyperbolicAxis A₀ hA₀ htA₀ ≠ hHyperbolicAxis A₁ hA₁ htA₁) :
    ∃ (hC : realSLMobius (K * A₁ * K⁻¹) ≠ 1)
      (htC : 4 < (Matrix.trace (K * A₁ * K⁻¹).val) ^ 2),
      K • u ≠ K • v ∧
      (hHyperbolicAxis B hB htB).OrthogonalAt
        (N.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ K)) (K • u) ∧
      (hHyperbolicAxis (K * A₁ * K⁻¹) hC htC).OrthogonalAt
        (N.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ K)) (K • v) ∧
      hHyperbolicAxis B hB htB ≠ hHyperbolicAxis (K * A₁ * K⁻¹) hC htC := by
  have hC := hSL_nontrivial_conjugation A₁ K hA₁
  have htC : 4 < (Matrix.trace (K * A₁ * K⁻¹).val) ^ 2 := by rwa [hSL_trace_conjugation]
  have hmap₀ := actual_axis_image_of_projective_conjugacy A₀ B K hA₀ hB htA₀ htB he
  have hmap₁ : (K • · : ℍ → ℍ) '' (hHyperbolicAxis A₁ hA₁ htA₁).carrier =
      (hHyperbolicAxis (K * A₁ * K⁻¹) hC htC).carrier := by
    rw [hHyperbolicAxis_conjugation, HalfPlaneLine.realGLMap_carrier]
    rfl
  have hmapN : (K • · : ℍ → ℍ) '' N.carrier =
      (N.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ K)).carrier :=
    (N.realGLMap_carrier (Matrix.SpecialLinearGroup.mapGL ℝ K)).symm
  refine ⟨hC, htC, (hSLIsometry K).injective.ne hne,
    (hHyperbolicAxis A₀ hA₀ htA₀).orthogonalAt_isometry_image N _ _ (K • ·)
      (hSLIsometry K).isometry hmap₀ hmapN horth₀,
    (hHyperbolicAxis A₁ hA₁ htA₁).orthogonalAt_isometry_image N _ _ (K • ·)
      (hSLIsometry K).isometry hmap₁ hmapN horth₁, ?_⟩
  intro hz
  apply haxisne
  apply HalfPlaneLine.carrier_injective
  apply Set.image_injective.mpr (hSLIsometry K).injective
  change (K • · : ℍ → ℍ) '' (hHyperbolicAxis A₀ hA₀ htA₀).carrier =
    (K • · : ℍ → ℍ) '' (hHyperbolicAxis A₁ hA₁ htA₁).carrier
  rw [hmap₀, hmap₁, hz]

end LowDimensionalTopology.Geometry.Hyperbolic
