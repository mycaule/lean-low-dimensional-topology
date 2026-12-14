/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Fuchsian.Collar.HyperbolicCollarSeparation
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Mobius Fuchsian DiscreteGroups

/-- The absolute centered trace is the actual separated-axis pairing. -/
theorem hHyperbolic_centered_trace_gap
    (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : realSLMobius A ≠ 1) (hB : realSLMobius B ≠ 1)
    (htA : 4 < (Matrix.trace A.val) ^ 2) (htB : 4 < (Matrix.trace B.val) ^ 2)
    (hd : (hHyperbolicAxis A hA htA).HDisjoint (hHyperbolicAxis B hB htB)) :
    |Matrix.trace (A * B).val / 2 - (Matrix.trace A.val / 2) * (Matrix.trace B.val / 2)| =
      Real.cosh ((hHyperbolicAxis A hA htA).lineDist (hHyperbolicAxis B hB htB)) *
        Real.sinh (hTranslationLength (hSLIsometry A) / 2) *
        Real.sinh (hTranslationLength (hSLIsometry B) / 2) := by
  let L := hHyperbolicAxis A hA htA
  let M := hHyperbolicAxis B hB htB
  have hL : ∀ p ∈ L.idealEndpoints, (realSLMobius A).val p = p := by
    rw [hHyperbolicAxis_idealEndpoints]
    exact fun _ hp => hp
  have hM : ∀ p ∈ M.idealEndpoints, (realSLMobius B).val p = p := by
    rw [hHyperbolicAxis_idealEndpoints]
    exact fun _ hp => hp
  have h := hSL_product_trace_axis_pairing A B L M hL hM
  change Matrix.trace (A * B).val / 2 = (Matrix.trace A.val / 2) * (Matrix.trace B.val / 2) +
    hAxisSignedSine A L * hAxisSignedSine B M * hAxisPairing L M at h
  have he : Matrix.trace (A * B).val / 2 - (Matrix.trace A.val / 2) * (Matrix.trace B.val / 2) =
      hAxisSignedSine A L * hAxisSignedSine B M * hAxisPairing L M := by linarith
  rw [he, abs_mul, abs_mul, hAxisSignedSine_abs_eq_sinh_translation A hA htA,
    hAxisSignedSine_abs_eq_sinh_translation B hB htB]
  have hp := halfPlane_inversiveProduct_eq_cosh_lineDist L M hd
  rw [halfPlane_inversiveProduct_eq_normal_product] at hp
  change |hAxisPairing L M| = _ at hp
  rw [hp]
  ring

/-- Actual simple separated axes in an elliptic-free group force the full
centered trace gap. No orientation or coefficient sign is assumed. -/
theorem hSimple_hyperbolic_centered_trace_gap
    (G : Subgroup complexMobiusGroup) (hG : IsEllipticFree G)
    (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : realSLMobius A ≠ 1) (hB : realSLMobius B ≠ 1)
    (htA : 4 < (Matrix.trace A.val) ^ 2) (htB : 4 < (Matrix.trace B.val) ^ 2)
    (hsA : IsSimple G (realSLMobius A)) (hsB : IsSimple G (realSLMobius B))
    (hd : (hHyperbolicAxis A hA htA).HDisjoint (hHyperbolicAxis B hB htB)) :
    1 + (|Matrix.trace A.val| / 2) * (|Matrix.trace B.val| / 2) ≤
      |Matrix.trace (A * B).val / 2 - (Matrix.trace A.val / 2) * (Matrix.trace B.val / 2)| := by
  rw [hHyperbolic_centered_trace_gap A B hA hB htA htB hd,
    hHyperbolic_translation_abs_trace A hA htA, hHyperbolic_translation_abs_trace B hB htB]
  exact hSimple_hyperbolic_strong_collar G hG A B hA hB htA htB hsA hsB hd

private theorem pants_positive_trace_gaps_impossible (x y z : ℝ)
    (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (h₁ : 1 + x * y ≤ |z - x * y|) (h₂ : 1 + y * z ≤ |x - y * z|) : False := by
  rcases le_abs.mp h₁ with h₁ | h₁
  · rcases le_abs.mp h₂ with h₂ | h₂
    · have hxy : x < x * y := by nlinarith [mul_pos (by linarith : 0 < x) (by linarith : 0 < y - 1)]
      have hyz : z < y * z := by nlinarith [mul_pos (by linarith : 0 < z) (by linarith : 0 < y - 1)]
      linarith
    · linarith
  · linarith

/-- Coherent full peripheral words of three mutually disjoint simple cuffs
have negative product trace when the first two lifts have positive trace.
The sign follows from actual collar geometry for the first/second and
second/third cuffs, without an orientation certificate. -/
theorem pantsPeripheral_product_trace_negative
    (G : Subgroup complexMobiusGroup) (hG : IsEllipticFree G)
    (D A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hD : realSLMobius D ≠ 1) (hA : realSLMobius A ≠ 1)
    (hC : realSLMobius (A * D)⁻¹ ≠ 1)
    (htD : 4 < (Matrix.trace D.val) ^ 2) (htA : 4 < (Matrix.trace A.val) ^ 2)
    (htC : 4 < (Matrix.trace ((A * D)⁻¹).val) ^ 2)
    (hsD : IsSimple G (realSLMobius D)) (hsA : IsSimple G (realSLMobius A))
    (hsC : IsSimple G (realSLMobius (A * D)⁻¹))
    (hdDA : (hHyperbolicAxis D hD htD).HDisjoint (hHyperbolicAxis A hA htA))
    (hdAC : (hHyperbolicAxis A hA htA).HDisjoint (hHyperbolicAxis (A * D)⁻¹ hC htC))
    (htrD : 0 < Matrix.trace D.val) (htrA : 0 < Matrix.trace A.val) :
    Matrix.trace (A * D).val < 0 := by
  by_contra hn
  have htrC : 0 < Matrix.trace ((A * D)⁻¹).val := by
    rw [hSL_trace_inverse] at htC ⊢
    nlinarith [le_of_not_gt hn]
  have hx : 1 < Matrix.trace D.val / 2 := by nlinarith
  have hy : 1 < Matrix.trace A.val / 2 := by nlinarith
  have hz : 1 < Matrix.trace ((A * D)⁻¹).val / 2 := by nlinarith
  have hDA := hSimple_hyperbolic_centered_trace_gap G hG D A hD hA htD htA hsD hsA hdDA
  have hAC := hSimple_hyperbolic_centered_trace_gap G hG A (A * D)⁻¹ hA hC htA htC hsA hsC hdAC
  have hDAtrace : Matrix.trace (D * A).val = Matrix.trace ((A * D)⁻¹).val := by
    rw [hSL_trace_inverse]
    exact Matrix.trace_mul_comm D.val A.val
  have hACtrace : Matrix.trace (A * (A * D)⁻¹).val = Matrix.trace D.val := by
    rw [show A * (A * D)⁻¹ = A * D⁻¹ * A⁻¹ by group,
      hSL_trace_conjugation, hSL_trace_inverse]
  rw [abs_of_pos htrD, abs_of_pos htrA, hDAtrace] at hDA
  rw [abs_of_pos htrA, abs_of_pos htrC, hACtrace] at hAC
  exact pants_positive_trace_gaps_impossible _ _ _ hx hy hz hDA hAC

end LowDimensionalTopology.Geometry.Hyperbolic
