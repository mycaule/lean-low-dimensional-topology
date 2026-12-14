/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.PantsPeripheralContractionFrame
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Mobius Fuchsian

/-- A signed coherent hyperbolic pair has the full actual book position
in one conformal SL coordinate, allowing only simultaneous reversal of its
two primitive directions. Every coefficient and trace sign is produced. -/
theorem pantsPeripheral_exists_normalized_frame
    (D A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (htrD : 0 < Matrix.trace D.val) (htD : 4 < (Matrix.trace D.val) ^ 2)
    (htrA : 0 < Matrix.trace A.val) (htA : 4 < (Matrix.trace A.val) ^ 2)
    (hprod : Matrix.trace (A * D).val < 0) :
    ∃ (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (κ : ℝ) (hκ : 1 < κ)
      (B : Matrix.SpecialLinearGroup (Fin 2) ℝ),
      ((Q * D * Q⁻¹ = pantsPositiveDiagonal κ (by linarith) ∧ B = Q * A * Q⁻¹) ∨
        (Q * D⁻¹ * Q⁻¹ = pantsPositiveDiagonal κ (by linarith) ∧ B = Q * A⁻¹ * Q⁻¹)) ∧
      B 0 0 + B 0 1 = B 1 0 + B 1 1 ∧ 1 < B 1 0 + B 1 1 ∧
      0 < B 1 0 ∧ 0 < -(B 0 1) / B 1 0 ∧ -(B 0 1) / B 1 0 < 1 ∧
      0 < Matrix.trace B.val ∧
      Matrix.trace (B * pantsPositiveDiagonal κ (by linarith)).val < 0 := by
  obtain ⟨Q, κ, hκ, C, hframe, hc, _htrace, htrC, htC, hpC⟩ :=
    pantsPeripheral_exists_contraction_positive_frame D A htrD htD htrA htA hprod
  obtain ⟨s, hs, hnorm⟩ := pantsPeripheral_normalize_second_by_positive_diagonal
    κ hκ C htrC htC hpC hc
  let T := pantsPositiveDiagonal s hs
  let B := T * C * T⁻¹
  have hcomm : Commute T (pantsPositiveDiagonal κ (by linarith)) :=
    pantsPositiveDiagonal_commute s κ hs (by linarith)
  have hdiag : T * pantsPositiveDiagonal κ (by linarith) * T⁻¹ =
      pantsPositiveDiagonal κ (by linarith) := by rw [hcomm.eq]; group
  have hresult :
      (((T * Q) * D * (T * Q)⁻¹ = pantsPositiveDiagonal κ (by linarith) ∧
          B = (T * Q) * A * (T * Q)⁻¹) ∨
        ((T * Q) * D⁻¹ * (T * Q)⁻¹ = pantsPositiveDiagonal κ (by linarith) ∧
          B = (T * Q) * A⁻¹ * (T * Q)⁻¹)) := by
    rcases hframe with ⟨hD, hC⟩ | ⟨hD, hC⟩
    · left
      constructor
      · calc
          (T * Q) * D * (T * Q)⁻¹ = T * (Q * D * Q⁻¹) * T⁻¹ := by group
          _ = pantsPositiveDiagonal κ (by linarith) := by rw [hD]; exact hdiag
      · dsimp only [B]
        rw [hC]
        group
    · right
      constructor
      · calc
          (T * Q) * D⁻¹ * (T * Q)⁻¹ = T * (Q * D⁻¹ * Q⁻¹) * T⁻¹ := by group
          _ = pantsPositiveDiagonal κ (by linarith) := by rw [hD]; exact hdiag
      · dsimp only [B]
        rw [hC]
        group
  exact ⟨T * Q, κ, hκ, B, hresult, hnorm⟩

end LowDimensionalTopology.Geometry.Hyperbolic
