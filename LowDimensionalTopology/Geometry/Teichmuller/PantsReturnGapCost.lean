/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsSignedGapCost
public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.PantsReturnDistanceBounds

/-! Convex homogeneous gap costs for two distinct lifts of the same boundary of a pair of pants. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

variable {X J : Type} [TopologicalSpace X]
local notation "T₁" => J → ℝ
local notation "G₁" => T₁ × T₁
local notation "P₁" => (J → Ioi (0 : ℝ)) × T₁
local notation "A₁" => EssentialSimpleFreeClass X
local notation "N₁" => NonnegativeSpectrum X

variable [Fintype J] {n : ℕ}
local notation "U₁" => Fin n → ℝ
local notation "E₁" => G₁ × U₁

open Hyperbolic

private theorem pantsReturnProfileModel_add_le (a b c x a' b' c' x' : ℝ) :
    pantsReturnProfileModel (a + a') (b + b') (c + c') (x + x') ≤
      pantsReturnProfileModel a b c x + pantsReturnProfileModel a' b' c' x' := by
  have h (r s : ℝ) : max (c + c') (r + s + (b + b')) ≤ max c (r + b) + max c' (s + b') := by
    refine max_le (add_le_add (le_max_left _ _) (le_max_left _ _)) ?_
    rw [add_add_add_comm]
    exact add_le_add (le_max_right _ _) (le_max_right _ _)
  unfold pantsReturnProfileModel pantsReturnWeightExponent
  apply max_le
  · apply le_trans _ (add_le_add (le_max_left _ _) (le_max_left _ _))
    rw [neg_add]
    linarith [h (-a) (-a')]
  · apply le_trans _ (add_le_add (le_max_right _ _) (le_max_right _ _))
    linarith [h a a']

/-- The same-cuff profile is sublinear after any fixed linear choice
of the signed clocks, even if the two adjacent cuffs are later glued. -/
theorem isSublinearCost_return {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b c x y : E →ₗ[ℝ] ℝ) :
    IsSublinearCost (fun z =>
      pantsReturnDistanceModel (a z) (b z) (c z) (x z) (y z)) := by
  refine ⟨fun _ => pantsReturnDistanceModel_nonneg _ _ _ _ _, ?_, ?_⟩
  · intro u v
    simp only [map_add, pantsReturnDistanceModel]
    apply max_le
    · rw [add_sub_add_comm]
      exact (abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    apply le_trans _ (add_le_add (le_max_right _ _) (le_max_right _ _))
    rw [add_add_add_comm (pantsReturnProfileModel (a u) (b u) (c u) (x u))]
    exact add_le_add (pantsReturnProfileModel_add_le ..) (pantsReturnProfileModel_add_le ..)
  · intro r hr z
    simp only [pantsReturnDistanceModel, pantsReturnProfileModel, pantsReturnWeightExponent,
      map_smul, smul_eq_mul, ← mul_neg, ← mul_sub, abs_mul, abs_of_nonneg hr,
      ← mul_max_of_nonneg _ _ hr, ← mul_add]

/-- A return across the opposite mirror uses its own two-exponential
profile. No assumption on the relative sizes of the three lengths is needed. -/
def PantsGapApproximation.ofReturn
    (D : P₁ → U₁ → ℝ) (i j k : J) (X Y : E₁ →ₗ[ℝ] ℝ)
    (hn : ∀ x u, 0 ≤ D x u)
    (hc : ∀ x u, let z := (pantsVector x, u)
      let a := (x.1 i).val / 2
      let b := (x.1 j).val / 2
      let c := (x.1 k).val / 2
      Real.cosh (D x u) = Real.cosh (X z - Y z) +
        2 * pantsReturnProfile a b c (X z) * pantsReturnProfile a b c (Y z)) :
    PantsGapApproximation D where
  q z := pantsReturnDistanceModel (halfLengthForm n i z) (halfLengthForm n j z)
    (halfLengthForm n k z) (X z) (Y z)
  cost := isSublinearCost_return _ _ _ _ _
  lower x u := pantsReturnDistanceModel_le (half_pos (x.1 i).property)
    (half_pos (x.1 j).property).le (half_pos (x.1 k).property).le (hn x u) (hc x u)
  upper ε hε := ⟨pantsReturnDistanceError (ε / 2), fun x hx u =>
    pantsReturnDistance_le_model_add_error (half_pos hε)
      (div_le_div_of_nonneg_right (hx i).le (by norm_num))
      (half_pos (x.1 j).property).le (half_pos (x.1 k).property).le (hc x u)⟩

end LowDimensionalTopology.Geometry.Teichmuller
