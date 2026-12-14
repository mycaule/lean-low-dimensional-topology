/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsGapApproximation
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeMulticutClockMinimum

/-! The geometric seam-clock identity gives a sublinear cost on the common length, twist and clock space. -/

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

/-- The half-length of a labelled boundary in the common ambient variables. -/
def halfLengthForm (n : ℕ) (i : J) :
    (((J → ℝ) × (J → ℝ)) × (Fin n → ℝ)) →ₗ[ℝ] ℝ where
  toFun z := z.1.1 i / 2
  map_add' := by intros; simp [add_div]
  map_smul' := by intros; simp [mul_div_assoc]

/-- The two endpoint clocks may combine integral windings, half-turns,
length-unit twists and all free variables through fixed linear forms.
The labels are permitted to coincide after gluing. -/
def PantsGapApproximation.ofSeam
    (D : P₁ → U₁ → ℝ) (i j k : J) (X Y : E₁ →ₗ[ℝ] ℝ)
    (hn : ∀ x u, 0 ≤ D x u)
    (hc : ∀ x u, let z := (pantsVector x, u)
      Real.cosh (D x u) = Real.cosh (X z - Y z) +
        pantsSeamCoefficient ((x.1 i).val / 2) ((x.1 j).val / 2) ((x.1 k).val / 2) *
          Real.cosh (X z) * Real.cosh (Y z)) : PantsGapApproximation D where
  q z := pantsSeamDistanceModel (halfLengthForm n i z) (halfLengthForm n j z)
    (halfLengthForm n k z) (X z) (Y z)
  cost := isSublinearCost_seam _ _ _ _ _
  lower x u := pantsSeamDistanceModel_le (half_pos (x.1 i).property)
    (half_pos (x.1 j).property) (half_pos (x.1 k).property).le (hn x u) (hc x u)
  upper ε hε := ⟨pantsSeamDistanceError (ε / 2), fun x hx u =>
    pantsSeamDistance_le_model_add_error (half_pos hε)
      (div_le_div_of_nonneg_right (hx i).le (by norm_num))
      (div_le_div_of_nonneg_right (hx j).le (by norm_num))
      (half_pos (x.1 k).property).le (hc x u)⟩

/-- A cuff itself has no crossing variables and is exactly linear on the
positive cone. Absolute value gives an extension to all real vectors. -/
theorem exists_sublinear_cuff_cost (i : J) :
    ∃ q : G₁ → ℝ, IsSublinearCost q ∧ ∀ x : P₁, q (pantsVector x) = (x.1 i).val := by
  refine ⟨fun z => |z.1 i|, ⟨fun _ => abs_nonneg _, ?_, ?_⟩, fun x => abs_of_pos (x.1 i).property⟩
  · intro a b
    exact abs_add_le _ _
  · intro r hr x
    exact (abs_mul r (x.1 i)).trans (by rw [abs_of_nonneg hr])

end LowDimensionalTopology.Geometry.Teichmuller
