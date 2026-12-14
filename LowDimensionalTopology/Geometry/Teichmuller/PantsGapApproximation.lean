/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsSublinearEstimate
public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.PantsSeamDistanceBounds

/-! Sublinear period costs from single-gap estimates, with arbitrary real clock parameters. -/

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

/-- A single geometric term is approximated from below on all coordinates.
The upper error bound must be uniform over the unrestricted clocks. -/
structure PantsGapApproximation (D : P₁ → U₁ → ℝ) where
  q : E₁ → ℝ
  cost : IsSublinearCost q
  lower : ∀ x u, q (pantsVector x, u) ≤ D x u
  upper : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : P₁, (∀ j, ε < (x.1 j).val) →
    ∀ u, D x u ≤ q (pantsVector x, u) + C

/-- Simultaneous optimization over all endpoint clocks preserves both the
one-sided estimate and the independence of the error from the metric. -/
theorem exists_sublinear_period_cost {f : P₁ → ℝ}
    (D : Fin n → P₁ → U₁ → ℝ)
    (h : ∀ i, PantsGapApproximation (D i))
    (hf : ∀ x, IsLeast (range fun u => ∑ i, D i x u) (f x)) :
    ∃ q : G₁ → ℝ, IsSublinearCost q ∧
      (∀ x, q (pantsVector x) ≤ f x) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : P₁, (∀ j, ε < (x.1 j).val) →
        f x ≤ q (pantsVector x) + C := by
  let P : E₁ → ℝ := fun z => ∑ i, (h i).q z
  have hP : IsSublinearCost P := IsSublinearCost.sum Finset.univ
    (v := fun i => (h i).q) (fun i _ => (h i).cost)
  refine ⟨IsSublinearCost.minimumCost P, hP.minimumCost_sublinear, ?_, ?_⟩
  · intro x
    obtain ⟨u, hu⟩ := (hf x).1
    rw [← hu]
    exact (hP.minimumCost_le _ u).trans (Finset.sum_le_sum fun i _ => (h i).lower x u)
  · intro ε hε
    choose C hC using fun i => (h i).upper ε hε
    refine ⟨∑ i, C i, fun x hx => ?_⟩
    apply le_ciInf_add
    intro u
    unfold P
    rw [← Finset.sum_add_distrib]
    exact ((hf x).2 (mem_range_self u)).trans
      (Finset.sum_le_sum fun i _ => hC i x hx u)

/-- The signed distance model between two cuffs is sublinear in the five
variables, including when some of the linear forms agree or vanish. -/
theorem isSublinearCost_seam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b c x y : E →ₗ[ℝ] ℝ) :
    IsSublinearCost (fun z =>
      pantsSeamDistanceModel (a z) (b z) (c z) (x z) (y z)) := by
  refine ⟨fun z => pantsSeamDistanceModel_nonneg _ _ _ _ _, ?_, ?_⟩
  · intro u v
    have h₁ (f g : E →ₗ[ℝ] ℝ) :
        |f (u + v) - g (u + v)| ≤ |f u - g u| + |f v - g v| := by
      rw [map_add, map_add, add_sub_add_comm]
      exact abs_add_le _ _
    have h₂ : max (c (u + v)) |a (u + v) - b (u + v)| ≤
        max (c u) |a u - b u| + max (c v) |a v - b v| :=
      max_le (by rw [map_add]; exact add_le_add (le_max_left _ _) (le_max_left _ _))
        ((h₁ _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
    unfold pantsSeamDistanceModel
    apply max_le
    · exact (h₁ _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    apply le_trans _ (add_le_add (le_max_right _ _) (le_max_right _ _))
    unfold pantsSeamExponent
    simp only [map_add] at h₂ ⊢
    linarith [abs_add_le (x u) (x v), abs_add_le (y u) (y v)]
  · intro r hr z
    simp only [pantsSeamDistanceModel, pantsSeamExponent, map_smul, smul_eq_mul,
      ← mul_sub, abs_mul, abs_of_nonneg hr, ← mul_max_of_nonneg _ _ hr, ← mul_add]

end LowDimensionalTopology.Geometry.Teichmuller
