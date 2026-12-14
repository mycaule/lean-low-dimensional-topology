/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsCostRemainder

/-! Compactness of simultaneously rescaled lengths and twists, allowing pinching. -/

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

namespace PantsSublinearEstimate

variable [Fintype J] {D : Set (NonnegativeSpectrum X)} {a : J → EssentialSimpleFreeClass X}
    {H : D ≃ₜ ((J → Ioi (0 : ℝ)) × (J → ℝ))} (Q : PantsSublinearEstimate D a H)

variable (F : Finset (EssentialSimpleFreeClass X))
    (hF : ∀ B : ℝ, IsCompact {x : D | ∑ b ∈ F, (x.val b : ℝ) ≤ B})



/-- The lower estimate in every coordinate is independent of thickness.
The threshold may be chosen after the point, even for arbitrarily short cuffs. -/
theorem cost_le_actual (x : P₁) (b : A₁) :
    Q.q b (pantsVector x) ≤ ((H.symm x).val b : ℝ) := by
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ j, ε < (x.1 j).val := by
    apply eventually_all.mpr
    intro j
    exact (eventually_lt_nhds (x.1 j).property).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,hε,h⟩ := ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and he).exists
  obtain ⟨_,hc⟩ := Q.bound ε hε b
  exact (hc x h).1

include hF in
/-- There is no unbounded loss in the signed twist block. At a limit at
which some lengths vanish the cost can underestimate the actual spectrum. -/
theorem scaled_parameters_subsequence
    (x : ℕ → P₁) (r : ℕ → Ioi (0 : ℝ)) (f : N₁)
    (hlim : ∀ b, Tendsto (fun n => (r n).val * ((H.symm (x n)).val b : ℝ)) atTop (𝓝 (f b : ℝ))) :
    ∃ (u : ℕ → ℕ) (v : J → ℝ), StrictMono u ∧
      Tendsto (fun n => (r (u n)).val • pantsVector (x (u n))) atTop
        (𝓝 ((fun j => (f (a j) : ℝ)),v)) ∧
      Q.spectrum ((fun j => (f (a j) : ℝ)),v) ≤ f := by
  let z := fun n => (r n).val • pantsVector (x n)
  have hl (n : ℕ) (b : A₁) :
      Q.q b (z n) ≤ (r n).val * ((H.symm (x n)).val b : ℝ) := by
    unfold z
    rw [(Q.cost b).smul _ (r n).property.le]
    exact mul_le_mul_of_nonneg_left (Q.cost_le_actual (x n) b) (r n).property.le
  have hc (n : ℕ) (j : J) : (z n).1 j = (r n).val * ((H.symm (x n)).val (a j) : ℝ) := by
    rw [Q.cuff]
    rfl
  have hb (b : A₁) : ∃ C : ℝ≥0, ∀ n, (r n).val * ((H.symm (x n)).val b : ℝ) ≤ C := by
    obtain ⟨B,hB⟩ := (hlim b).bddAbove_range
    exact ⟨⟨max B 0,le_max_right _ _⟩,fun n => (hB (mem_range_self n)).trans (le_max_left _ _)⟩
  choose C hC using hb
  let U : T₁ × N₁ := (fun j => C (a j),C)
  have hm (n : ℕ) : z n ∈ Q.extendedGraph ⁻¹' Icc 0 U := by
    refine ⟨⟨?_,fun b => (Q.spectrum (z n) b).property⟩,⟨?_,fun b => (hl n b).trans (hC b n)⟩⟩
    · intro j
      exact mul_nonneg (r n).property.le ((x n).1 j).property.le
    · intro j
      exact (hc n j).le.trans (hC _ n)
  obtain ⟨⟨l,v⟩,_,u,hu,ht⟩ := ((Q.extendedGraph_proper F hF).isCompact_preimage
    (isCompact_Icc (a := 0) (b := U))).tendsto_subseq hm
  have he : l = fun j => (f (a j) : ℝ) := by
    funext j
    apply tendsto_nhds_unique (tendsto_pi_nhds.mp ht.fst_nhds j)
    exact ((hlim (a j)).comp hu.tendsto_atTop).congr' (Eventually.of_forall fun n => (hc (u n) j).symm)
  subst l
  refine ⟨u,v,hu,ht,fun b => ?_⟩
  change Q.q b _ ≤ (f b : ℝ)
  refine le_of_tendsto_of_tendsto (((Q.cost b).continuous.tendsto _).comp ht)
    ((hlim b).comp hu.tendsto_atTop) ?_
  exact Eventually.of_forall fun n => hl (u n) b

end PantsSublinearEstimate

end LowDimensionalTopology.Geometry.Teichmuller
