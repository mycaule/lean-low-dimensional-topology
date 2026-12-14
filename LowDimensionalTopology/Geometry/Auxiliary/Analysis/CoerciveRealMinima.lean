/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith

/-! # Properness and the unique minimum of coercive real length functions -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis

/-- A continuous real function whose bounded upper sublevels have bounded
real parameters is a proper map. -/
theorem isProperMap_of_upper_sublevel_bound (f : ℝ → ℝ) (hf : Continuous f)
    (hbound : ∀ K : ℝ, ∃ R : ℝ, ∀ s : ℝ, f s ≤ K → |s| ≤ R) :
    IsProperMap f := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hf, ?_⟩
  intro K hK
  obtain ⟨B, hB⟩ := hK.bddAbove
  obtain ⟨R, hR⟩ := hbound B
  apply isCompact_Icc.of_isClosed_subset (hK.isClosed.preimage hf)
  intro s hs
  exact abs_le.mp (hR s (hB hs))

/-- In particular, a fixed linear lower growth bound yields properness. -/
theorem isProperMap_of_abs_le_mul_add (f : ℝ → ℝ) (hf : Continuous f)
    (A B : ℝ) (hA : 0 ≤ A) (hbound : ∀ s : ℝ, |s| ≤ A * f s + B) :
    IsProperMap f := by
  apply isProperMap_of_upper_sublevel_bound f hf
  intro K
  refine ⟨A * K + B, ?_⟩
  intro s hs
  linarith [hbound s, mul_le_mul_of_nonneg_left hs hA]

/-- A nonnegative continuous proper strictly convex length has one global
minimizer. -/
theorem existsUnique_minimum_of_strictConvexOn_isProperMap (f : ℝ → ℝ)
    (hconv : StrictConvexOn ℝ univ f) (hproper : IsProperMap f)
    (hnonneg : ∀ s : ℝ, 0 ≤ f s) :
    ∃! s : ℝ, ∀ t : ℝ, f s ≤ f t := by
  have hcompact : IsCompact (f ⁻¹' Icc 0 (f 0)) := hproper.isCompact_preimage isCompact_Icc
  obtain ⟨s, hs, hmin⟩ := hcompact.exists_isMinOn
    ⟨0, hnonneg 0, le_rfl⟩ hproper.continuous.continuousOn
  have hsmin : ∀ t : ℝ, f s ≤ f t := by
    intro t
    by_cases ht : f t ≤ f 0
    · exact hmin ⟨hnonneg t, ht⟩
    · exact hs.2.trans (le_of_lt (lt_of_not_ge ht))
  refine ⟨s, hsmin, ?_⟩
  intro t ht
  exact hconv.eq_of_isMinOn (fun _ _ => ht _) (fun _ _ => hsmin _)
    (mem_univ t) (mem_univ s)

end LowDimensionalTopology.Geometry.Auxiliary.Analysis
