/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticGermAction

public import Mathlib.Algebra.Algebra.Subalgebra.Operations

/-! Finding an open subset on which a finite family identifies no distinct points. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal


variable {E H : Type*} [TopologicalSpace E] [T2Space E]

theorem exists_open_no_identifications (F : H → E → E) (s : Finset H)
    (U : Set E) (ho : IsOpen U) (hne : U.Nonempty) (hc : ∀ i, ContinuousOn (F i) U) :
    ∃ V : Set E, V ⊆ U ∧ IsOpen V ∧ V.Nonempty ∧
      ∀ i ∈ s, ∀ x ∈ V, F i x ∈ V → F i x = x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨U, Subset.rfl, ho, hne, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨V, hV, hv, hn, hh⟩ := ih
    by_cases he : ∀ x ∈ V, F i x = x
    · refine ⟨V, hV, hv, hn, ?_⟩
      intro j hj x hx h
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact he x hx
      exact hh _ hj _ hx h
    push Not at he
    obtain ⟨x, hx, hne'⟩ := he
    obtain ⟨A, B, ha, hb, hxa, hxb, hd⟩ := t2_separation hne'
    let W := V ∩ (B ∩ F i ⁻¹' A)
    have hw : W ∈ 𝓝 x :=
      inter_mem (hv.mem_nhds hx) (inter_mem (hb.mem_nhds hxb)
        (((hc i).continuousAt (ho.mem_nhds (hV hx))).preimage_mem_nhds (ha.mem_nhds hxa)))
    refine ⟨interior W, (interior_subset.trans inter_subset_left).trans hV, isOpen_interior,
      ⟨x, mem_interior_iff_mem_nhds.mpr hw⟩, ?_⟩
    intro j hj y hy hy'
    have hyw : y ∈ W := interior_subset hy
    have hyw' : F j y ∈ W := interior_subset hy'
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (Set.disjoint_left.mp hd hyw.2.2 hyw'.2.1).elim
    exact hh _ hj _ hyw.1 hyw'.1

end LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm
