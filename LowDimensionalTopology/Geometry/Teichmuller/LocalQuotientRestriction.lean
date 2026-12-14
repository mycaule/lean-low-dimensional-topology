/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticGermAction

public import Mathlib.Algebra.Algebra.Subalgebra.Operations

/-! Restriction of a projection with exact neighborhood images to an open set. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal


variable {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
   {P : E → M} {V : Set E}

theorem open_image_quotient (hV : IsOpen V) (h : ∀ x ∈ V, map P (𝓝 x) = 𝓝 (P x)) :
    IsOpen (P '' V) ∧ IsOpenQuotientMap (fun x : V =>
      (⟨P x, mem_image_of_mem _ x.property⟩ : P '' V)) := by
  let g : V → M := P ∘ Subtype.val
  have hg (x : V) : map g (𝓝 x) = 𝓝 (g x) := by
    rw [show g = _ from rfl, ← map_map, hV.isOpenEmbedding_subtypeVal.map_nhds_eq]
    exact h x x.property
  have ho := IsOpenMap.of_nhds_le (fun x => (hg x).ge)
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).le
  have him : P '' V = range g := by
    ext y
    exact ⟨fun ⟨x, hx, he⟩ => ⟨⟨x, hx⟩, he⟩, fun ⟨x, he⟩ => ⟨x, x.property, he⟩⟩
  refine ⟨him.symm ▸ ho.isOpen_range, ?_, hc.subtype_mk _, ho.codRestrict _⟩
  rintro ⟨y, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

end LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm
