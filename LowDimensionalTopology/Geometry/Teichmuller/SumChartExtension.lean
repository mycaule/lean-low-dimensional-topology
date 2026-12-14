/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! Gluing embeddings across a common limiting stratum via the neighborhood filters. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
namespace LowDimensionalTopology.Geometry.Teichmuller


variable {A B X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem empty_comap_of_notMem_closure {f : A → X} {x : X}
    (h : x ∉ closure (range f)) : comap f (𝓝 x) = ⊥ := by
  apply not_neBot.mp
  intro hn
  exact h (mem_closure_of_tendsto (tendsto_comap (f := f) (x := 𝓝 x))
    (Eventually.of_forall fun t => mem_range_self t))

private theorem homeomorph_ranges_of_equal_filters (f : A → X) (g : A → Y)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (he : ∀ a, comap f (𝓝 (f a)) = comap g (𝓝 (g a))) :
    ∃ H : range f ≃ₜ range g, ∀ a, (H ⟨f a, mem_range_self a⟩).val = g a := by
  let : TopologicalSpace A := .induced f inferInstance
  have hf' : IsEmbedding f := .induced hf
  have hg' : IsEmbedding g := ⟨isInducing_iff_nhds.mpr fun a =>
    (hf'.isInducing.nhds_eq_comap a).trans (he a), hg⟩
  refine ⟨hf'.toHomeomorph.symm.trans hg'.toHomeomorph, ?_⟩
  intro a
  simp only [Homeomorph.trans_apply, hf'.toHomeomorph_symm_apply, hg'.toHomeomorph_apply_coe]

variable [TopologicalSpace A] [TopologicalSpace B]

/-- Two disjoint pairs of embeddings have homeomorphic unions if they have
the same approach filters from the open piece to each new point. The filters
record both directions of continuity without any first-countability assumption. -/
theorem homeomorph_unions_of_matching_limits
    {f : A → X} {g : A → Y} {u : B → X} {v : B → Y}
    (hf : IsEmbedding f) (hg : IsEmbedding g) (hu : IsEmbedding u) (hv : IsEmbedding v)
    (hfu : ∀ a, f a ∉ closure (range u)) (hgv : ∀ a, g a ∉ closure (range v))
    (he : ∀ b (l : Filter A), Tendsto f l (𝓝 (u b)) ↔ Tendsto g l (𝓝 (v b))) :
    ∃ H : (range f ∪ range u : Set X) ≃ₜ (range g ∪ range v : Set Y),
      (∀ a, (H ⟨f a, Or.inl (mem_range_self a)⟩).val = g a) ∧
      (∀ b, (H ⟨u b, Or.inr (mem_range_self b)⟩).val = v b) := by
  have hf' := hf.injective.sumElim hu.injective (fun a b h =>
    hfu a (h.symm ▸ subset_closure (mem_range_self b)))
  have hg' := hg.injective.sumElim hv.injective (fun a b h =>
    hgv a (h.symm ▸ subset_closure (mem_range_self b)))
  have hh (z : A ⊕ B) :
      comap (Sum.elim f u) (𝓝 (Sum.elim f u z)) = comap (Sum.elim g v) (𝓝 (Sum.elim g v z)) := by
    rw [comap_sumElim_eq, comap_sumElim_eq]
    cases z with
    | inl a =>
      simp only [Sum.elim_inl, ← hf.isInducing.nhds_eq_comap, ← hg.isInducing.nhds_eq_comap,
        empty_comap_of_notMem_closure (hfu a), empty_comap_of_notMem_closure (hgv a)]
    | inr b =>
      have hc : comap f (𝓝 (u b)) = comap g (𝓝 (v b)) := le_antisymm
        ((he b _).mp tendsto_comap).le_comap ((he b _).mpr tendsto_comap).le_comap
      simp only [Sum.elim_inr, ← hu.isInducing.nhds_eq_comap, ← hv.isInducing.nhds_eq_comap, hc]
  obtain ⟨H, hH⟩ := homeomorph_ranges_of_equal_filters _ _ hf' hg' hh
  have h₁ : range f ∪ range u = range (Sum.elim f u) := by
    ext
    simp
  have h₂ : range (Sum.elim g v) = range g ∪ range v := by
    ext
    simp
  exact ⟨(Homeomorph.setCongr h₁).trans (H.trans (Homeomorph.setCongr h₂)),
    fun a => hH (.inl a), fun b => hH (.inr b)⟩

end LowDimensionalTopology.Geometry.Teichmuller
