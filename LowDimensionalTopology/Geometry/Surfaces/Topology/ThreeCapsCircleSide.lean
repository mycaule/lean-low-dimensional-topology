/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.External.LeanPool.GraphMinor.Surface.SphereDisc

/-! A circle in a sphere with three connected caps has a closed-disc side
meeting at most one cap. The selected disc and its boundary are the actual
Jordan side of the given circle. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces
open GraphMinor.Surface

/-- Connected sets avoiding the common boundary of two closed Jordan sides
lie wholly in one side and are disjoint from the other. -/
theorem preconnected_subset_jordan_side
    {S : Type*} [TopologicalSpace S] [T2Space S]
    {F D E C : Set S} (hD : IsClosedDisc D) (hE : IsClosedDisc E)
    (hcover : D ∪ E = univ) (hmeet : D ∩ E = F)
    (hC : IsPreconnected C) (hCF : Disjoint C F) :
    (C ⊆ D ∧ Disjoint C E) ∨ (C ⊆ E ∧ Disjoint C D) := by
  have hsub : C ⊆ Dᶜ ∪ Eᶜ := by
    intro x hx
    by_contra hn
    have hxDE : x ∈ D ∧ x ∈ E := by
      simpa only [mem_union, mem_compl_iff, not_or, not_not] using hn
    obtain ⟨hxD, hxE⟩ := hxDE
    exact Set.disjoint_left.mp hCF hx (hmeet ▸ ⟨hxD, hxE⟩)
  have hdis : Disjoint Dᶜ Eᶜ := by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.compl_union, hcover]
    simp
  rcases hC.subset_or_subset hD.isCompact.isClosed.isOpen_compl
      hE.isCompact.isClosed.isOpen_compl hdis hsub with hc | hc
  · right
    refine ⟨?_, Set.disjoint_left.mpr (fun x hx hxd => hc hx hxd)⟩
    intro x hx
    have hxU : x ∈ D ∪ E := hcover.symm ▸ Set.mem_univ x
    exact hxU.resolve_left (hc hx)
  · left
    refine ⟨?_, Set.disjoint_left.mpr (fun x hx hxe => hc hx hxe)⟩
    intro x hx
    have hxU : x ∈ D ∪ E := hcover.symm ▸ Set.mem_univ x
    exact hxU.resolve_right (hc hx)

/-- One actual closed-disc side of a circle misses two of any three connected
sets avoiding that circle. The possible remaining cap is explicitly labelled. -/
theorem sphere_circle_three_caps_side
    {S : Type*} [TopologicalSpace S] [T2Space S]
    (hS : IsSphere S) {F : Set S} (hF : IsOArc F)
    (C : Fin 3 → Set S) (hC : ∀ i, IsPreconnected (C i))
    (hCF : ∀ i, Disjoint (C i) F) :
    ∃ (D : Set S) (j : Fin 3), IsClosedDisc D ∧ discBd D = F ∧
      (∀ i, C i ⊆ D ∨ Disjoint (C i) D) ∧
      ∀ i, i ≠ j → Disjoint (C i) D := by
  obtain ⟨D, E, _hne, hD, hE, hbD, hbE, hcover, hmeet, _hc, _hu⟩ :=
    sphere_disc S hS F hF
  have hc (i : Fin 3) := preconnected_subset_jordan_side
    hD hE hcover hmeet (hC i) (hCF i)
  have hsplitD (i : Fin 3) : C i ⊆ D ∨ Disjoint (C i) D :=
    (hc i).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
  have hsplitE (i : Fin 3) : C i ⊆ E ∨ Disjoint (C i) E :=
    (hc i).elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
  rcases hc 0 with h0 | h0 <;> rcases hc 1 with h1 | h1 <;>
    rcases hc 2 with h2 | h2
  · refine ⟨E, 2, hE, hbE, hsplitE, ?_⟩
    intro i hi
    fin_cases i <;> simp_all
  · refine ⟨E, 2, hE, hbE, hsplitE, ?_⟩
    intro i hi
    fin_cases i <;> simp_all
  · refine ⟨E, 1, hE, hbE, hsplitE, ?_⟩
    intro i hi
    fin_cases i <;> simp_all
  · refine ⟨D, 0, hD, hbD, hsplitD, ?_⟩
    intro i hi
    fin_cases i <;> simp_all
  · refine ⟨E, 0, hE, hbE, hsplitE, ?_⟩
    intro i hi
    fin_cases i <;> simp_all
  · refine ⟨D, 1, hD, hbD, hsplitD, ?_⟩
    intro i hi
    fin_cases i <;> simp_all
  · refine ⟨D, 2, hD, hbD, hsplitD, ?_⟩
    intro i hi
    fin_cases i <;> simp_all
  · refine ⟨D, 2, hD, hbD, hsplitD, ?_⟩
    intro i hi
    fin_cases i <;> simp_all

end LowDimensionalTopology.Geometry.Surfaces
