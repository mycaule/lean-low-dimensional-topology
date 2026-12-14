/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FillingCellBoundary

/-! Connectedness of a finite filling graph in the original surface. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Teichmuller Mobius

/-- A finite complementary decomposition with connected frontiers cannot
separate the removed closed set into two disjoint nonempty closed subsets. -/
theorem preconnected_of_preconnected_complement_frontiers
    {X : Type} [TopologicalSpace X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    (L : Set (Set X)) (hK : IsClosed (⋃₀ L)) (hf : (geodesicComplementComponents L).Finite)
    (hb : ∀ P ∈ geodesicComplementComponents L, IsPreconnected (frontier P)) :
    IsPreconnected (⋃₀ L) := by
  classical
  let K := ⋃₀ L
  let J := geodesicComplementComponents L
  have ho (P : Set X) (hp : P ∈ J) : IsOpen P := by
    obtain ⟨x, _, rfl⟩ := hp
    exact hK.isOpen_compl.connectedComponentIn
  have hsub (P : Set X) (hp : P ∈ J) : P ⊆ Kᶜ := by
    obtain ⟨x, _, rfl⟩ := hp
    exact connectedComponentIn_subset _ _
  have hbd (P : Set X) (hp : P ∈ J) : frontier P ⊆ K := by
    obtain ⟨x, _, rfl⟩ := hp
    have h := frontier_connectedComponentIn_open_subset hK.isOpen_compl x
    rw [frontier_compl] at h
    exact h.trans (frontier_subset_closure.trans hK.closure_eq.subset)
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed hK).mpr
  intro A B ha hb' hcover hdis
  let pred (P : Set X) := frontier P ⊆ A
  have hcolor (P : Set X) (hp : P ∈ J) (hn : ¬ pred P) : frontier P ⊆ B :=
    ((isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_frontier).mp
      (hb P hp) A B ha hb' ((hbd P hp).trans hcover) hdis).resolve_left hn
  let side (T : Set X) (q : Set X → Prop) :=
    (K ∩ T) ∪ ⋃ P ∈ {P ∈ J | q P}, closure P
  have hclosed (T : Set X) (q) (h : IsClosed T) : IsClosed (side T q) :=
    (hK.inter h).union ((hf.sep q).isClosed_biUnion (fun _ _ => isClosed_closure))
  have hmem (T : Set X) (q : Set X → Prop) (hc : ∀ P ∈ J, q P → frontier P ⊆ T)
      (x : X) (hx : x ∈ side T q) :
      (x ∈ K ∧ x ∈ T) ∨ (x ∉ K ∧ q (connectedComponentIn Kᶜ x)) := by
    rcases hx with h | h
    · exact Or.inl h
    obtain ⟨P, ⟨hP, hq⟩, hxP⟩ := mem_iUnion₂.mp h
    by_cases h : x ∈ P
    · have hx' := hsub P hP h
      obtain ⟨y, _, rfl⟩ := hP
      exact Or.inr ⟨hx', (connectedComponentIn_eq h) ▸ hq⟩
    · have hF : x ∈ frontier P := ⟨hxP, fun hi => h (interior_subset hi)⟩
      exact Or.inl ⟨hbd P hP hF, hc P hP hq hF⟩
  let q := fun P => ¬ pred P
  have hU : (univ : Set X) ⊆ side A pred ∪ side B q := by
    intro x _
    by_cases hx : x ∈ K
    · exact (hcover hx).imp (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inl ⟨hx, h⟩)
    let P := connectedComponentIn Kᶜ x
    have hp : P ∈ J := ⟨x, hx, rfl⟩
    have hxp : x ∈ closure P := subset_closure (mem_connectedComponentIn hx)
    exact (Classical.em (pred P)).imp
      (fun h => Or.inr (mem_iUnion₂.mpr ⟨P, ⟨hp, h⟩, hxp⟩))
      (fun h => Or.inr (mem_iUnion₂.mpr ⟨P, ⟨hp, h⟩, hxp⟩))
  have hA := hmem A pred (fun _ _ h => h)
  have hB := hmem B q hcolor
  have hd : Disjoint (side A pred) (side B q) := by
    apply disjoint_left.mpr
    intro x h₁ h₂
    rcases hA x h₁ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases hB x h₂ with ⟨k, k'⟩ | ⟨k, k'⟩
    · exact disjoint_left.mp hdis h' k'
    · exact k h
    · exact h k
    · exact k' h'
  exact ((isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_univ).mp
    isPreconnected_univ _ _ (hclosed A pred ha) (hclosed B q hb') hU hd).imp
      (fun h x hx => ((hA x (h (mem_univ x))).resolve_right (fun hh => hh.1 hx)).2)
      (fun h x hx => ((hB x (h (mem_univ x))).resolve_right (fun hh => hh.1 hx)).2)

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
  (M : HyperbolicSurfaceModel R.toRiemannSurface) (L : Finset (Set X))
  (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
    Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
  (hno : ∀ c : EssentialSimpleCircle X, ¬ range c.val ⊆ (⋃₀ (L : Set (Set X)))ᶜ)

include hgeo hno

/-- In particular the finite filling geodesics have a connected union. -/
theorem HyperbolicSurfaceModel.preconnected_filling_graph :
    IsPreconnected (⋃₀ (L : Set (Set X))) := by
  let := R.t2Space
  let := R.connectedSpace
  let := R.toRiemannAtlas.locallyPathConnectedSpace
  have hK : IsClosed (⋃₀ (L : Set (Set X))) := (L.finite_toSet.isCompact_sUnion (by
    intro T hT
    obtain ⟨q, _, rfl⟩ := hgeo T hT
    exact q.isCompact_trace)).isClosed
  exact preconnected_of_preconnected_complement_frontiers _ hK
    (M.finite_intersecting_geodesicComplementComponents L hgeo)
    (M.filling_piece_frontier_preconnected R L hgeo hno)

end LowDimensionalTopology.Geometry.Surfaces
