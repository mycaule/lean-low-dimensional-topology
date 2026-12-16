/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Finite dual graphs of pants decompositions

An edge retains its two ends, so that loops and parallel edges are allowed.
The underlying simple graph is used only for connectivity and a spanning-tree
bound. No conclusion about the number of loops is part of the input data.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

universe u v u' v'

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Pants

/-- A finite graph with unoriented geometric edges presented by two ends. -/
structure Graph where
  Vertex : Type u
  Edge : Type v
  vertexFintype : Fintype Vertex
  edgeFintype : Fintype Edge
  source : Edge → Vertex
  target : Edge → Vertex

attribute [instance] Graph.vertexFintype Graph.edgeFintype

namespace Graph

/-- Forget loops and identify parallel edges. -/
def simple (G : Graph) : SimpleGraph G.Vertex where
  Adj v w := v ≠ w ∧ ∃ e, (G.source e = v ∧ G.target e = w) ∨
    (G.source e = w ∧ G.target e = v)
  symm := ⟨by
    rintro v w ⟨h, e, he | he⟩
    · exact ⟨h.symm, e, Or.inr he⟩
    · exact ⟨h.symm, e, Or.inl he⟩⟩
  loopless := ⟨by intro v; simp⟩

/-- Edges whose two ends belong to the same pair of pants. -/
def IsLoop (G : Graph) (e : G.Edge) : Prop := G.source e = G.target e

/-- Number of loop edges, counted with their multiplicity. -/
def loopCount (G : Graph) : ℕ := by
  classical
  exact Fintype.card {e : G.Edge // G.IsLoop e}

/-- Number of edges joining distinct vertices. -/
def nonloopCount (G : Graph) : ℕ := by
  classical
  exact Fintype.card {e : G.Edge // ¬G.IsLoop e}

theorem loopCount_add_nonloopCount (G : Graph) :
    G.loopCount + G.nonloopCount = Fintype.card G.Edge := by
  classical
  unfold loopCount nonloopCount
  rw [Fintype.card_subtype_compl]
  exact Nat.add_sub_of_le (Fintype.card_subtype_le G.IsLoop)

theorem loopCount_eq_sum (G : Graph) :
    G.loopCount = ∑ e : G.Edge, if G.IsLoop e then 1 else 0 := by
  classical
  simp [loopCount, Fintype.card_subtype]

/-- Every edge of the simple graph comes from a nonloop geometric edge. -/
def nonloopToSimpleEdge (G : Graph) (e : {e : G.Edge // ¬G.IsLoop e}) :
    G.simple.edgeSet :=
  ⟨s(G.source e.1, G.target e.1), by
    exact (G.simple.mem_edgeSet).mpr ⟨e.2, e.1, Or.inl ⟨rfl, rfl⟩⟩⟩

theorem nonloopToSimpleEdge_surjective (G : Graph) :
    Function.Surjective G.nonloopToSimpleEdge := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ v w =>
    obtain ⟨hne, e, he | he⟩ := G.simple.mem_edgeSet.mp he
    · refine ⟨⟨e, ?_⟩, ?_⟩
      · simpa [IsLoop, he.1, he.2] using hne
      · apply Subtype.ext
        simp [nonloopToSimpleEdge, he.1, he.2]
    · refine ⟨⟨e, ?_⟩, ?_⟩
      · simpa [IsLoop, he.1, he.2] using hne.symm
      · apply Subtype.ext
        simp [nonloopToSimpleEdge, he.1, he.2, Sym2.eq_swap]

/-- A connected graph needs at least `|V|-1` nonloop edges. -/
theorem vertices_le_nonloops_add_one (G : Graph) (hc : G.simple.Connected) :
    Fintype.card G.Vertex ≤ G.nonloopCount + 1 := by
  classical
  let := Fintype.ofFinite G.simple.edgeSet
  have h := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  exact h.trans (Nat.add_le_add_right
    (Fintype.card_le_of_surjective _ G.nonloopToSimpleEdge_surjective) 1)

/-- The first Betti number of a finite connected multigraph. -/
def cycleRank (G : Graph) : ℕ := Fintype.card G.Edge + 1 - Fintype.card G.Vertex

theorem loopCount_le_cycleRank (G : Graph) (hc : G.simple.Connected) :
    G.loopCount ≤ G.cycleRank := by
  have h := G.vertices_le_nonloops_add_one hc
  have hsum := G.loopCount_add_nonloopCount
  unfold cycleRank
  omega

/-- The Euler counts of a pants decomposition, written without truncated subtraction. -/
structure HasType (G : Graph) (g n : ℕ) : Prop where
  vertices : Fintype.card G.Vertex + 2 = 2 * g + n
  edges : Fintype.card G.Edge + 3 = 3 * g + n

theorem cycleRank_eq_genus (G : Graph) {g n : ℕ} (ht : G.HasType g n) :
    G.cycleRank = g := by
  obtain ⟨hv, he⟩ := ht
  unfold cycleRank
  omega

theorem loopCount_le_genus (G : Graph) {g n : ℕ} (hc : G.simple.Connected)
    (ht : G.HasType g n) : G.loopCount ≤ g := by
  simpa [G.cycleRank_eq_genus ht] using G.loopCount_le_cycleRank hc

theorem two_le_vertices (G : Graph) {g n : ℕ} (ht : G.HasType g n)
    (hcomplexity : 5 ≤ 3 * g + n) : 2 ≤ Fintype.card G.Vertex := by
  obtain ⟨hv, he⟩ := ht
  omega

theorem exists_nonloop (G : Graph) {g n : ℕ} (hc : G.simple.Connected)
    (ht : G.HasType g n) (hcomplexity : 5 ≤ 3 * g + n) :
    ∃ e : G.Edge, ¬G.IsLoop e := by
  classical
  have hv := G.two_le_vertices ht hcomplexity
  have hb := G.vertices_le_nonloops_add_one hc
  have hn : 0 < G.nonloopCount := by omega
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card {e : G.Edge // ¬G.IsLoop e} from hn)
  exact ⟨e.1, e.2⟩

/-- An isomorphism may reverse the arbitrarily chosen order of either edge's ends. -/
structure Iso (G : Graph.{u, v}) (H : Graph.{u', v'}) where
  vertices : G.Vertex ≃ H.Vertex
  edges : G.Edge ≃ H.Edge
  ends : ∀ e,
    (H.source (edges e) = vertices (G.source e) ∧
      H.target (edges e) = vertices (G.target e)) ∨
    (H.source (edges e) = vertices (G.target e) ∧
      H.target (edges e) = vertices (G.source e))

namespace Iso

theorem isLoop_iff {G : Graph.{u, v}} {H : Graph.{u', v'}} (f : G.Iso H)
    (e : G.Edge) : H.IsLoop (f.edges e) ↔ G.IsLoop e := by
  rcases f.ends e with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · simp only [IsLoop, hs, ht, f.vertices.injective.eq_iff]
  · simp only [IsLoop, hs, ht, f.vertices.injective.eq_iff, eq_comm]

theorem loopCount_eq {G : Graph.{u, v}} {H : Graph.{u', v'}} (f : G.Iso H) :
    G.loopCount = H.loopCount := by
  classical
  unfold loopCount
  exact Fintype.card_congr (f.edges.subtypeEquiv (fun e => (f.isLoop_iff e).symm))

end Iso

end Graph

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Pants
