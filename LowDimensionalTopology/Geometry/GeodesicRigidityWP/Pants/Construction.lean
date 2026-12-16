/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Pants.Graph
public import Mathlib.Data.Fintype.Sum

/-!
# Explicit trivalent pants diagrams with the maximum possible number of loops

The two elementary constructions attach a pair of pants at a free boundary,
or attach a pair of pants with two of its boundaries glued to one another.
They record actual endpoints and free boundaries, including valence three.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

universe u v w

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Pants

/-- A graph with free boundary circles (legs) attached to its vertices. -/
structure Diagram extends Graph.{u, v} where
  Boundary : Type w
  boundaryFintype : Fintype Boundary
  attach : Boundary → Vertex

attribute [instance] Diagram.boundaryFintype

namespace Diagram

/-- A loop contributes two incidences; an unglued boundary contributes one. -/
def valence (D : Diagram) (v : D.Vertex) : ℕ := by
  classical
  exact (∑ e : D.Edge, if D.source e = v then 1 else 0) +
    (∑ e : D.Edge, if D.target e = v then 1 else 0) +
    ∑ b : D.Boundary, if D.attach b = v then 1 else 0

/-- Every vertex represents one pair of pants, with exactly three boundaries. -/
def IsTrivalent (D : Diagram) : Prop := ∀ v, D.valence v = 3

/-- Attach a fresh pair of pants at the boundary `b`. -/
def addPant (D : Diagram) (b : D.Boundary) : Diagram where
  Vertex := D.Vertex ⊕ Unit
  Edge := D.Edge ⊕ Unit
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  source := Sum.elim (Sum.inl ∘ D.source) (fun _ => Sum.inl (D.attach b))
  target := Sum.elim (Sum.inl ∘ D.target) Sum.inr
  Boundary := {x : D.Boundary // x ≠ b} ⊕ Bool
  boundaryFintype := by classical exact inferInstance
  attach := Sum.elim (fun x => Sum.inl (D.attach x.1)) (fun _ => Sum.inr ())

/-- Attach a one-holed torus, represented by one pant and one loop. -/
def addHandle (D : Diagram) (b : D.Boundary) : Diagram where
  Vertex := D.Vertex ⊕ Unit
  Edge := D.Edge ⊕ Bool
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  source := Sum.elim (Sum.inl ∘ D.source)
    (fun x => if x then Sum.inr () else Sum.inl (D.attach b))
  target := Sum.elim (Sum.inl ∘ D.target) (fun _ => Sum.inr ())
  Boundary := {x : D.Boundary // x ≠ b}
  boundaryFintype := by classical exact inferInstance
  attach := fun x => Sum.inl (D.attach x.1)

theorem valence_addPant_old (D : Diagram) (b : D.Boundary) (v : D.Vertex) :
    (D.addPant b).valence (Sum.inl v) = D.valence v := by
  classical
  have hb := Fintype.sum_eq_add_sum_subtype_ne
    (fun x : D.Boundary => if D.attach x = v then (1 : ℕ) else 0) b
  dsimp only [valence, addPant]
  simp [Fintype.sum_sum_type] at *
  omega

theorem valence_addPant_new (D : Diagram) (b : D.Boundary) :
    (D.addPant b).valence (Sum.inr ()) = 3 := by
  classical
  dsimp only [valence, addPant]
  simp [Fintype.sum_sum_type]

theorem trivalent_addPant (D : Diagram) (b : D.Boundary) (h : D.IsTrivalent) :
    (D.addPant b).IsTrivalent := by
  rintro (v | ⟨⟩)
  · simpa [valence_addPant_old] using h v
  · exact D.valence_addPant_new b

theorem valence_addHandle_old (D : Diagram) (b : D.Boundary) (v : D.Vertex) :
    (D.addHandle b).valence (Sum.inl v) = D.valence v := by
  classical
  have hb := Fintype.sum_eq_add_sum_subtype_ne
    (fun x : D.Boundary => if D.attach x = v then (1 : ℕ) else 0) b
  dsimp only [valence, addHandle]
  simp [Fintype.sum_sum_type] at *
  omega

theorem valence_addHandle_new (D : Diagram) (b : D.Boundary) :
    (D.addHandle b).valence (Sum.inr ()) = 3 := by
  classical
  dsimp only [valence, addHandle]
  simp [Fintype.sum_sum_type]

theorem trivalent_addHandle (D : Diagram) (b : D.Boundary) (h : D.IsTrivalent) :
    (D.addHandle b).IsTrivalent := by
  rintro (v | ⟨⟩)
  · simpa [valence_addHandle_old] using h v
  · exact D.valence_addHandle_new b

theorem card_boundary_compl (D : Diagram) (b : D.Boundary) :
    Fintype.card (D.addHandle b).Boundary + 1 = Fintype.card D.Boundary := by
  classical
  change Fintype.card {x : D.Boundary // x ≠ b} + 1 = Fintype.card D.Boundary
  simpa only [Fintype.card_option] using Fintype.card_congr (Equiv.optionSubtypeNe b)

theorem card_addPant_vertices (D : Diagram) (b : D.Boundary) :
    Fintype.card (D.addPant b).Vertex = Fintype.card D.Vertex + 1 := by
  change Fintype.card (D.Vertex ⊕ Unit) = Fintype.card D.Vertex + 1
  simp

theorem card_addPant_edges (D : Diagram) (b : D.Boundary) :
    Fintype.card (D.addPant b).Edge = Fintype.card D.Edge + 1 := by
  change Fintype.card (D.Edge ⊕ Unit) = Fintype.card D.Edge + 1
  simp

theorem card_addPant_boundary (D : Diagram) (b : D.Boundary) :
    Fintype.card (D.addPant b).Boundary = Fintype.card D.Boundary + 1 := by
  classical
  have hb := D.card_boundary_compl b
  change Fintype.card {x : D.Boundary // x ≠ b} + 1 = Fintype.card D.Boundary at hb
  change Fintype.card ({x : D.Boundary // x ≠ b} ⊕ Bool) = Fintype.card D.Boundary + 1
  rw [Fintype.card_sum, Fintype.card_bool]
  omega

theorem card_addHandle_vertices (D : Diagram) (b : D.Boundary) :
    Fintype.card (D.addHandle b).Vertex = Fintype.card D.Vertex + 1 := by
  change Fintype.card (D.Vertex ⊕ Unit) = Fintype.card D.Vertex + 1
  simp

theorem card_addHandle_edges (D : Diagram) (b : D.Boundary) :
    Fintype.card (D.addHandle b).Edge = Fintype.card D.Edge + 2 := by
  change Fintype.card (D.Edge ⊕ Bool) = Fintype.card D.Edge + 2
  simp

theorem card_addHandle_boundary (D : Diagram) (b : D.Boundary) :
    Fintype.card (D.addHandle b).Boundary + 1 = Fintype.card D.Boundary := by
  classical
  exact D.card_boundary_compl b

theorem loops_addPant (D : Diagram) (b : D.Boundary) :
    (D.addPant b).toGraph.loopCount = D.toGraph.loopCount := by
  classical
  rw [Graph.loopCount_eq_sum, Graph.loopCount_eq_sum]
  change (∑ e : D.Edge ⊕ Unit, if (D.addPant b).toGraph.IsLoop e then 1 else 0) =
    ∑ e : D.Edge, if D.source e = D.target e then 1 else 0
  simp [Fintype.sum_sum_type, Graph.IsLoop, addPant]

theorem loops_addHandle (D : Diagram) (b : D.Boundary) :
    (D.addHandle b).toGraph.loopCount = D.toGraph.loopCount + 1 := by
  classical
  rw [Graph.loopCount_eq_sum, Graph.loopCount_eq_sum]
  change (∑ e : D.Edge ⊕ Bool, if (D.addHandle b).toGraph.IsLoop e then 1 else 0) =
    (∑ e : D.Edge, if D.source e = D.target e then 1 else 0) + 1
  simp [Fintype.sum_sum_type, Graph.IsLoop, addHandle]

def addPantHom (D : Diagram) (b : D.Boundary) :
    D.toGraph.simple →g (D.addPant b).toGraph.simple where
  toFun := Sum.inl
  map_rel' := by
    rintro v w ⟨hne, e, he | he⟩
    · refine ⟨fun h => hne (Sum.inl.inj h), Sum.inl e, Or.inl ?_⟩
      simpa [addPant] using he
    · refine ⟨fun h => hne (Sum.inl.inj h), Sum.inl e, Or.inr ?_⟩
      simpa [addPant] using he

def addHandleHom (D : Diagram) (b : D.Boundary) :
    D.toGraph.simple →g (D.addHandle b).toGraph.simple where
  toFun := Sum.inl
  map_rel' := by
    rintro v w ⟨hne, e, he | he⟩
    · refine ⟨fun h => hne (Sum.inl.inj h), Sum.inl e, Or.inl ?_⟩
      simpa [addHandle] using he
    · refine ⟨fun h => hne (Sum.inl.inj h), Sum.inl e, Or.inr ?_⟩
      simpa [addHandle] using he

private theorem connected_extension {V : Type*} {G : SimpleGraph V}
    {H : SimpleGraph (V ⊕ Unit)} (f : G →g H) (hf : ∀ v, f v = Sum.inl v)
    (hc : G.Connected) (b : V) (hb : H.Adj (Sum.inl b) (Sum.inr ())) : H.Connected := by
  apply (H.connected_iff_exists_forall_reachable).mpr
  refine ⟨Sum.inr (), ?_⟩
  rintro (v | ⟨⟩)
  · exact hb.symm.reachable.trans (by simpa [hf] using (hc b v).map f)
  · exact SimpleGraph.Reachable.rfl

theorem connected_addPant (D : Diagram) (b : D.Boundary)
    (hc : D.toGraph.simple.Connected) : (D.addPant b).toGraph.simple.Connected := by
  apply connected_extension (D.addPantHom b) (fun _ => rfl) hc (D.attach b)
  exact ⟨Sum.inl_ne_inr, Sum.inr (), Or.inl ⟨rfl, rfl⟩⟩

theorem connected_addHandle (D : Diagram) (b : D.Boundary)
    (hc : D.toGraph.simple.Connected) : (D.addHandle b).toGraph.simple.Connected := by
  apply connected_extension (D.addHandleHom b) (fun _ => rfl) hc (D.attach b)
  exact ⟨Sum.inl_ne_inr, Sum.inr false, Or.inl ⟨rfl, rfl⟩⟩

/-- The single pair of pants, with its three free boundaries. -/
def pant : Diagram.{0, 0, 0} where
  Vertex := Unit
  Edge := Empty
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  source := Empty.elim
  target := Empty.elim
  Boundary := Fin 3
  boundaryFintype := inferInstance
  attach := fun _ => ()

theorem pant_trivalent : pant.IsTrivalent := by
  intro v
  cases v
  dsimp only [valence, pant]
  simp

theorem pant_connected : pant.toGraph.simple.Connected := by
  apply (pant.toGraph.simple.connected_iff_exists_forall_reachable).mpr
  exact ⟨(), fun _ => SimpleGraph.Reachable.rfl⟩

theorem pant_counts :
    Fintype.card pant.Vertex = 1 ∧ Fintype.card pant.Edge = 0 ∧
      Fintype.card pant.Boundary = 3 ∧ pant.toGraph.loopCount = 0 := by
  change Fintype.card Unit = 1 ∧ Fintype.card Empty = 0 ∧
    Fintype.card (Fin 3) = 3 ∧ _
  simp only [Fintype.card_unique, Fintype.card_empty, Fintype.card_fin,
    true_and]
  rw [Graph.loopCount_eq_sum]
  change (∑ e : Empty, _) = 0
  simp

/-- The combinatorial data of a decomposition of a surface of type `(g,n)`. -/
structure IsPantsDiagram (D : Diagram) (g n : ℕ) : Prop where
  connected : D.toGraph.simple.Connected
  trivalent : D.IsTrivalent
  type : D.toGraph.HasType g n
  boundaries : Fintype.card D.Boundary = n

theorem IsPantsDiagram.addPant {D : Diagram} {g n : ℕ}
    (h : D.IsPantsDiagram g n) (b : D.Boundary) :
    (D.addPant b).IsPantsDiagram g (n + 1) := by
  refine ⟨D.connected_addPant b h.connected, D.trivalent_addPant b h.trivalent, ?_, ?_⟩
  · constructor
    · rw [D.card_addPant_vertices b]
      have hv := h.type.vertices
      omega
    · rw [D.card_addPant_edges b]
      have he := h.type.edges
      omega
  · rw [D.card_addPant_boundary b, h.boundaries]

theorem IsPantsDiagram.addHandle {D : Diagram} {g n : ℕ}
    (h : D.IsPantsDiagram g (n + 1)) (b : D.Boundary) :
    (D.addHandle b).IsPantsDiagram (g + 1) n := by
  refine ⟨D.connected_addHandle b h.connected, D.trivalent_addHandle b h.trivalent, ?_, ?_⟩
  · constructor
    · rw [D.card_addHandle_vertices b]
      have hv := h.type.vertices
      omega
    · rw [D.card_addHandle_edges b]
      have he := h.type.edges
      omega
  · have hb := D.card_addHandle_boundary b
    rw [h.boundaries] at hb
    omega

theorem pant_isPantsDiagram : pant.IsPantsDiagram 0 3 := by
  obtain ⟨hv, he, hb, _⟩ := pant_counts
  exact ⟨pant_connected, pant_trivalent, ⟨by omega, by omega⟩, hb⟩

/-- A sphere assembled from a chain of `k+1` pants. -/
theorem exists_sphere (k : ℕ) : ∃ D : Diagram.{0, 0, 0},
    D.IsPantsDiagram 0 (k + 3) ∧ D.toGraph.loopCount = 0 := by
  induction k with
  | zero => exact ⟨pant, pant_isPantsDiagram, pant_counts.2.2.2⟩
  | succ k ih =>
    obtain ⟨D, hD, hloops⟩ := ih
    have hb : 0 < Fintype.card D.Boundary := by rw [hD.boundaries]; omega
    obtain ⟨b⟩ := Fintype.card_pos_iff.mp hb
    refine ⟨D.addPant b, ?_, ?_⟩
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hD.addPant b
    · rw [D.loops_addPant b, hloops]

/-- Starting from a sphere with `g+n` holes, replace `g` holes by one-holed tori. -/
theorem exists_maximal_of_three_le_sum (g n : ℕ) (h : 3 ≤ g + n) :
    ∃ D : Diagram.{0, 0, 0}, D.IsPantsDiagram g n ∧ D.toGraph.loopCount = g := by
  induction g generalizing n with
  | zero =>
    obtain ⟨D, hD, hloops⟩ := exists_sphere (n - 3)
    have hn : n - 3 + 3 = n := by omega
    rw [hn] at hD
    exact ⟨D, hD, hloops⟩
  | succ g ih =>
    obtain ⟨D, hD, hloops⟩ := ih (n + 1) (by omega)
    have hb : 0 < Fintype.card D.Boundary := by rw [hD.boundaries]; omega
    obtain ⟨b⟩ := Fintype.card_pos_iff.mp hb
    exact ⟨D.addHandle b, hD.addHandle b, by rw [D.loops_addHandle b, hloops]⟩

/-- Two one-holed tori glued along their remaining boundaries. -/
def dumbbell : Diagram.{0, 0, 0} where
  Vertex := Bool
  Edge := Bool ⊕ Unit
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  source := Sum.elim id (fun _ => false)
  target := Sum.elim id (fun _ => true)
  Boundary := Empty
  boundaryFintype := inferInstance
  attach := Empty.elim

theorem dumbbell_trivalent : dumbbell.IsTrivalent := by
  intro v
  cases v <;> (dsimp only [valence, dumbbell]; simp [Fintype.sum_sum_type])

theorem dumbbell_connected : dumbbell.toGraph.simple.Connected := by
  apply (dumbbell.toGraph.simple.connected_iff_exists_forall_reachable).mpr
  refine ⟨false, ?_⟩
  rintro (⟨⟩ | ⟨⟩)
  · exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable ⟨Bool.false_ne_true, Sum.inr (), Or.inl ⟨rfl, rfl⟩⟩

theorem dumbbell_counts :
    Fintype.card dumbbell.Vertex = 2 ∧ Fintype.card dumbbell.Edge = 3 ∧
      Fintype.card dumbbell.Boundary = 0 ∧ dumbbell.toGraph.loopCount = 2 := by
  classical
  change Fintype.card Bool = 2 ∧ Fintype.card (Bool ⊕ Unit) = 3 ∧
    Fintype.card Empty = 0 ∧ _
  simp only [Fintype.card_bool, Fintype.card_sum, Fintype.card_unique,
    Fintype.card_empty, true_and]
  rw [Graph.loopCount_eq_sum]
  change (∑ e : Bool ⊕ Unit, if dumbbell.toGraph.IsLoop e then 1 else 0) = 2
  simp [Fintype.sum_sum_type, Graph.IsLoop, dumbbell]

theorem dumbbell_isPantsDiagram : dumbbell.IsPantsDiagram 2 0 := by
  obtain ⟨hv, he, hb, _⟩ := dumbbell_counts
  exact ⟨dumbbell_connected, dumbbell_trivalent, ⟨by omega, by omega⟩, hb⟩

/-- The explicit trivalent construction realizes exactly `g` loops in every allowed type. -/
theorem exists_maximal (g n : ℕ) (hcomplexity : 5 ≤ 3 * g + n) :
    ∃ D : Diagram.{0, 0, 0}, D.IsPantsDiagram g n ∧ D.toGraph.loopCount = g := by
  by_cases h : 3 ≤ g + n
  · exact exists_maximal_of_three_le_sum g n h
  · have hg : g = 2 := by omega
    have hn : n = 0 := by omega
    subst g n
    exact ⟨dumbbell, dumbbell_isPantsDiagram, dumbbell_counts.2.2.2⟩

/-- A fixed concrete pants diagram; only its topological realization remains external. -/
def maximal (g n : ℕ) (hcomplexity : 5 ≤ 3 * g + n) : Diagram.{0, 0, 0} :=
  (exists_maximal g n hcomplexity).choose

theorem maximal_isPantsDiagram (g n : ℕ) (hcomplexity : 5 ≤ 3 * g + n) :
    (maximal g n hcomplexity).IsPantsDiagram g n :=
  (exists_maximal g n hcomplexity).choose_spec.1

theorem maximal_loopCount (g n : ℕ) (hcomplexity : 5 ≤ 3 * g + n) :
    (maximal g n hcomplexity).toGraph.loopCount = g :=
  (exists_maximal g n hcomplexity).choose_spec.2

end Diagram

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Pants
