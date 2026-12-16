/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Pants.Rigidity

/-!
# Counting a trivalent pants gluing

Valence three and the cycle rank determine both Euler counts. Connectivity is
needed when the cycle rank is stated using natural-number subtraction; the
equivalent subtraction-free formula also gives an interface without it.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

universe u v w p

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Pants

namespace Diagram

/-- Each internal edge contributes twice and each free boundary once. -/
theorem sum_valence (D : Diagram.{u, v, w}) :
    (∑ v : D.Vertex, D.valence v) =
      2 * Fintype.card D.Edge + Fintype.card D.Boundary := by
  classical
  have hs : (∑ v : D.Vertex, ∑ e : D.Edge, if D.source e = v then (1 : ℕ) else 0) =
      Fintype.card D.Edge := by
    rw [Finset.sum_comm]
    simp [eq_comm]
  have ht : (∑ v : D.Vertex, ∑ e : D.Edge, if D.target e = v then (1 : ℕ) else 0) =
      Fintype.card D.Edge := by
    rw [Finset.sum_comm]
    simp [eq_comm]
  have hb : (∑ v : D.Vertex, ∑ b : D.Boundary, if D.attach b = v then (1 : ℕ) else 0) =
      Fintype.card D.Boundary := by
    rw [Finset.sum_comm]
    simp [eq_comm]
  unfold valence
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hs, ht, hb]
  omega

/-- The degree-sum formula for a trivalent graph with legs. -/
theorem three_mul_vertices (D : Diagram.{u, v, w}) (htrivalent : D.IsTrivalent) :
    3 * Fintype.card D.Vertex =
      2 * Fintype.card D.Edge + Fintype.card D.Boundary := by
  change ∀ v, D.valence v = 3 at htrivalent
  have hsum : (∑ v : D.Vertex, D.valence v) = 3 * Fintype.card D.Vertex := by
    simp [htrivalent, Nat.mul_comm]
  rw [← hsum, D.sum_valence]

/-- Subtraction-free cycle-rank data determine the pants Euler counts. -/
theorem hasType_of_rank_equation (D : Diagram.{u, v, w}) {g n : ℕ}
    (htrivalent : D.IsTrivalent) (hboundary : Fintype.card D.Boundary = n)
    (hrank : Fintype.card D.Edge + 1 = Fintype.card D.Vertex + g) :
    D.toGraph.HasType g n := by
  have hdegree := D.three_mul_vertices htrivalent
  rw [hboundary] at hdegree
  constructor <;> omega

/-- Connectivity removes the truncation in the natural-number cycle rank. -/
theorem hasType_of_cycleRank (D : Diagram.{u, v, w}) {g n : ℕ}
    (hconnected : D.toGraph.simple.Connected) (htrivalent : D.IsTrivalent)
    (hboundary : Fintype.card D.Boundary = n) (hrank : D.toGraph.cycleRank = g) :
    D.toGraph.HasType g n := by
  apply D.hasType_of_rank_equation htrivalent hboundary
  have hV := D.toGraph.vertices_le_nonloops_add_one hconnected
  have hE := D.toGraph.loopCount_add_nonloopCount
  unfold Graph.cycleRank at hrank
  omega

/-- The inputs needed to recognize an ordinary connected trivalent pants gluing. -/
theorem isPantsDiagram_of_cycleRank (D : Diagram.{u, v, w}) {g n : ℕ}
    (hconnected : D.toGraph.simple.Connected) (htrivalent : D.IsTrivalent)
    (hboundary : Fintype.card D.Boundary = n) (hrank : D.toGraph.cycleRank = g) :
    D.IsPantsDiagram g n :=
  ⟨hconnected, htrivalent,
    D.hasType_of_cycleRank hconnected htrivalent hboundary hrank, hboundary⟩

end Diagram

/-- Realizing all ordinary trivalent pants gluings realizes the explicit extremal one. -/
theorem realizesCanonical_of_realizes_diagrams {P : Type p}
    (graphs : P → Graph.{u, v}) {g n : ℕ} (hcomplexity : 5 ≤ 3 * g + n)
    (hrealizes : ∀ D : Diagram.{0, 0, 0}, D.IsPantsDiagram g n →
      ∃ p, Nonempty (D.toGraph.Iso (graphs p))) :
    RealizesCanonical graphs g n hcomplexity :=
  hrealizes (Diagram.maximal g n hcomplexity)
    (Diagram.maximal_isPantsDiagram g n hcomplexity)

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Pants
