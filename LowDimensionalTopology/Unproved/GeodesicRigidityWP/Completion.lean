module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.FiniteType
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Strata
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Pants.Rigidity

/-!
# The augmented Teichmüller space, its maximally noded points and edge strata

The statement records only the local part of the stratification used here.
Wolpert (2003), Section 2 and Theorem 13, supplies the multicurve description
and the open-segment recognition of strata. The dual diagrams also use the
usual gluing classification of topological pants decompositions, including
loops, parallel edges and labelled free boundaries. Brock–Margalit (2007),
Sections 2 and 3, identify the restricted metrics on the open strata.
-/

@[expose] public section
noncomputable section

open scoped Manifold ContDiff
open UniformSpace LowDimensionalTopology.Geometry.GeodesicRigidityWP

namespace LowDimensionalTopology.Unproved.GeodesicRigidityWP

variable {E T A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MetricSpace T] [ChartedSpace E T] [IsManifold 𝓘(ℝ, E) ∞ T]
  [MetricSpace A] [ChartedSpace ℂ A] [IsManifold 𝓘(ℝ, ℂ) ∞ A]
  [MetricSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℝ, ℂ) ∞ B]

/-- At every singleton piece of the metric completion there is a connected
trivalent dual graph. All topological types occur. Its edge subsets describe
the incident strata with their frontier order. The model is determined by
whether the two sides of an edge lie on the same pair of pants. This asserts
no correspondence between two ambient completions. -/
def WolpertBrockMargalitStrata {g n : ℕ} (_W : WP E T g n)
    (_torus : WP ℂ A 1 1) (_sphere : WP ℂ B 0 4) : Prop :=
  ∃ (D : Node (Completion T) → Pants.Diagram.{0,0,0})
    (L : ∀ p, Link p.val (D p).Edge),
    (∀ p, (D p).simple.Connected ∧ (D p).IsTrivalent ∧
      Fintype.card (D p).Boundary = n ∧ (D p).cycleRank = g) ∧
    (∀ d : Pants.Diagram.{0,0,0}, d.IsPantsDiagram g n →
      ∃ p, Nonempty (d.toGraph.Iso (D p).toGraph)) ∧
    ∀ p (e : (D p).Edge),
      ((D p).IsLoop e → Nonempty (A ≃ᵢ (L p).stratum e)) ∧
      (¬(D p).IsLoop e → Nonempty (B ≃ᵢ (L p).stratum e))

end LowDimensionalTopology.Unproved.GeodesicRigidityWP
