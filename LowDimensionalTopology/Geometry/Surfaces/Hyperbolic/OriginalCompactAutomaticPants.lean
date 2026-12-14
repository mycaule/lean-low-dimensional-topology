/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.ClosedHyperbolicExistence
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedFiniteTypePantsEquivalence
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedNegativeBetti

/-! The original completed-pants record and finite-type equivalence on a
compact boundaryless original metric. Its own actual hyperbolic model
supplies the native genus, with no separately specified complex structure. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- A compact boundaryless original hyperbolic metric supplies an actual
native topological genus at least two on its unchanged carrier. -/
theorem OriginalCompleteGeodesicBoundaryMetric.exists_topologicalGenus_ge_two_of_compact
    {X : Type} [TopologicalSpace X] [CompactSpace X]
    {U : TopologicalSpace.Opens X} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A) (hB : (U : Set X)ᶜ = ∅) :
    ∃ g : ℕ, 2 ≤ g ∧ HasTopologicalGenus X g := by
  obtain ⟨R, M, _hcomplete, _hforward, _hbackward, _hmetric⟩ :=
    G.exists_boundaryless_hyperbolic_model hB
  exact (ClosedRiemannSurface.ofRiemannSurface R).exists_hasGenus_ge_two_of_model M

/-- Every compact boundaryless original metric has the full original
finite completed-pants record. The same G, its distance and its atlas are
retained; all pieces, cuffs, both cut copies and projection fields are supplied. -/
theorem OriginalCompleteGeodesicBoundaryMetric.hasOriginalFiniteCompletedPants_of_compact
    {X : Type} [TopologicalSpace X] [CompactSpace X]
    {U : TopologicalSpace.Opens X} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A) (hB : (U : Set X)ᶜ = ∅) :
    HasOriginalFiniteCompletedPants G := by
  obtain ⟨R, M, _hcomplete, _hforward, _hbackward, _hmetric⟩ :=
    G.exists_boundaryless_hyperbolic_model hB
  let Rc := ClosedRiemannSurface.ofRiemannSurface R
  obtain ⟨g, hg, hgenus⟩ := Rc.exists_hasGenus_ge_two_of_model M
  exact G.hasOriginalFiniteCompletedPants_of_closed_genus hB Rc hg hgenus

/-- The original finite conformal-type and completed-pants predicates
are equivalent for every compact boundaryless original metric. -/
theorem OriginalCompleteGeodesicBoundaryMetric.finiteTypePantsEquivalence_of_compact
    {X : Type} [TopologicalSpace X] [CompactSpace X]
    {U : TopologicalSpace.Opens X} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A) (hB : (U : Set X)ᶜ = ∅) :
    HasFiniteRetainedConformalPresentation U A ↔ HasOriginalFiniteCompletedPants G := by
  exact ⟨fun _ => G.hasOriginalFiniteCompletedPants_of_compact hB,
    fun _ => G.hasFiniteRetainedConformalPresentation_of_compact hB⟩

/-- The actual rational Betti ranks of every compact boundaryless
original metric satisfy the original negative-Euler condition. -/
theorem OriginalCompleteGeodesicBoundaryMetric.negativeEulerBetti_of_compact
    {X : Type} [TopologicalSpace X] [CompactSpace X]
    {U : TopologicalSpace.Opens X} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A) (hB : (U : Set X)ᶜ = ∅) :
    OriginalNegativeEulerBetti X := by
  obtain ⟨R, M, _hcomplete, _hforward, _hbackward, _hmetric⟩ :=
    G.exists_boundaryless_hyperbolic_model hB
  let Rc := ClosedRiemannSurface.ofRiemannSurface R
  obtain ⟨g, hg, hgenus⟩ := Rc.exists_hasGenus_ge_two_of_model M
  exact G.negativeEulerBetti_of_closed_genus hB Rc hg hgenus

end LowDimensionalTopology.Geometry.Surfaces
