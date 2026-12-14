/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedFiniteCompletedPants
public import LowDimensionalTopology.Geometry.Surfaces.Topology.ClosedRetainedConformalPresentation

/-! The compact boundaryless genus-at-least-two case of the original
finite-type and completed-pants equivalence. Both sides concern the same
original carrier, designated interior atlas and complete metric. The
general noncompact and retained-boundary statement remains separate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces

/-- The original finite conformal-type and completed-pants predicates are
equivalent on the unchanged compact boundaryless genus-at-least-two surface.
No global uniformization, reference cut or completed-pants premise is needed. -/
theorem OriginalCompleteGeodesicBoundaryMetric.finiteTypePantsEquivalence_of_closed_genus
    {X : Type} [TopologicalSpace X] {U : TopologicalSpace.Opens X} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A) (hB : (U : Set X)ᶜ = ∅)
    (R : ClosedRiemannSurface X) {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g) :
    HasFiniteRetainedConformalPresentation U A ↔ HasOriginalFiniteCompletedPants G := by
  let := R.compactSpace
  exact ⟨fun _ => G.hasOriginalFiniteCompletedPants_of_closed_genus hB R hg hgenus,
    fun _ => G.hasFiniteRetainedConformalPresentation_of_compact hB⟩

end LowDimensionalTopology.Geometry.Surfaces
