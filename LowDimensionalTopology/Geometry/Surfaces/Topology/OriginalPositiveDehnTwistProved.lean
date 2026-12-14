/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Uniformization.ClosedCircleAnnulus
public import LowDimensionalTopology.Geometry.Surfaces.Topology.TopologicalAnnularPositivity
public import LowDimensionalTopology.Geometry.Surfaces.Topology.OriginalPositiveDehnTwistOfAnnulus

/-! The specified Dehn twist exists for every embedded parametrized
circle in the original compact Riemann surface. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)

/-- The closed collar carries the specified parametrization and the
original complex orientation for an arbitrary topological Jordan circle. -/
theorem simpleCirclePositiveAnnularNeighborhoods_proved :
    Unproved.Surfaces.SimpleCirclePositiveAnnularNeighborhoods R := by
  intro c hc
  obtain ⟨e, he, ho, t, ht, hcore⟩ := R.hasClosedCircleAnnulus hc
  exact nonempty_positiveAnnularNeighborhood_of_closed_annulus R c e he ho t ht hcore

/-- The actual ambient full turn, with the required sign, its literal
action on all levels, and its fixed exterior and boundary circles. -/
theorem exists_originalPositiveDehnTwist_proved
    (c : Circle → X) (hc : Topology.IsEmbedding c) :
    letI := R.toRiemannAtlas.toChartedSpace
    ∃ A : OriginalPositiveAnnularNeighborhood R c,
      IsOriginalPositiveDehnTwistAbout R c A.twist ∧
      LiZhongQC.IsOrientationPreservingRS A.twist ∧
      (∀ (s : Circle) (t : unitInterval),
        A.twist (A.map (s, t)) = A.map (s * Circle.exp (2 * Real.pi * (t : ℝ)), t)) ∧
      (∀ x : X, x ∉ Set.range A.map → A.twist x = x) ∧
      (∀ s : Circle, A.twist (A.map (s, (0 : unitInterval))) = A.map (s, (0 : unitInterval))) ∧
      (∀ s : Circle, A.twist (A.map (s, (1 : unitInterval))) = A.map (s, (1 : unitInterval))) ∧
      (∀ s : Circle, A.twist (c s) = c (s * Circle.exp (2 * Real.pi * (A.coreHeight : ℝ)))) :=
  exists_originalPositiveDehnTwist_of_positiveAnnularNeighborhoods R
    (simpleCirclePositiveAnnularNeighborhoods_proved R) c hc


end LowDimensionalTopology.Geometry.Surfaces
