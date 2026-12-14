/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.OriginalPositiveAnnularFullTurnOrientation
public import LowDimensionalTopology.Geometry.Surfaces.Topology.OriginalPositiveDehnTwistConstruction

/-!
# Original positive Dehn twists from positive annular neighborhoods

The actual full turn preserves orientation for every given positive annulus.
Existence of such a neighborhood remains the explicit geometric input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Surfaces

variable {X : Type} [TopologicalSpace X]

/-- The literal twist of the given positive annular neighborhood preserves
the original complex orientation, including the two boundary circles. -/
theorem OriginalPositiveAnnularNeighborhood.twist_orientationPreserving
    {R : ClosedRiemannSurface X} {c : Circle → X}
    (A : OriginalPositiveAnnularNeighborhood R c) :
    letI := R.toRiemannAtlas.toChartedSpace
    LiZhongQC.IsOrientationPreservingRS A.twist := by
  let := R.toRiemannAtlas.toChartedSpace
  change LiZhongQC.IsOrientationPreservingRS
    (dehnAmbientHomeomorph A.map A.closedEmbedding A.openInterior)
  exact positiveAnnularFullTurnOrientation R A.map A.closedEmbedding A.openInterior A.positive

/-- Positive annular neighborhoods supply the actual original Dehn twist,
its orientation, its literal coordinate formulas and its fixed boundary. -/
theorem exists_originalPositiveDehnTwist_of_positiveAnnularNeighborhoods
    (R : ClosedRiemannSurface X)
    (hAnnulus : Unproved.Surfaces.SimpleCirclePositiveAnnularNeighborhoods R)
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
  exists_originalPositiveDehnTwist R hAnnulus (positiveAnnularFullTurnOrientation R) c hc

end LowDimensionalTopology.Geometry.Surfaces
