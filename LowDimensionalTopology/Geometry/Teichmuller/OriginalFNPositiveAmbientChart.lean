/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.OriginalPositiveSphereChart
public import LowDimensionalTopology.Geometry.Surfaces.Topology.OpenPartialLocalOrientation

/-! Positive ambient coordinates retain the actual source inclusion and the
canonical local complex orientation of the original surface. The comparison
chart need only be topological: its actual positive sphere square supplies
its sign. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped OnePoint
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces TauCeti

/-- Positivity of the actual ambient chart, on its whole genuine source. -/
def PositiveRiemannAmbientChart
    {X : Type} [TopologicalSpace X] (R : RiemannSurface X)
    (Φ : OpenPartialHomeomorph X ℂ) : Prop :=
  let := R.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  ∀ x : Φ.source,
    Φ.isOpenEmbedding_restrict.localOrientationEquiv x 2
      ((Φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv x 2).symm
        (R.complexHomologicalOrientation x.val)) =
      complexStandardLocalOrientation (Φ x.val)

/-- The unchanged finite chart of a positive sphere embedding has the
required actual positive ambient sign, with no analytic-chart assumption. -/
theorem positiveSphereEmbedding_positiveRiemannAmbientChart
    {X : Type} [TopologicalSpace X] (R : RiemannSurface X)
    (G : X → OnePoint ℂ) (hG : IsOpenEmbedding G)
    (hpos : let := R.t2Space
      let := R.toRiemannAtlas.toChartedSpace
      let := sphereRiemannSurface.toRiemannAtlas.toChartedSpace
      sphereRiemannSurface.complexHomologicalOrientation.comap hG =
        R.complexHomologicalOrientation)
    (Φ : OpenPartialHomeomorph X ℂ)
    (hsquare : ∀ x ∈ Φ.source, (Φ x : OnePoint ℂ) = G x) :
    PositiveRiemannAmbientChart R Φ := by
  let := R.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  intro x
  have h := positiveSphereEmbedding_chart_localOrientation R G hG hpos Φ hsquare x
  rwa [complexPlane_complexHomologicalOrientation_eq_standard] at h

end LowDimensionalTopology.Geometry.Teichmuller
