module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.ComplexHomologicalOrientation

/-! A topological chart reads the specified original complex local orientations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller.Measured
open Surfaces

/-- Positivity is equality of the actual local homology generators throughout
the chart source, rather than a derivative condition on the chart. -/
def PositiveChart {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (e : OpenPartialHomeomorph X ℂ) : Prop :=
  let := R.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  ∀ (p : X) (hp : p ∈ e.source),
    e.localOrientationOfOrientedChart hp Complex.basisOneI.orientation
      Complex.finrank_real_complex = R.toRiemannSurface.complexHomologicalOrientation p

end LowDimensionalTopology.Geometry.Teichmuller.Measured
