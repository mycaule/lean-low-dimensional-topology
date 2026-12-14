module

public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredChartOrientation
public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredNaturalChartData

/-! Pointwise topological chart orientations and actual map orientations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller.Measured
open Surfaces
variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)

def PositiveChartAt (e : OpenPartialHomeomorph X ℂ) (p : X) (hp : p ∈ e.source) : Prop :=
  let := R.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  e.localOrientationOfOrientedChart hp Complex.basisOneI.orientation
    Complex.finrank_real_complex = R.toRiemannSurface.complexHomologicalOrientation p

def PreservesHomologicalOrientationAt (f : X ≃ₜ X) (p : X) : Prop :=
  let := R.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  f.isOpenEmbedding.localOrientationEquiv p 2
    (R.toRiemannSurface.complexHomologicalOrientation p) =
      R.toRiemannSurface.complexHomologicalOrientation (f p)

theorem PositiveChart.at {e : OpenPartialHomeomorph X ℂ} (he : PositiveChart R e)
    (p : X) (hp : p ∈ e.source) : PositiveChartAt R e p hp := he p hp

end LowDimensionalTopology.Geometry.Teichmuller.Measured
