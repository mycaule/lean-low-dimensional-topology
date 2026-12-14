module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricDivergenceGluing

/-! # The positive tensor divergence on the original smooth metric surface -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller

universe u

/-- The same arbitrary original metric and symmetric tensor have the unique
native smooth covector with the complete prescribed divergence formula. -/
theorem originalSmoothMetricTensorDivergence :
    LowDimensionalTopology.Unproved.Teichmuller.OriginalSmoothMetricTensorDivergence.{u} := by
  intro X _ R g h
  exact existsUnique_original_metricTensorDivergence R g h

end LowDimensionalTopology.Geometry.Teichmuller
