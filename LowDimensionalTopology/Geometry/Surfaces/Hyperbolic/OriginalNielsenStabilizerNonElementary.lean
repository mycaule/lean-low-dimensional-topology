module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenStabilizerHomotopyType
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NegativeEulerNonElementary

/-! The exact constructed stabilizer is non-elementary, from the negative
Euler characteristic of the same original S and its actual strong deformation.
No separate topological type or group certificate is supplied. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Surfaces

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalBorderedHyperbolicInput U A)

theorem OriginalBorderedHyperbolicInput.stabilizerGroup_nonElementary :
    DiscreteGroups.IsNonElementary input.stabilizerModel.group := by
  let := input.stabilizerFiniteCWType
  exact input.stabilizerModel.nonElementary_of_negative_euler input.stabilizer_negative_euler

end LowDimensionalTopology.Geometry.Surfaces
