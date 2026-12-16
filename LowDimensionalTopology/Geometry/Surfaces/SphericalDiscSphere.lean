module

public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Three marked closed discs on the topological two-sphere

This file retains the named finite disc-matching proposition and its original
interface. Its proof is in
`Geometry/Surfaces/Topology/ThreeSphericalDiscsProved.lean`.
Only whole disc images are prescribed.
-/

@[expose] public section

namespace LowDimensionalTopology.Geometry.Surfaces

/-- The fixed topological two-sphere used by the genus-zero surface model. -/
abbrev SphericalDiscSphere : Type :=
  ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

end LowDimensionalTopology.Geometry.Surfaces
