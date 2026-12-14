module

public import LowDimensionalTopology.Geometry.Auxiliary.Topology.CircleHomeomorphHomotopy
public import LowDimensionalTopology.Geometry.Surfaces.EssentialSimpleCircleRangeClass

/-!
# The free class of an embedded circle image

The proved homotopy dichotomy for actual circle homeomorphisms removes the
parameterization hypothesis from the existing same-range argument.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Surfaces

/-- Equal actual embedded-circle images represent the same unoriented free
homotopy class. -/
theorem EssentialSimpleCircle.freeClass_eq_of_range_eq
    {X : Type} [TopologicalSpace X] [T2Space X] (c d : EssentialSimpleCircle X)
    (h : Set.range c.val = Set.range d.val) : c.freeClass = d.freeClass :=
  EssentialSimpleCircle.freeClass_eq_of_range_eq_of_circleHomeomorphHomotopyDichotomy
    Auxiliary.Topology.circleHomeomorphHomotopyDichotomy c d h

end LowDimensionalTopology.Geometry.Surfaces
