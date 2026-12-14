module

public import LowDimensionalTopology.Geometry.Fuchsian.Nielsen.FiniteNielsenCoreGeometry

/-! The genuine open Nielsen core is the interior of its actual closure.
The proof uses its real Klein-coordinate convexity, without a finite-type,
polygon, or boundary-census hypothesis. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Fuchsian
open Hyperbolic Mobius DiscreteGroups

/-- The actual same-group open Nielsen core equals the interior of its closure. -/
theorem fuchsianNielsenCore_interior_closure {H : Subgroup complexMobiusGroup}
    (P : UnitDiscFuchsianGroup H) (hNE : IsNonElementary H) :
    interior (closure (fuchsianNielsenCore P hNE)) = fuchsianNielsenCore P hNE := by
  apply P.finiteCoordinate.injective.image_injective
  rw [P.finiteCoordinate.image_interior, P.finiteCoordinate.image_closure]
  exact (fuchsianNielsenCore_convex P hNE).interior_closure_eq_of_isOpen
    (P.finiteCoordinate.isOpenMap _ (fuchsianNielsenCore_isOpen P hNE))
    ((fuchsianNielsenCore_isConnected P hNE).nonempty.image _)

end LowDimensionalTopology.Geometry.Fuchsian
