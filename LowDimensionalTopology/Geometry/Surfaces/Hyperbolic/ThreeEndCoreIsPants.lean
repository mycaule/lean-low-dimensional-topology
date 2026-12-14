module

public import LowDimensionalTopology.Geometry.Fuchsian.PantsCoreClassification
public import LowDimensionalTopology.Geometry.Fuchsian.PantsCoreGeodesicBoundary
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HyperbolicPairOfPants

/-!
# The original three-end Nielsen core is a hyperbolic pair of pants

The finite marked-disc theorem is proved. The hyperbolic model, open core and
actual simple geodesic frontier all use the original group.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Fuchsian

/-- The actual three-end signature gives a pants witness on its own quotient
and core. -/
theorem threeBoundaryOpenCore_isHyperbolicPairOfPants
    {H : Subgroup Mobius.complexMobiusGroup} {P : UnitDiscFuchsianGroup H}
    {hNE : DiscreteGroups.IsNonElementary H} {hFG : H.FG}
    (h : HasNielsenFuchsianSignature P hNE hFG 0 [] 0 3) :
    Surfaces.IsHyperbolicPairOfPants
      (threeBoundaryQuotientModel P (noElliptic_of_threeBoundarySignature h))
      (threeBoundaryOpenCore P hNE) :=
  ⟨isOpen_threeBoundaryOpenCore P hNE, isCompact_closure_threeBoundaryOpenCore h,
    threeBoundaryOpenCore_homeomorphic_pantsPlanarRegion h,
    threeBoundaryOpenCore_geodesicFrontier h⟩

end LowDimensionalTopology.Geometry.Fuchsian
