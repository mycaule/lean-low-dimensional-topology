module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNRealization

/-!
# Legacy FN statement allowing non-simple geodesics

The reference data consist of the complete indexed decomposition, intrinsic
cuff copies and actual shortest seams on the same original hyperbolic model.
The source requires a simple closed geodesic. This older formulation allows
repeated traversal, so a twice-traversed geodesic gives a counterexample.
-/

@[expose] public section
set_option autoImplicit false

namespace LowDimensionalTopology.Unproved.Teichmuller

open Geometry.Surfaces Geometry.Teichmuller

/-- The prescribed geodesic is a labelled cuff of a complete FN realization.
This is proved precisely when its period-circle map is injective. -/
def OriginalFNReferenceContainingGeodesic
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (g : ℕ) (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (q : OriginalClosedGeodesic M) : Prop :=
  ∃ (inc : OriginalFNCuffIncidence g) (D0 : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)), D0.cuff j = q

end LowDimensionalTopology.Unproved.Teichmuller
