module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeFrickeCoordinateContinuityProof
public import LowDimensionalTopology.Geometry.Teichmuller.ComplexQuotientTopologyKnownGenus

/-!
# The actual finite Fricke coordinates on the original quotient topology

The original reference genus identifies the coefficient quotient topology
with the QC metric topology. The established continuity of the same finite
ordered matrix coordinates therefore applies to the original quotient.
Availability of the prescribed canonical models remains explicit.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation

/-- The same actual finite Fricke coordinates are continuous on the original
coefficient quotient whenever their prescribed canonical models are available. -/
theorem nativeFrickeCoordinates_canonical_continuous
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) {g : ℕ}
    (hg : 1 < g) (hgenus : R.HasGenus g) (e : X ≃ₜ PolygonQuotient g)
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e) :
    Continuous (finiteFrickeCoordinates hA) := by
  change @Continuous (TeichmullerSpace.{0, 0} R) _
    (TeichmullerSpace.beltramiTopology R) _ (finiteFrickeCoordinates hA)
  rw [TeichmullerSpace.beltramiTopology_eq_fromQC R hg hgenus
    (canonicalHandleGroupPresentation g)]
  exact nativeFrickeCoordinateContinuity R hg hgenus e hA

end LowDimensionalTopology.Geometry.Teichmuller
