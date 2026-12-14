module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHyperbolicMetricConformalNormalization
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalCurvatureSliceOrbitQuotient

/-!
# The native hyperbolic metric orbit model of Teichmuller space

The proved Gaussian covariance and unique hyperbolic normalization provide
the actual constant-curvature metric orbit model. The original smooth
regularity and Gaussian-curvature parameters remain explicit.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces
universe u v

/-- The original Teichmuller space is equivalent to the orbit quotient of
actual curvature-minus-one metrics under smooth pullback by diffeomorphisms
homotopic to the identity. Its metric-class map is the original one. -/
theorem exists_original_curvatureMinusOne_orbit_equiv_of_regularity
    {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (hreg : Unproved.Quasiconformal.SmoothCompactBeltramiRegularity)
    (hcurv : Unproved.Teichmuller.OriginalSmoothMetricGaussianCurvature.{u})
    {genus : ℕ} (hgenus : R.HasGenus genus) (hg : 1 < genus) :
    let S : Type u := ↥(curvatureMinusOneMetrics R hreg hcurv)
    ∃ O : Setoid S,
      (∀ g h : S,
        O.r g h ↔ ∃ f : OrientedSurfaceAut.homotopyIdentitySubgroup R,
          SmoothSurfaceMetric.pullback f.val.smooth h.val = g.val) ∧
      ∃ E : TeichmullerSpace.{u, v} R ≃ Quotient O,
        ∀ g : S,
          TeichmullerSpace.equivRawMetricStrongQuotient_of_regularity R hreg
              (E.symm (Quotient.mk O g)) =
            RawMetricStrongQuotient.mk g.val := by
  exact exists_original_curvatureMinusOne_orbit_equiv R hreg hcurv
    originalMetricGaussianCurvatureCovariance originalHyperbolicMetricConformalNormalization
    hgenus hg

end LowDimensionalTopology.Geometry.Teichmuller
