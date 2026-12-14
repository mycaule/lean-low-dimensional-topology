module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalAnticonformalIsometricLift

/-!
# Fix the specified lift of an original fixed point

The same original involution has an actual isometric covering lift. If it
fixes the specified surface point, that lift sends the specified point above
it into the same covering fiber. An actual element of the original full
deck group moves the image back to that specified lift.

The adjusted isometry still covers the same `J`. The conclusion asserts
this fixed point and the actual covering square only.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic LiZhongQC

/-- A fixed point of the specified original anticonformal involution has
an isometric lift fixing any specified point above it in the same model. -/
theorem HyperbolicSurfaceModel.exists_originalAnticonformal_isometricLift_fixed
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (B : HyperbolicSurfaceModel R.toRiemannSurface) (J : X ≃ₜ X)
    (hJ : @IsAnticonformalInvolution X inferInstance R.toRiemannAtlas.toChartedSpace J)
    (x : X) (hfix : J x = x) (z : ℍ) (hz : B.halfPlaneCover z = x) :
    ∃ ι : ℍ ≃ᵢ ℍ,
      (∀ w : ℍ, B.halfPlaneCover (ι w) = J (B.halfPlaneCover w)) ∧ ι z = z := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hdeck, hp⟩ := B.exists_halfPlaneCover_uniformization
  obtain ⟨ι, hι⟩ := originalAnticonformalInvolution_exists_isometricLift R hp J hJ
  have hfiber : B.halfPlaneCover (ι z) = B.halfPlaneCover z := by
    rw [hι, hz, hfix]
  obtain ⟨A, hA, hAz⟩ := (hp.2.2.2 (ι z) z).mp hfiber
  refine ⟨ι.trans (hSLIsometry A), ?_, ?_⟩
  · intro w
    change B.halfPlaneCover (A • ι w) = J (B.halfPlaneCover w)
    rw [(hdeck A).mp hA, hι]
  · change A • ι z = z
    exact hAz

end LowDimensionalTopology.Geometry.Surfaces
