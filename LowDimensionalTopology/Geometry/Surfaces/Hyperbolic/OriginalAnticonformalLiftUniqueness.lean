module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalAnticonformalFixedPointLift

/-!
# Uniqueness and involutivity of the lift fixing the specified point

Mathlib's covering-lift uniqueness applies on the same connected half-plane.
The square of a continuous lift of the original involution covers the
identity; fixing the specified point identifies that square with the actual
identity lift. The existing fixed-point isometric lift is also unique.

No prescribed cuff axis or hyperbolic mirror is identified here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open LiZhongQC

/-- Any continuous lift of the same original involution which fixes the
specified point is itself involutive, by uniqueness over the same cover. -/
theorem HyperbolicSurfaceModel.originalAnticonformalLift_involutive
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (B : HyperbolicSurfaceModel R.toRiemannSurface) (J : X ≃ₜ X)
    (hJ : @IsAnticonformalInvolution X inferInstance R.toRiemannAtlas.toChartedSpace J)
    (F : ℍ → ℍ) (hF : Continuous F)
    (hcover : ∀ w : ℍ, B.halfPlaneCover (F w) = J (B.halfPlaneCover w))
    (z : ℍ) (hfix : F z = z) : Function.Involutive F := by
  have hcomp : B.halfPlaneCover ∘ (F ∘ F) = B.halfPlaneCover ∘ id := by
    funext w
    change B.halfPlaneCover (F (F w)) = B.halfPlaneCover w
    rw [hcover, hcover, hJ.1]
  have hpoint : (F ∘ F) z = id z := by
    change F (F z) = z
    rw [hfix, hfix]
  have heq : F ∘ F = id := B.halfPlaneCover_covering.eq_of_comp_eq
    (hF.comp hF) continuous_id hcomp z hpoint
  intro w
  exact congrFun heq w

/-- The isometric lift of the same original involution fixing the specified
point above its given fixed point is unique. -/
theorem HyperbolicSurfaceModel.existsUnique_originalAnticonformal_isometricLift_fixed
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (B : HyperbolicSurfaceModel R.toRiemannSurface) (J : X ≃ₜ X)
    (hJ : @IsAnticonformalInvolution X inferInstance R.toRiemannAtlas.toChartedSpace J)
    (x : X) (hfix : J x = x) (z : ℍ) (hz : B.halfPlaneCover z = x) :
    ∃! ι : ℍ ≃ᵢ ℍ,
      (∀ w : ℍ, B.halfPlaneCover (ι w) = J (B.halfPlaneCover w)) ∧ ι z = z := by
  obtain ⟨ι, hι, hιz⟩ :=
    HyperbolicSurfaceModel.exists_originalAnticonformal_isometricLift_fixed R B J hJ x hfix z hz
  refine ⟨ι, ⟨hι, hιz⟩, ?_⟩
  rintro κ ⟨hκ, hκz⟩
  have heq : (κ : ℍ → ℍ) = (ι : ℍ → ℍ) := by
    apply B.halfPlaneCover_covering.eq_of_comp_eq κ.continuous ι.continuous
      ?_ z (hκz.trans hιz.symm)
    funext w
    change B.halfPlaneCover (κ w) = B.halfPlaneCover (ι w)
    rw [hκ, hι]
  apply IsometryEquiv.ext
  intro w
  exact congrFun heq w

end LowDimensionalTopology.Geometry.Surfaces
