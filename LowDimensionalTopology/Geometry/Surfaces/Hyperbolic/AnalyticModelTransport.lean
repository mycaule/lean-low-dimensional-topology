module
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter02.SurfaceMetric
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CoveringProjectionLength

/-! Transport the same specified hyperbolic quotient presentation through
an actual analytic homeomorphism. The destination atlas is prescribed, the
uniformizing group is unchanged, and the actual covers commute pointwise. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

namespace HyperbolicSurfaceModel
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {R : RiemannSurface X} {S : RiemannSurface Y}

/-- Reuse the same group and covering disc in the destination's given atlas. -/
def mapAnalyticHomeomorph (M : HyperbolicSurfaceModel R) (e : X ≃ₜ Y)
    (he : RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas e) : HyperbolicSurfaceModel S where
  group := M.group
  invariant := M.invariant
  discontinuous := M.discontinuous
  no_elliptic := M.no_elliptic
  homeomorph := e.symm.trans M.homeomorph
  analytic := M.analytic.comp (riemannAnalyticMap_homeomorph_symm e he)

theorem mapAnalyticHomeomorph_discCover (M : HyperbolicSurfaceModel R) (e : X ≃ₜ Y)
    (he : RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas e) (z : extendedUnitDisc) :
    (M.mapAnalyticHomeomorph e he).discCover z = e (M.discCover z) := rfl

theorem mapAnalyticHomeomorph_halfPlaneCover (M : HyperbolicSurfaceModel R) (e : X ≃ₜ Y)
    (he : RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas e) (z : ℍ) :
    (M.mapAnalyticHomeomorph e he).halfPlaneCover z = e (M.halfPlaneCover z) := rfl

/-- An injective actual cover square preserves the genuine quotient point
metrics, by the existing nearest-fiber witnesses in both directions. -/
theorem distance_eq_of_injective_cover_square
    (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S) (f : X → Y)
    (hinj : Function.Injective f)
    (hcover : ∀ z : ℍ, N.halfPlaneCover z = f (M.halfPlaneCover z)) (x y : X) :
    N.distance (f x) (f y) = M.distance x y := by
  obtain ⟨z, hz⟩ := M.halfPlaneCover_surjective x
  apply le_antisymm
  · obtain ⟨w, hw, hd⟩ := M.exists_distance_realizing_halfPlane_lift z y
    have h := N.distance_halfPlaneCover_le z w
    rw [hcover z, hcover w, hz, hw] at h
    rw [← hd, hz] at h
    exact h
  · obtain ⟨w, hw, hd⟩ := N.exists_distance_realizing_halfPlane_lift z (f y)
    have hwy : M.halfPlaneCover w = y := hinj ((hcover w).symm.trans hw)
    have h := M.distance_halfPlaneCover_le z w
    rw [hz, hwy] at h
    rw [← hd, hcover z, hz] at h
    exact h

theorem mapAnalyticHomeomorph_distance (M : HyperbolicSurfaceModel R) (e : X ≃ₜ Y)
    (he : RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas e) (x y : X) :
    (M.mapAnalyticHomeomorph e he).distance (e x) (e y) = M.distance x y :=
  distance_eq_of_injective_cover_square M (M.mapAnalyticHomeomorph e he) e e.injective
    (M.mapAnalyticHomeomorph_halfPlaneCover e he) x y

end HyperbolicSurfaceModel
end LowDimensionalTopology.Geometry.Surfaces
