module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter02.SurfaceMetric

public section

open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

open Surfaces

theorem distance_eq_of_halfPlane_isometry_lift {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (S : ClosedHyperbolicSurface X) (T : ClosedHyperbolicSurface Y)
    (f : X → Y) (hf : Function.Injective f) (e : ℍ ≃ᵢ ℍ)
    (he : ∀ z : ℍ, T.model.halfPlaneCover (e z) = f (S.model.halfPlaneCover z))
    (x y : X) : T.model.distance (f x) (f y) = S.model.distance x y := by
  obtain ⟨z, rfl⟩ := S.model.halfPlaneCover_surjective x
  have hfiber : e '' (S.model.halfPlaneCover ⁻¹' {y}) =
      T.model.halfPlaneCover ⁻¹' {f y} := by
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      change T.model.halfPlaneCover (e u) = f y
      rw [he u, hu]
    · intro hw
      obtain ⟨u, rfl⟩ := e.surjective w
      refine ⟨u, ?_, rfl⟩
      apply hf
      exact (he u).symm.trans hw
  rw [← he z, T.model.distance_from_halfPlaneCover_eq_infDist,
    ← hfiber, Metric.infDist_image e.isometry,
    ← S.model.distance_from_halfPlaneCover_eq_infDist]

end LowDimensionalTopology.Geometry.GeodesicRigidity
