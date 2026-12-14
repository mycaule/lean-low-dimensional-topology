module
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter02.SurfaceMetric

/-!
# Properness and completeness of the actual hyperbolic model metric

A true distance-realizing native fiber identifies each closed model ball with
the continuous image of a compact native hyperbolic ball. Thus the same model
metric with its original topology is proper and complete, without a separate
metric or uniformization certificate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
namespace HyperbolicSurfaceModel

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X} (M : HyperbolicSurfaceModel R)

/-- Every closed quotient ball is the actual cover image of a closed native
ball based at any actual lift of its centre. -/
theorem closedBall_eq_halfPlaneCover_image (y : X) (r : ℝ) (z : ℍ) (hz : M.halfPlaneCover z = y) :
    letI := M.metricSpace
    Metric.closedBall y r = M.halfPlaneCover '' Metric.closedBall z r := by
  let := M.metricSpace
  ext w
  constructor
  · intro hw
    obtain ⟨v, hv, hdist⟩ := M.exists_distance_realizing_halfPlane_lift z w
    refine ⟨v, ?_, hv⟩
    rw [Metric.mem_closedBall, dist_comm, ← hdist, hz]
    change dist y w ≤ r
    simpa only [dist_comm] using Metric.mem_closedBall.mp hw
  · rintro ⟨v, hv, rfl⟩
    apply Metric.mem_closedBall.mpr
    have hle := M.distance_halfPlaneCover_le z v
    change dist (M.halfPlaneCover z) (M.halfPlaneCover v) ≤ dist z v at hle
    have hvr : dist z v ≤ r := by simpa only [dist_comm] using Metric.mem_closedBall.mp hv
    rw [← hz, dist_comm]
    exact hle.trans hvr

/-- The same original quotient metric is proper, by actual distance-realizing
fibers and compact native hyperbolic balls. -/
theorem properSpace_metricSpace : letI := M.metricSpace; ProperSpace X := by
  let := M.metricSpace
  refine ⟨fun y r => ?_⟩
  obtain ⟨z, hz⟩ := M.halfPlaneCover_surjective y
  rw [M.closedBall_eq_halfPlaneCover_image y r z hz]
  exact (isCompact_closedBall z r).image M.halfPlaneCover_covering.continuous

/-- Completeness belongs to the actual model metric with its original topology. -/
theorem completeSpace_metricSpace : letI := M.metricSpace; CompleteSpace X := by
  let := M.metricSpace
  let := M.properSpace_metricSpace
  infer_instance

end HyperbolicSurfaceModel
end LowDimensionalTopology.Geometry.Surfaces
