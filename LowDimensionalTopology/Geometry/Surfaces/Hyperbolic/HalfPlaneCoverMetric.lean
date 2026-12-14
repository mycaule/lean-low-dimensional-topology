module
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter02.SurfaceMetric

/-! Local metric behaviour of the actual half-plane quotient covering.
This theorem is moved unchanged from the original extension-comparison module
so original extension construction can reuse it without an existence cycle. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces

/-- A sufficiently small actual covering ball preserves hyperbolic distance.
The nearest point of each fiber must remain in the same injective sheet. -/
theorem HyperbolicSurfaceModel.exists_halfPlaneCover_isometryOn_ball
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (P : HyperbolicSurfaceModel R) (a : ℍ) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball a r, ∀ y ∈ Metric.ball a r,
      P.distance (P.halfPlaneCover x) (P.halfPlaneCover y) = dist x y := by
  obtain ⟨e, ha, he⟩ := P.halfPlaneCover_covering.isLocalHomeomorph a
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds ha)
  refine ⟨ε / 4, by positivity, ?_⟩
  intro x hx y hy
  obtain ⟨w, hw, hd⟩ := P.exists_distance_realizing_halfPlane_lift x (P.halfPlaneCover y)
  have hdle : dist x w ≤ dist x y := by
    rw [← hd]
    exact P.distance_halfPlaneCover_le x y
  have hxlt : dist x a < ε / 4 := hx
  have hylt : dist y a < ε / 4 := hy
  have hxy : dist x y ≤ dist x a + dist y a := by
    simpa only [dist_comm a y] using dist_triangle x a y
  have hwball : w ∈ Metric.ball a ε := by
    change dist w a < ε
    have htri := dist_triangle w x a
    rw [dist_comm w x] at htri
    linarith
  have hyball : y ∈ Metric.ball a ε := by
    change dist y a < ε
    linarith
  have hwy : w = y := e.injOn (hball hwball) (hball hyball) (by
    rw [← he]
    exact hw)
  simpa only [hwy] using hd


end LowDimensionalTopology.Geometry.Surfaces
