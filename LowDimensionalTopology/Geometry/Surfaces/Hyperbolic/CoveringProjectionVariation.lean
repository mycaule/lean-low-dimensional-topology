module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HalfPlaneCoverMetric
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.LocalMetricVariation
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.GeodesicInterpolationMetric

/-!
# Metric BV variation under an actual covering projection square

Small balls for the two actual native half-plane covers give genuine local
pair distances on the same original models. Finite subdivision transports
variation of every continuous path, including paths for which no chartwise
rectifiability certificate has been supplied. The native cover itself also
preserves arbitrary continuous-path variation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane unitInterval ENNReal
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic
open Auxiliary.Topology

set_option backward.isDefEq.respectTransparency false in
/-- A square of the same actual native H² covers gives true local pairwise
metric equality for its original projection. -/
theorem locally_edist_eq_of_halfPlaneCover_square
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {RX : RiemannSurface X} {RY : RiemannSurface Y}
    (M : HyperbolicSurfaceModel RX) (N : HyperbolicSurfaceModel RY)
    (f : Y → X) (hcover : ∀ z : ℍ, f (N.halfPlaneCover z) = M.halfPlaneCover z) :
    letI := M.metricSpace
    letI := N.metricSpace
    ∀ y : Y, ∃ V ∈ 𝓝 y, ∀ u ∈ V, ∀ v ∈ V, edist u v = edist (f u) (f v) := by
  let := M.metricSpace
  let := N.metricSpace
  intro y
  obtain ⟨z, hz⟩ := N.halfPlaneCover_surjective y
  obtain ⟨rM, hrM, hM⟩ := M.exists_halfPlaneCover_isometryOn_ball z
  obtain ⟨rN, hrN, hN⟩ := N.exists_halfPlaneCover_isometryOn_ball z
  let r := min rM rN
  have hr : 0 < r := lt_min hrM hrN
  let V := N.halfPlaneCover '' Metric.ball z r
  have hVo : IsOpen V := N.halfPlaneCover_covering.isLocalHomeomorph.isOpenMap _ Metric.isOpen_ball
  have hyV : y ∈ V := ⟨z, Metric.mem_ball_self hr, hz⟩
  refine ⟨V, hVo.mem_nhds hyV, ?_⟩
  rintro u ⟨a, ha, rfl⟩ v ⟨b, hb, rfl⟩
  have haM : a ∈ Metric.ball z rM := Metric.ball_subset_ball (min_le_left rM rN) ha
  have hbM : b ∈ Metric.ball z rM := Metric.ball_subset_ball (min_le_left rM rN) hb
  have haN : a ∈ Metric.ball z rN := Metric.ball_subset_ball (min_le_right rM rN) ha
  have hbN : b ∈ Metric.ball z rN := Metric.ball_subset_ball (min_le_right rM rN) hb
  rw [hcover, hcover, edist_dist, edist_dist]
  apply congrArg ENNReal.ofReal
  exact (hN a haN b hbN).trans (hM a haM b hbM).symm

set_option backward.isDefEq.respectTransparency false in
/-- Arbitrary continuous paths, without a chartwise-rectifiability
certificate, preserve their genuine metric BV variation in this square. -/
theorem eVariationOn_eq_of_halfPlaneCover_square
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {RX : RiemannSurface X} {RY : RiemannSurface Y}
    (M : HyperbolicSurfaceModel RX) (N : HyperbolicSurfaceModel RY)
    (f : Y → X) (hcover : ∀ z : ℍ, f (N.halfPlaneCover z) = M.halfPlaneCover z)
    (γ : I → Y) (hγ : Continuous γ) :
    letI := M.metricSpace
    letI := N.metricSpace
    eVariationOn γ univ = eVariationOn (f ∘ γ) univ := by
  let := M.metricSpace
  let := N.metricSpace
  exact relative_local_isometry_curve_variation id f
    (locally_edist_eq_of_halfPlaneCover_square M N f hcover) γ hγ

set_option backward.isDefEq.respectTransparency false in
/-- The actual native cover preserves metric variation of every continuous
native path; no global injectivity of that cover is asserted. -/
theorem HyperbolicSurfaceModel.halfPlaneCover_curve_variation
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (γ : I → ℍ) (hγ : Continuous γ) :
    letI := M.metricSpace
    eVariationOn (M.halfPlaneCover ∘ γ) univ = eVariationOn γ univ := by
  let := M.metricSpace
  apply relative_local_isometry_curve_variation M.halfPlaneCover id _ γ hγ
  intro z
  obtain ⟨r, hr, hd⟩ := M.exists_halfPlaneCover_isometryOn_ball z
  refine ⟨Metric.ball z r, Metric.ball_mem_nhds _ hr, ?_⟩
  intro a ha b hb
  rw [edist_dist, edist_dist]
  exact congrArg ENNReal.ofReal (hd a ha b hb)

end LowDimensionalTopology.Geometry.Surfaces
