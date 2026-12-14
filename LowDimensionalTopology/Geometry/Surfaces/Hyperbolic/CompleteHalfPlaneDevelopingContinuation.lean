module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CompleteHalfPlaneDevelopingUniversalCover
public import LowDimensionalTopology.Geometry.Auxiliary.Topology.Covering.RelativeIsometryContinuation

/-! The existing genuine development argument on an arbitrary complete analytic
H metric atlas. Both the original double and the original boundaryless surface
supply these local data; no global developing result is a premise. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane Manifold ContDiff unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic
variable {S : Type} [TopologicalSpace S] (D : CompleteHalfPlaneAtlas S)
/-- Completeness of the same metric, read in its compatible original topology. -/
theorem CompleteHalfPlaneAtlas.compatibleMetric_complete :
    @CompleteSpace S (D.metric.replaceTopology D.topology_eq).toUniformSpace := by
  exact (congrArg (fun m : MetricSpace S => @CompleteSpace S m.toUniformSpace)
    (MetricSpace.replaceTopology_eq D.metric D.topology_eq)).mpr D.complete

/-- A finite-speed partial lift of the actual development has a genuine endpoint
in the same original universal covering space. -/
theorem CompleteHalfPlaneAtlas.developing_partialLift_endpoint
    {a b : ℝ} (hab : a < b) (Γ : Ioo a b → D.universalCover.space)
    (K : NNReal) (γ : ℝ → ℍ) (hγ : ContinuousAt γ b) :
    letI := D.universalCover.topology
    Continuous Γ → LipschitzWith K (D.developingMap ∘ Γ) →
      (∀ t : Ioo a b, D.developingMap (Γ t) = γ t.val) →
      ∃ c : D.universalCover.space,
        D.developingMap c = γ b ∧ Tendsto Γ atTop (𝓝 c) := by
  let := D.universalCover.topology
  let := (D.metric.replaceTopology D.topology_eq)
  let := D.compatibleMetric_complete
  intro hΓ hspeed hdev
  have hmetric (z : D.universalCover.space) : ∃ W ∈ 𝓝 z,
      ∀ u ∈ W, ∀ v ∈ W, dist (D.universalCover.projection u)
        (D.universalCover.projection v) =
          dist (D.developingMap u) (D.developingMap v) := by
    obtain ⟨W, hW, hdist⟩ := D.developingMap_locally_isometric z
    exact ⟨W, hW, fun u hu v hv => (hdist u hu v hv).symm⟩
  exact Auxiliary.Topology.relative_local_isometry_lift_endpoint
    D.universalCover.covering D.developingMap
    D.developingMap_analytic.continuous hmetric hab Γ hΓ K hspeed γ hγ hdev

end LowDimensionalTopology.Geometry.Surfaces
