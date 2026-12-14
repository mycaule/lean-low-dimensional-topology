module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CompleteHalfPlaneDevelopingContinuation
public import LowDimensionalTopology.Geometry.Auxiliary.Topology.Covering.LocalHomeomorphPathContinuation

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
theorem CompleteHalfPlaneAtlas.developing_lift_lipschitz_curve
    (γ : ℝ → ℍ) (K : NNReal) (hspeed : LipschitzWith K γ)
    (c₀ : D.universalCover.space) (h₀ : D.developingMap c₀ = γ 0) :
    letI := D.universalCover.topology
    ∃ Γ : C(I, D.universalCover.space),
      D.developingMap ∘ Γ = (fun t : I => γ t.val) ∧ Γ 0 = c₀ := by
  let := D.universalCover.topology
  let := D.universalCover.surface.t2Space
  let := (D.metric.replaceTopology D.topology_eq)
  let := D.compatibleMetric_complete
  have hmetric (z : D.universalCover.space) : ∃ W ∈ 𝓝 z,
      ∀ u ∈ W, ∀ v ∈ W, dist (D.universalCover.projection u)
        (D.universalCover.projection v) =
          dist (D.developingMap u) (D.developingMap v) := by
    obtain ⟨W, hW, hdist⟩ := D.developingMap_locally_isometric z
    exact ⟨W, hW, fun u hu v hv => (hdist u hu v hv).symm⟩
  exact Auxiliary.Topology.relative_local_isometry_lift_lipschitz_curve
    D.universalCover.covering D.developingMap
    D.developingMap_isLocalHomeomorph hmetric γ K hspeed c₀ h₀

end LowDimensionalTopology.Geometry.Surfaces
