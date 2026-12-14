module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCompleteBoundarylessAtlas
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CompleteHalfPlaneHyperbolicModel
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HyperbolicModelMetricCompleteness

/-! The complete hyperbolic model of the same original G with empty retained
boundary, with its given complex interior and every original point distance. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces

set_option backward.isDefEq.respectTransparency false in
/-- The same original boundaryless complete metric has a true complete
hyperbolic model, its actual original atlas, and exact original pair distances.
No finite-type, area, Euler, global-cover or model certificate is an input. -/
theorem OriginalCompleteGeodesicBoundaryMetric.exists_boundaryless_hyperbolic_model
    {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A) (hB : (U : Set S)ᶜ = ∅) :
    ∃ R : RiemannSurface S, ∃ M : HyperbolicSurfaceModel R,
      @CompleteSpace S M.metricSpace.toUniformSpace ∧
      RiemannAnalyticMap R.toRiemannAtlas A
        (originalWholeInteriorHomeomorph (originalInterior_full_of_empty_boundary U hB)) ∧
      RiemannAnalyticMap A R.toRiemannAtlas
        (originalWholeInteriorHomeomorph (originalInterior_full_of_empty_boundary U hB)).symm ∧
      ∀ x y : S, M.distance x y = G.metric.dist x y := by
  let D := G.completeHalfPlaneAtlas_of_empty_boundary hB
  let M := D.hyperbolicModel
  refine ⟨D.toRiemannSurface, M, M.completeSpace_metricSpace, ?_, ?_, ?_⟩
  · exact originalWholeInteriorHomeomorph_analytic (A := A) _
  · exact originalWholeInteriorHomeomorph_symm_analytic (A := A) _
  · exact D.model_distance_eq_of_length M D.hyperbolicModel_halfPlaneCover G.length_distance

end LowDimensionalTopology.Geometry.Surfaces
