module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenDoubleHyperbolicModel

/-! A complete analytic hyperbolic double of the same original metric
surface, constructed from its actual geodesic-boundary geometry alone. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces

/-- The actual literal double admits a genuine hyperbolic model with a
complete quotient metric. Both original sheets preserve the entire original
distance, and the original complex interior embeds analytically. No finite
area, finite presentation or Euler-characteristic assumption is supplied. -/
theorem OriginalCompleteGeodesicBoundaryMetric.exists_complete_analytic_double
    {S : Type} [TopologicalSpace S]
    {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A)
    (hB : ((U : Set S)ᶜ).Nonempty) :
    ∃ R : RiemannSurface (BoundaryDouble S (U : Set S)ᶜ),
      ∃ M : HyperbolicSurfaceModel R,
        @CompleteSpace (BoundaryDouble S (U : Set S)ᶜ) M.metricSpace.toUniformSpace ∧
        RiemannAnalyticMap A R.toRiemannAtlas (boundaryDoubleInteriorSheet U true) ∧
        ∀ (b : Bool) (x y : S),
          M.distance
            (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (b, x))
            (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (b, y)) = G.metric.dist x y := by
  let input := G.withNonemptyBoundary hB
  let M := input.doubleHyperbolicModel
  have hM := input.doubleHyperbolicModel_halfPlaneCover
  have hmetric : M.metricSpace = input.doubleMetric := by
    ext x y
    exact input.double_model_distance_eq M hM x y
  refine ⟨input.doubleRiemannSurface, M, ?_, input.doubleInteriorSheet_analytic, ?_⟩
  · rw [hmetric]
    exact input.doubleMetric_complete
  · intro b x y
    let := G.metric.replaceTopology G.topology_eq
    let := M.metricSpace
    exact (input.doubleSheet_model_isometry M hM b).dist_eq x y

end LowDimensionalTopology.Geometry.Surfaces
