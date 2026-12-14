module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.RiemannManifold
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Path

/-! The original complete metric and its actual geodesic-boundary charts.
The geometric double and development use these data and a nonempty boundary.
Area and finite-topology assumptions belong to later theorems. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane Manifold ContDiff ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces

/-- The closed geodesic half-plane in the native hyperbolic plane. -/
abbrev originalBorderedHalfPlane := {z : ℍ // 0 ≤ z.re}

/-- The actual complete length metric and compatible geodesic-boundary charts. -/
structure OriginalCompleteGeodesicBoundaryMetric
    {S : Type} [tS : TopologicalSpace S]
    (U : TopologicalSpace.Opens S) (A : RiemannAtlas U) where
  metric : MetricSpace S
  topology_eq : tS = metric.toUniformSpace.toTopologicalSpace
  complete : @CompleteSpace S metric.toUniformSpace
  connected : ConnectedSpace S
  length_distance :
    letI := metric.replaceTopology topology_eq
    ∀ x y : S, edist x y = ⨅ γ : Path x y, eVariationOn γ univ
  charts : Set (OpenPartialHomeomorph S originalBorderedHalfPlane)
  cover : ∀ x : S, ∃ e ∈ charts, x ∈ e.source
  local_isometry :
    letI := metric.replaceTopology topology_eq
    ∀ e ∈ charts, Isometry (fun x : e.source => e x.val)
  interior_iff : ∀ e ∈ charts, ∀ x ∈ e.source,
    x ∈ U ↔ 0 < (e x).val.re
  analytic :
    letI := A.toChartedSpace
    letI := A.isManifold
    ∀ e ∈ charts,
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω
        (fun x : U => ((e x.val).val : ℂ)) {x : U | x.val ∈ e.source}


/-- The original geometric data needed to form a connected complete double.
Every metric, chart, length and analytic-compatibility field is inherited
unchanged from the original complete geodesic-boundary metric. -/
structure OriginalGeodesicBoundaryInput
    {S : Type} [tS : TopologicalSpace S]
    (U : TopologicalSpace.Opens S) (A : RiemannAtlas U)
    extends OriginalCompleteGeodesicBoundaryMetric U A where
  boundary_nonempty : ((U : Set S)ᶜ).Nonempty

/-- Add only the actual nonempty boundary to the same original metric. -/
def OriginalCompleteGeodesicBoundaryMetric.withNonemptyBoundary
    {S : Type} [TopologicalSpace S]
    {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A)
    (hB : ((U : Set S)ᶜ).Nonempty) : OriginalGeodesicBoundaryInput U A where
  toOriginalCompleteGeodesicBoundaryMetric := G
  boundary_nonempty := hB

end LowDimensionalTopology.Geometry.Surfaces
