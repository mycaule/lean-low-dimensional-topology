module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCompleteBoundarylessCharts
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CompleteHalfPlaneAtlas

/-! The original G with genuinely empty retained boundary supplies each local
geometric field of the generic development on its same literal carrier. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Surfaces

/-- Empty boundary means that the original interior is literally the whole carrier. -/
theorem originalInterior_full_of_empty_boundary
    {S : Type} [TopologicalSpace S] (U : TopologicalSpace.Opens S)
    (hB : (U : Set S)ᶜ = ∅) : ∀ x : S, x ∈ U := by
  intro x
  by_contra hx
  have hm : x ∈ (U : Set S)ᶜ := hx
  rw [hB] at hm
  exact hm

set_option backward.isDefEq.respectTransparency false in
/-- No global model or development is supplied: every raw local chart, analytic
germ and metric field is constructed from the original G and empty boundary. -/
def OriginalCompleteGeodesicBoundaryMetric.completeHalfPlaneAtlas_of_empty_boundary
    {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A) (hB : (U : Set S)ᶜ = ∅) :
    CompleteHalfPlaneAtlas S := by
  let hU := originalInterior_full_of_empty_boundary U hB
  refine
    { toRiemannSurface := G.boundarylessRiemannSurface hU
      metric := G.metric
      topology_eq := G.topology_eq
      complete := G.complete
      index := {e : OpenPartialHomeomorph S originalBorderedHalfPlane // e ∈ G.charts}
      halfChart := fun e => G.boundarylessHalfPlaneChart hU e.val e.property
      halfChart_cover := ?_
      halfChart_contMDiffAt := ?_
      halfChart_locally_isometric := ?_ }
  · intro x
    obtain ⟨e, he, hx⟩ := G.cover x
    exact ⟨⟨e, he⟩, hx⟩
  · let := (originalWholeInteriorAtlas (A := A) hU).toChartedSpace
    let := (originalWholeInteriorAtlas (A := A) hU).isManifold
    intro e x hx
    have hE := (G.boundarylessChartHomeomorph_analytic hU e.val e.property).contMDiff_ofManifold
    have h := (contMDiff_subtype_val (I := 𝓘(ℂ)) (n := ω)
      (U := G.boundarylessChartRange hU e.val e.property)).comp hE
    have hp := h.contMDiffAt (x := (⟨x, hx⟩ : G.boundarylessChartDomain hU e.val e.property))
    exact (contMDiffAt_subtype_iff (I := 𝓘(ℂ)) (I' := 𝓘(ℂ))
      (U := G.boundarylessChartDomain hU e.val e.property)
      (f := G.boundarylessHalfPlaneChart hU e.val e.property) (x := ⟨x, hx⟩)).mp hp
  · let := G.metric.replaceTopology G.topology_eq
    intro e x hx
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (e.val.open_source.mem_nhds hx)
    refine ⟨r, hr, ?_⟩
    intro u hu v hv
    exact (G.boundarylessHalfPlaneChart_isometry hU e.val e.property).dist_eq
      ⟨u, hball hu⟩ ⟨v, hball hv⟩

end LowDimensionalTopology.Geometry.Surfaces
