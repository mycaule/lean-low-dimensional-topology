module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalContainedFunnel
public import LowDimensionalTopology.Geometry.Fuchsian.Nielsen.RetainedFunnel

/-! The original no-funnel condition excludes every off-core point of a
retained closed region whose actual geodesic frontier lies in the same core. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Fuchsian

/-- The original retained region lies in the actual same-group closed core
under the original no-funnel condition. The whole ambient extension can
still have its outward funnels; only funnels contained in the original
image are excluded. -/
theorem originalNoFunnel_region_subset_closedCore
    {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
    {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A)
    {R : RiemannSurface Y} (M : HyperbolicSurfaceModel R)
    (j : S → Y) (hj : IsClosedEmbedding j)
    (hmetric : ∀ x y : S, G.metric.dist x y = M.distance (j x) (j y))
    (hNE : DiscreteGroups.IsNonElementary M.group) (hFG : M.group.FG)
    (K : Set extendedUnitDisc) (hK : IsClosed K)
    (hfront : frontier K ⊆ closure (fuchsianNielsenCore (originalHyperbolicDiscGroup M) hNE))
    (himage : M.discCover '' K ⊆ range j) (hno : OriginalHasNoFunnelEnds G) :
    K ⊆ closure (fuchsianNielsenCore (originalHyperbolicDiscGroup M) hNE) := by
  let D := originalHyperbolicDiscGroup M
  obtain ⟨w, hw⟩ := (fuchsianNielsenCore_isConnected D hNE).nonempty
  intro x hx
  by_contra hxc
  obtain ⟨L, hL, hF⟩ := D.exists_closedFunnel_subset_of_offCore hNE K hK hfront w hw hx hxc
  exact hno (originalHasFunnelEnd_of_contained_nielsenFunnel G M j hj hmetric hNE hFG
    L hL w hw ((image_mono hF).trans himage))

end LowDimensionalTopology.Geometry.Surfaces
