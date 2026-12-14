/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardCutInclusion
public import LowDimensionalTopology.External.LeanPool.GraphMinor.Surface.Defs

/-! Topological prerequisites for applying the existing LeanPool surface
classification to the literal Hubbard cut: actual half-space charts give its
surface predicate, and the dense unchanged interior gives connectedness. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius
open LowDimensionalTopology.Unproved.Teichmuller

/-- Actual half-space charts on a compact Hausdorff space supply the precise
surface predicate used by the already vendored LeanPool classification. -/
theorem isSurface_of_halfSpaceChartedSpace
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] : GraphMinor.Surface.IsSurface Y := by
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  let e := chartAt (EuclideanHalfSpace 2) x
  exact ⟨e.source, e.target, e.open_source, e.open_target,
    mem_chart_source (EuclideanHalfSpace 2) x, ⟨e.toHomeomorphSourceTarget⟩⟩

/-- The literal Hubbard cut is connected because its unchanged connected
interior embeds with dense image. No pants classification is required. -/
theorem hubbardCut_connectedSpace
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (s : M.discCover ⁻¹' P)
    (hopen : IsOpen P) (hconn : IsPathConnected P) : ConnectedSpace (HubbardCut M P s) := by
  let : PathConnectedSpace P := isPathConnected_iff_pathConnectedSpace.mp hconn
  let : PreconnectedSpace (HubbardCut M P s) :=
    (hubbardCutInclusion_denseRange M P s hopen hconn).preconnectedSpace
      (hubbardCutInclusion_isOpenEmbedding M P s hopen hconn).continuous
  let : Nonempty (HubbardCut M P s) :=
    ⟨hubbardCutInclusion M P s hopen hconn ⟨M.discCover s.val, s.property⟩⟩
  exact ⟨inferInstance⟩

end LowDimensionalTopology.Geometry.Surfaces
