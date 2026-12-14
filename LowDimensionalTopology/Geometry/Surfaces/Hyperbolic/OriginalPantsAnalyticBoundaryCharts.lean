/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AnalyticGeodesicBoundaryCharts
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutHalfSpaceCharts
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsBoundaryCollars
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsLiftConvexity

/-!
# Actual analytic inward charts on every original intrinsic closed pants

The finite original frontier gives its own genuine geodesic cut. The
previously proved convex chosen-lift geometry supplies regularity and the
actual isolated line germs. Consequently each point of the unchanged
intrinsic kernel frontier has an analytic ambient chart identifying its
actual closed kernel with the closed right half-plane locally. No such
chart or inward-side certificate is an input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- The complete original ambient frontier is a finite disjoint genuine
geodesic cut, and the actual original pants is one of its components.
This statement does not count ambient components as intrinsic cuffs. -/
theorem IsHyperbolicPairOfPants.frontier_geodesic_cut
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} {P : Set X} (hP : IsHyperbolicPairOfPants M P) :
    ∃ L : Set (Set X), L.Finite ∧ L.Pairwise Disjoint ∧
      (∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
        Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C) ∧
      ⋃₀ L = frontier P ∧ P ∈ geodesicComplementComponents L := by
  let L := {C : Set X | ∃ x ∈ frontier P, connectedComponentIn (frontier P) x = C}
  have hL : L.Finite := hP.frontier_components_finite
  have hdis : L.Pairwise Disjoint := by
    rintro C ⟨x, _hx, rfl⟩ D ⟨y, _hy, rfl⟩ hne
    apply disjoint_left.mpr
    intro z hzx hzy
    exact hne ((connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm)
  have hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C := by
    rintro C ⟨x, hx, rfl⟩
    exact hP.2.2.2 x hx
  have hUnion : ⋃₀ L = frontier P := by
    apply subset_antisymm
    · rintro z ⟨C, ⟨x, _hx, hC⟩, hzC⟩
      exact connectedComponentIn_subset (frontier P) x (hC.symm ▸ hzC)
    · intro x hx
      exact ⟨connectedComponentIn (frontier P) x, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩
  have hcomp : P ∈ geodesicComplementComponents L := by
    obtain ⟨x, hx⟩ := hP.isPathConnected.nonempty
    refine ⟨x, ?_, ?_⟩
    · rw [hUnion, hP.1.frontier_eq]
      exact fun hh => hh.2 hx
    · rw [hUnion, ← connectedComponentIn_open_eq_compl_frontier hP.1 hx]
      exact hP.isPathConnected.isConnected.isPreconnected.connectedComponentIn hx
  exact ⟨L, hL, hdis, hgeo, hUnion, hcomp⟩

/-- Every actual intrinsic pants boundary has a genuine analytic ambient
half-plane chart carrying the unchanged open kernel to `Re > 0` and its
actual closure to `Re ≥ 0`. The chosen-lift extension, its original atlas
and its original projection are retained. -/
theorem IsHyperbolicPairOfPants.intrinsic_analytic_boundary_chart
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (hP : IsHyperbolicPairOfPants M P)
    (s : M.discCover ⁻¹' P) (x : PantsNielsenExtension M P s)
    (hx : x ∈ frontier (pantsNielsenKernel M P s)) :
    ∃ e : OpenPartialHomeomorph (PantsNielsenExtension M P s) ℍ,
      x ∈ e.source ∧ (e x).re = 0 ∧
      (∀ y ∈ e.source, y ∈ pantsNielsenKernel M P s ↔ 0 < (e y).re) ∧
      (∀ y ∈ e.source, y ∈ closure (pantsNielsenKernel M P s) ↔ 0 ≤ (e y).re) ∧
      RiemannAnalyticMap
        ((pantsNielsenExtensionRiemannSurface M P s).toRiemannAtlas.liftLocalHomeomorph
          (Subtype.val : e.source → PantsNielsenExtension M P s)
          e.open_source.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
        (RiemannAtlas.ofManifold ℍ) (fun y : e.source => e y.val) := by
  obtain ⟨L, hL, hdis, hgeo, _hUnion, hcomp⟩ := hP.frontier_geodesic_cut
  have hgeo' : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, htrace⟩ := hgeo C hC
    exact ⟨q, htrace⟩
  exact (pantsNielsenExtensionModel M P s).exists_analytic_closedRegion_boundary_chart
    (pantsNielsenKernel M P s) (isOpen_openLiftKernel M P s hP.1)
    (M.geodesicComplement_nativeKernel_regular L hL hgeo' P hcomp s)
    (M.geodesicComplement_nativeKernel_line_germs L hL hdis hgeo P hcomp s) x hx

end LowDimensionalTopology.Geometry.Surfaces
