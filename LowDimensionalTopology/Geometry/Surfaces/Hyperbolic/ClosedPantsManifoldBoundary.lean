/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsIntrinsicBoundary
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The manifold boundary of the unchanged completed cut

The intrinsic topological boundary used in the compact surface classifier is
the boundary read by any actual half-space atlas. In particular the existing
half-space atlas of the literal Hubbard cut has exactly its retained original
boundary. This makes the compact-boundary collar theorem applicable without
introducing a separate smooth model.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped Manifold

namespace LowDimensionalTopology.Geometry.Surfaces

open RetainedHalfSpace Hyperbolic
open LowDimensionalTopology.Geometry.Teichmuller

/-- The intrinsic disc-neighborhood definition detects precisely the
positive normal coordinate in the standard two-dimensional half-space. -/
theorem halfSpace_isInteriorPoint_iff (u : EuclideanHalfSpace 2) :
    GraphMinor.Surface.IsInteriorPoint u ↔ 0 < u.val 0 := by
  let e := rightPlaneHalfSpaceHomeomorph
  have hp := complexChartedSpace_isInteriorPoint_subtype_iff
    {z : ℂ | 0 ≤ z.re} (e.symm u)
  rw [Complex.interior_setOfPred_le_re] at hp
  have he : (e.symm u).val.re = u.val 0 := by
    change (Complex.orthonormalBasisOneI.repr.symm u.val).re = u.val 0
    simp [Complex.orthonormalBasisOneI_repr_symm_apply]
  change GraphMinor.Surface.IsInteriorPoint (e.symm u) ↔ 0 < (e.symm u).val.re at hp
  rw [he] at hp
  exact (GraphMinor.Surface.isInteriorPoint_homeomorph_iff e.symm u).symm.trans hp

/-- The topological intrinsic interior agrees with the manifold interior
read from the unchanged half-space atlas, already at differentiability zero. -/
theorem halfSpaceChartedSpace_isInteriorPoint_iff
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y] (y : Y) :
    GraphMinor.Surface.IsInteriorPoint y ↔ (𝓡∂ 2).IsInteriorPoint y := by
  let e := chartAt (EuclideanHalfSpace 2) y
  have hy : y ∈ e.source := mem_chart_source (EuclideanHalfSpace 2) y
  have hsource : GraphMinor.Surface.IsInteriorPoint y ↔
      GraphMinor.Surface.IsInteriorPoint (⟨y, hy⟩ : e.source) :=
    GraphMinor.Surface.isInteriorPoint_iff_of_isOpenEmbedding
      e.open_source.isOpenEmbedding_subtypeVal (x := ⟨y, hy⟩)
  have htarget : GraphMinor.Surface.IsInteriorPoint (⟨e y, e.map_source hy⟩ : e.target) ↔
      GraphMinor.Surface.IsInteriorPoint (e y) :=
    (GraphMinor.Surface.isInteriorPoint_iff_of_isOpenEmbedding e.open_target.isOpenEmbedding_subtypeVal).symm
  have hcoord := hsource.trans
    ((GraphMinor.Surface.isInteriorPoint_homeomorph_iff e.toHomeomorphSourceTarget ⟨y, hy⟩).symm.trans htarget)
  rw [halfSpace_isInteriorPoint_iff] at hcoord
  change GraphMinor.Surface.IsInteriorPoint y ↔
    extChartAt (𝓡∂ 2) y y ∈ interior (range (𝓡∂ 2))
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  exact hcoord

/-- The classifier's entire boundary equals the manifold boundary for the
same C0 half-space atlas. -/
theorem halfSpaceChartedSpace_boundary_eq
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y] :
    (𝓡∂ 2).boundary Y = GraphMinor.Surface.bd Y := by
  ext y
  change (𝓡∂ 2).IsBoundaryPoint y ↔ ¬ GraphMinor.Surface.IsInteriorPoint y
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
    halfSpaceChartedSpace_isInteriorPoint_iff]

/-- Any genuine literal completion has precisely its original retained
boundary as its manifold boundary in the existing actual half-space atlas. -/
theorem HyperbolicSurfaceModel.geodesicComplementCut_manifold_boundary_eq
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (L : Set (Set X)) (hL : L.Finite)
    (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)
    (W : HubbardCutCompletion M P s) :
    let _ := M.geodesicComplementCut_chartedSpace L hL hdis hgeo P hP s
    (𝓡∂ 2).boundary (HubbardCut M P s) = (range W.inclusion)ᶜ := by
  let := M.geodesicComplementCut_chartedSpace L hL hdis hgeo P hP s
  change (𝓡∂ 2).boundary (HubbardCut M P s) = (range W.inclusion)ᶜ
  rw [halfSpaceChartedSpace_boundary_eq]
  exact M.geodesicComplementCut_boundary_eq L hL (fun C hC => by
    obtain ⟨q, _hq, htrace⟩ := hgeo C hC
    exact ⟨q, htrace⟩) P hP s W

end LowDimensionalTopology.Geometry.Surfaces
