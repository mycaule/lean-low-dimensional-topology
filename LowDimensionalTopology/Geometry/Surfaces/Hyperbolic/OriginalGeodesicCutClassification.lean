/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutHalfSpaceCharts
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardCutSurfaceTopology
public import LowDimensionalTopology.External.LeanPool.GraphMinor.Surface.Classification
public import LowDimensionalTopology.External.LeanPool.GraphMinor.Surface.Cuffs

/-! Reusing LeanPool's actual classification and boundary-circle theorems
on the literal completed cut. Compactness and the manifold structure are
produced from the given geodesic family. The genus and number of cuffs are
not prescribed: identifying a pants piece still requires those arguments. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius
open LowDimensionalTopology.Unproved.Teichmuller

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X))
  (hL : L.Finite) (hdis : L.Pairwise Disjoint)
  (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
    Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
  (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)
  (hcompact : IsCompact (closure P))

include hL hdis hgeo hP hcompact

/-- The actual completed cut is a compact Hausdorff surface in precisely
the sense required by LeanPool's already verified topological producers. -/
theorem HyperbolicSurfaceModel.geodesicComplementCut_isSurface :
    GraphMinor.Surface.IsSurface (HubbardCut M P s) := by
  let := (pantsNielsenExtensionRiemannSurface M P s).t2Space
  let := (hubbardCutClosedKernelHomeomorph M P s).isEmbedding.t2Space
  let := M.geodesicComplementCut_chartedSpace L hL hdis hgeo P hP s
  let := M.geodesicComplementCut_compactSpace P s L hL hdis hgeo hP hcompact
  exact isSurface_of_halfSpaceChartedSpace

/-- The SAME literal completed cut is homeomorphic to a genuine compact
surface model. The natural numbers here are outputs, not supplied invariants. -/
theorem HyperbolicSurfaceModel.geodesicComplementCut_exists_surfaceModel :
    ∃ a b c : ℕ, Nonempty (HubbardCut M P s ≃ₜ GraphMinor.Surface.SurfaceModel a b c) := by
  have hgeo' : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, htrace⟩ := hgeo C hC
    exact ⟨q, htrace⟩
  obtain ⟨hopen, hconn⟩ := M.geodesicComplement_open_pathConnected L hL hgeo' P hP
  exact GraphMinor.Surface.classification (HubbardCut M P s)
    (M.geodesicComplementCut_isSurface L hL hdis hgeo P hP s hcompact)
    (hubbardCut_connectedSpace M P s hopen hconn)

/-- The completed cut has finitely many topological boundary circles.
These are intrinsic components of the completed space, not ambient images. -/
theorem HyperbolicSurfaceModel.geodesicComplementCut_finite_circle_cuffs :
    IsClosed (GraphMinor.Surface.bd (HubbardCut M P s)) ∧
    (GraphMinor.Surface.cuffs (HubbardCut M P s)).Finite ∧
    ∀ C ∈ GraphMinor.Surface.cuffs (HubbardCut M P s), GraphMinor.Surface.IsOArc C :=
  GraphMinor.Surface.cuff_statement (HubbardCut M P s)
    (M.geodesicComplementCut_isSurface L hL hdis hgeo P hP s hcompact)

end LowDimensionalTopology.Geometry.Surfaces
