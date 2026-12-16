/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsCollars
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsOpenPieces

/-!
# The same original open piece and its actual compact completion have equal Euler characteristic

The whole intrinsic boundary has a produced topological collar. Pushing that
collar inward proves that the actual original inclusion is a homotopy
equivalence. In particular every original open piece of a finite compact cut
has genuine finite CW type, and its Euler characteristic is that of the same
literal completed piece. No pants classification is needed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic
open LowDimensionalTopology.Geometry.Teichmuller

/-- An actual embedding onto the intrinsic interior of a compact C0
half-space-charted surface is a homotopy equivalence, by its produced collar. -/
def halfSpaceBoundaryComplementHomotopyEquiv
    {Y Z : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] [TopologicalSpace Z]
    (ι : Z → Y) (hι : IsEmbedding ι) (hr : range ι = (GraphMinor.Surface.bd Y)ᶜ) : Z ≃ₕ Y := by
  let : CompactSpace (GraphMinor.Surface.bd Y) := isCompact_iff_compactSpace.mp
    (GraphMinor.Surface.cuff_statement Y isSurface_of_halfSpaceChartedSpace).1.isCompact
  let h := TauCeti.isCollared_iff.mp (halfSpaceChartedSpace_boundary_isCollared (Y := Y))
  let c := Classical.choose h
  have hc : TauCeti.IsCollar (Subtype.val : GraphMinor.Surface.bd Y → Y) c := Classical.choose_spec h
  exact hc.homotopyEquivOfRangeEq hι (by rw [Subtype.range_coe]; exact hr)

/-- The forward map of the collar homotopy equivalence is the given actual
embedding, pointwise on the unchanged original carrier. -/
theorem halfSpaceBoundaryComplementHomotopyEquiv_coe
    {Y Z : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] [TopologicalSpace Z]
    (ι : Z → Y) (hι : IsEmbedding ι) (hr : range ι = (GraphMinor.Surface.bd Y)ᶜ) :
    ⇑(halfSpaceBoundaryComplementHomotopyEquiv ι hι hr) = ι := by
  simp only [halfSpaceBoundaryComplementHomotopyEquiv, TauCeti.IsCollar.coe_homotopyEquivOfRangeEq]

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X)) (hL : L.Finite)
  (hdis : L.Pairwise Disjoint)
  (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
    Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
  (P : Set X) (hP : P ∈ geodesicComplementComponents L)
  (s : M.discCover ⁻¹' P) (hcompact : IsCompact (closure P))

/-- The original open cut piece is homotopy equivalent to its actual
literal compact completion, by the unchanged original inclusion. -/
def HyperbolicSurfaceModel.geodesicComplementCutInteriorHomotopyEquiv
    (W : HubbardCutCompletion M P s) : P ≃ₕ HubbardCut M P s := by
  let := (pantsNielsenExtensionRiemannSurface M P s).t2Space
  let : T2Space (HubbardCut M P s) := (hubbardCutClosedKernelHomeomorph M P s).isEmbedding.t2Space
  let := M.geodesicComplementCut_compactSpace P s L hL hdis hgeo hP hcompact
  let := M.geodesicComplementCut_chartedSpace L hL hdis hgeo P hP s
  exact halfSpaceBoundaryComplementHomotopyEquiv W.inclusion W.inclusion_open.isEmbedding (by
    rw [M.geodesicComplementCut_boundary_eq L hL (fun C hC => by
      obtain ⟨q, _hq, htrace⟩ := hgeo C hC
      exact ⟨q, htrace⟩) P hP s W, compl_compl])

/-- The homotopy equivalence uses exactly the original completion's
inclusion, so its induced invariants belong to the same actual piece. -/
theorem HyperbolicSurfaceModel.geodesicComplementCutInteriorHomotopyEquiv_coe
    (W : HubbardCutCompletion M P s) :
    ⇑(M.geodesicComplementCutInteriorHomotopyEquiv L hL hdis hgeo P hP s hcompact W) = W.inclusion := by
  simp only [HyperbolicSurfaceModel.geodesicComplementCutInteriorHomotopyEquiv,
    halfSpaceBoundaryComplementHomotopyEquiv_coe]

include hL hdis hgeo hP hcompact in
/-- Compactness of the actual completed piece produces finite CW type
for the unchanged original open piece. -/
theorem HyperbolicSurfaceModel.geodesicComplement_finiteCWType : TauCeti.FiniteCWType P := by
  let s := geodesicComplementComponentSeed M L ⟨P, hP⟩
  have hgeo' : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, htrace⟩ := hgeo C hC
    exact ⟨q, htrace⟩
  let W := M.geodesicComplementCutCompletion L hL hgeo' P hP s
  let := M.geodesicComplementCut_finiteCWType L hL hdis hgeo P hP s hcompact
  exact (M.geodesicComplementCutInteriorHomotopyEquiv L hL hdis hgeo P hP s hcompact W).finiteCWType

/-- The Euler characteristic of the entire original open piece is exactly
that of the same literal compact completed cut. Both CW-type facts are outputs. -/
theorem HyperbolicSurfaceModel.geodesicComplementCut_eulerChar_eq
    (W : HubbardCutCompletion M P s) :
    let _ := M.geodesicComplement_finiteCWType L hL hdis hgeo P hP hcompact
    let _ := M.geodesicComplementCut_finiteCWType L hL hdis hgeo P hP s hcompact
    TauCeti.eulerChar P = TauCeti.eulerChar (HubbardCut M P s) := by
  let := M.geodesicComplement_finiteCWType L hL hdis hgeo P hP hcompact
  let := M.geodesicComplementCut_finiteCWType L hL hdis hgeo P hP s hcompact
  exact (M.geodesicComplementCutInteriorHomotopyEquiv L hL hdis hgeo P hP s hcompact W).eulerChar_eq

end LowDimensionalTopology.Geometry.Surfaces
