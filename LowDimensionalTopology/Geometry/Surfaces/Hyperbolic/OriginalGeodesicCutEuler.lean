/-
Copyright (c) 2026 gpt-lean-low-dimensional-topology contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology contributors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutHalfSpaceCharts
public import LowDimensionalTopology.Geometry.Surfaces.Topology.FiniteTriangulationEuler

/-!
# Actual triangulations and Euler characteristic of compact geodesic cuts

The literal Hubbard cut already has a genuine half-space atlas and is compact
when its original piece has compact ambient closure. Moise supplies an actual
finite geometric triangulation of this same carrier. Its real two-dimensional
cells give the singular-homology vanishing and Euler formula, without assuming
a triangulation, homology or CW certificate from the caller.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory Limits Module
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic
open LowDimensionalTopology.Geometry.Teichmuller
variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X))

/-- A genuine finite geometric triangulation of the same literal completed cut. -/
def HyperbolicSurfaceModel.geodesicComplementCut_geometricTriangulation
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)
    (hcompact : IsCompact (closure P)) :
    LeanEval.Topology.ClassificationOfSurfaces.GeometricTriangulation (HubbardCut M P s) := by
  let := (pantsNielsenExtensionRiemannSurface M P s).t2Space
  let : T2Space (HubbardCut M P s) := (hubbardCutClosedKernelHomeomorph M P s).isEmbedding.t2Space
  let := M.geodesicComplementCut_chartedSpace L hL hdis hgeo P hP s
  let := M.geodesicComplementCut_compactSpace P s L hL hdis hgeo hP hcompact
  have hgeo' : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, htrace⟩ := hgeo C hC
    exact ⟨q, htrace⟩
  obtain ⟨hopen, hconn⟩ := M.geodesicComplement_open_pathConnected L hL hgeo' P hP
  let := hubbardCut_connectedSpace M P s hopen hconn
  exact (LeanEval.Topology.ClassificationOfSurfaces.moise_triangulation (HubbardCut M P s)).some

/-- The actual two-dimensional triangulation kills all higher rational homology. -/
theorem HyperbolicSurfaceModel.geodesicComplementCut_higherRationalHomology_isZero
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)
    (hcompact : IsCompact (closure P)) (n : ℕ) (hn : 2 < n) :
    IsZero (originalRationalHomology (HubbardCut M P s) n) :=
  geometricTriangulation_higherRationalHomology_isZero
    (M.geodesicComplementCut_geometricTriangulation L hL hdis hgeo P hP s hcompact) n hn

/-- The exact Euler formula on the original completed cut, without a supplied
higher-homology-vanishing hypothesis. -/
theorem HyperbolicSurfaceModel.geodesicComplementCut_eulerChar_eq_betti
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)
    (hcompact : IsCompact (closure P)) :
    let := M.geodesicComplementCut_finiteCWType L hL hdis hgeo P hP s hcompact
    TauCeti.eulerChar (HubbardCut M P s) =
      (finrank ℚ (originalRationalHomology (HubbardCut M P s) 0) : ℤ) -
        finrank ℚ (originalRationalHomology (HubbardCut M P s) 1) +
        finrank ℚ (originalRationalHomology (HubbardCut M P s) 2) := by
  let := M.geodesicComplementCut_finiteCWType L hL hdis hgeo P hP s hcompact
  exact originalEulerChar_eq_betti_of_higherHomology_zero (HubbardCut M P s)
    (M.geodesicComplementCut_higherRationalHomology_isZero L hL hdis hgeo P hP s hcompact)

end LowDimensionalTopology.Geometry.Surfaces
