/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsPositiveCollar
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsCutEulerSum
public import LowDimensionalTopology.External.TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.MayerVietoris

/-!
# Genuine Euler additivity for all original finite geodesic cut pieces

The original surface is covered by its actual complement and the produced
open collar neighborhood. The collar neighborhood retracts to the original
cut and their open overlap retracts to the entire actual completed boundary.
Both have Euler characteristic zero. Mayer--Vietoris therefore gives the
sum of the Euler characteristics of all actual pieces, with their unchanged
original topology and literal compact completions. No pants assumption is
used anywhere in this cut-additivity theorem.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic
open LowDimensionalTopology.Unproved.Teichmuller

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X))
  (seed : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, M.discCover ⁻¹' P.val)
  (W : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, HubbardCutCompletion M P.val (seed P))
  (hL : L.Finite) (hdis : L.Pairwise Disjoint)
  (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
    Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
  (hcompact : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, IsCompact (closure P.val))

/-- The produced actual open neighborhood of the whole original cut has
finite CW type through its genuine collar contraction. -/
theorem geodesicCutCollar_finiteCWType :
    TauCeti.FiniteCWType (geodesicCutCollarNeighborhood M L seed W hL hdis hgeo hcompact) := by
  let := geodesicCut_finiteCWType M L hL hdis hgeo
  exact (geodesicCutCollarNeighborhoodHomotopyEquiv M L seed W hL hdis hgeo hcompact).symm.finiteCWType

/-- The actual original collar neighborhood contributes zero Euler
characteristic, through the original-point-preserving contraction. -/
theorem geodesicCutCollar_eulerChar :
    let _ := geodesicCutCollar_finiteCWType M L seed W hL hdis hgeo hcompact
    TauCeti.eulerChar (geodesicCutCollarNeighborhood M L seed W hL hdis hgeo hcompact) = 0 := by
  let := geodesicCut_finiteCWType M L hL hdis hgeo
  let := geodesicCutCollar_finiteCWType M L seed W hL hdis hgeo hcompact
  change TauCeti.eulerChar (geodesicCutCollarNeighborhood M L seed W hL hdis hgeo hcompact) = 0
  exact (geodesicCutCollarNeighborhoodHomotopyEquiv M L seed W hL hdis hgeo hcompact).symm.eulerChar_eq.trans
    (geodesicCut_eulerChar M L hL hdis hgeo)

include hL hdis hgeo hcompact

/-- Cutting finitely many actual disjoint single-traversal geodesics does
not change the Euler characteristic of their entire original complement. -/
theorem HyperbolicSurfaceModel.geodesicCut_eulerChar_eq_complement
    [TauCeti.FiniteCWType X] :
    let _ := M.geodesicComplementUnion_finiteCWType L hL hdis hgeo hcompact
    TauCeti.eulerChar X = TauCeti.eulerChar ↥((⋃₀ L)ᶜ) := by
  let seed := geodesicComplementComponentSeed M L
  have hgeo' : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, htrace⟩ := hgeo C hC
    exact ⟨q, htrace⟩
  let W := fun P : {P : Set X // P ∈ geodesicComplementComponents L} =>
    M.geodesicComplementCutCompletion L hL hgeo' P.val P.property (seed P)
  let := M.geodesicComplementUnion_finiteCWType L hL hdis hgeo hcompact
  let := geodesicCutCollar_finiteCWType M L seed W hL hdis hgeo hcompact
  let := geodesicCutPositiveCollar_finiteCWType M L seed W hL hdis hgeo hcompact
  have hMV := TauCeti.eulerChar_add_eulerChar_inter_of_union_eq_univ
    (isClosed_geodesicCut M L hL hgeo).isOpen_compl
    (isOpen_geodesicCutCollarNeighborhood M L seed W hL hdis hgeo hcompact)
    (geodesicCut_complement_union_collarNeighborhood M L seed W hL hdis hgeo hcompact)
  have hV := geodesicCutCollar_eulerChar M L seed W hL hdis hgeo hcompact
  have hI := geodesicCutPositiveCollar_eulerChar M L seed W hL hdis hgeo hcompact
  change TauCeti.eulerChar X = TauCeti.eulerChar ↥((⋃₀ L)ᶜ)
  simpa only [hV, hI, add_zero] using hMV

/-- The unchanged original surface Euler characteristic is the sum over
all actual original open components of any finite compact geodesic cut. -/
theorem HyperbolicSurfaceModel.geodesicCut_eulerChar_eq_sum
    [TauCeti.FiniteCWType X] [Fintype {P : Set X // P ∈ geodesicComplementComponents L}] :
    let _ (P : {P : Set X // P ∈ geodesicComplementComponents L}) :=
      M.geodesicComplement_finiteCWType L hL hdis hgeo P.val P.property (hcompact P)
    TauCeti.eulerChar X =
      ∑ P : {P : Set X // P ∈ geodesicComplementComponents L}, TauCeti.eulerChar P.val := by
  let := M.geodesicComplementUnion_finiteCWType L hL hdis hgeo hcompact
  let (P : {P : Set X // P ∈ geodesicComplementComponents L}) :=
    M.geodesicComplement_finiteCWType L hL hdis hgeo P.val P.property (hcompact P)
  change TauCeti.eulerChar X =
    ∑ P : {P : Set X // P ∈ geodesicComplementComponents L}, TauCeti.eulerChar P.val
  exact (M.geodesicCut_eulerChar_eq_complement L hL hdis hgeo hcompact).trans
    (M.geodesicComplementUnion_eulerChar_eq_sum L hL hdis hgeo hcompact)

include W in
/-- The same original Euler characteristic is exactly the sum over all
unchanged literal compact completed pieces. -/
theorem HyperbolicSurfaceModel.geodesicCut_eulerChar_eq_completed_sum
    [TauCeti.FiniteCWType X] [Fintype {P : Set X // P ∈ geodesicComplementComponents L}] :
    let _ (P : {P : Set X // P ∈ geodesicComplementComponents L}) :=
      M.geodesicComplementCut_finiteCWType L hL hdis hgeo P.val P.property (seed P) (hcompact P)
    TauCeti.eulerChar X =
      ∑ P : {P : Set X // P ∈ geodesicComplementComponents L},
        TauCeti.eulerChar (HubbardCut M P.val (seed P)) := by
  let := M.geodesicComplementUnion_finiteCWType L hL hdis hgeo hcompact
  let (P : {P : Set X // P ∈ geodesicComplementComponents L}) :=
    M.geodesicComplementCut_finiteCWType L hL hdis hgeo P.val P.property (seed P) (hcompact P)
  change TauCeti.eulerChar X =
    ∑ P : {P : Set X // P ∈ geodesicComplementComponents L},
      TauCeti.eulerChar (HubbardCut M P.val (seed P))
  exact (M.geodesicCut_eulerChar_eq_complement L hL hdis hgeo hcompact).trans
    (M.geodesicComplementUnion_eulerChar_eq_completed_sum L hL hdis hgeo hcompact seed W)

end LowDimensionalTopology.Geometry.Surfaces
