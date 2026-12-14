/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsHomotopyEuler
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsFiniteSums

/-!
# The Euler characteristic of the full actual cut complement

The entire original complement has finite CW type. Its Euler characteristic
is the sum over all actual open pieces, and also the sum over their unchanged
literal completed cuts. The two equalities use produced homotopy equivalences
and the genuine disjoint-union topology, with no pants premise.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic
open LowDimensionalTopology.Unproved.Teichmuller

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X)) (hL : L.Finite)
  (hdis : L.Pairwise Disjoint)
  (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
    Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
  (hcompact : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, IsCompact (closure P.val))

include hL hdis hgeo hcompact

/-- The entire actual original complement has finite CW type, produced
from all of its actual compact completed components. -/
theorem HyperbolicSurfaceModel.geodesicComplementUnion_finiteCWType :
    TauCeti.FiniteCWType ↥((⋃₀ L)ᶜ) := by
  let : Finite {P : Set X // P ∈ geodesicComplementComponents L} :=
    (finite_geodesicComplementComponents L hL hdis hgeo).to_subtype
  let (P : {P : Set X // P ∈ geodesicComplementComponents L}) : TauCeti.FiniteCWType P.val :=
    M.geodesicComplement_finiteCWType L hL hdis hgeo P.val P.property (hcompact P)
  let := finiteCWType_sigma (fun P : {P : Set X // P ∈ geodesicComplementComponents L} => P.val)
  exact (geodesicOpenCutHomeomorph M L hL (fun C hC => by
    obtain ⟨q, _hq, htrace⟩ := hgeo C hC
    exact ⟨q, htrace⟩)).symm.finiteCWType

/-- The Euler characteristic of the whole original cut complement is the
sum of those of all actual original open components. -/
theorem HyperbolicSurfaceModel.geodesicComplementUnion_eulerChar_eq_sum
    [Fintype {P : Set X // P ∈ geodesicComplementComponents L}] :
    let _ := M.geodesicComplementUnion_finiteCWType L hL hdis hgeo hcompact
    let _ (P : {P : Set X // P ∈ geodesicComplementComponents L}) :=
      M.geodesicComplement_finiteCWType L hL hdis hgeo P.val P.property (hcompact P)
    TauCeti.eulerChar ↥((⋃₀ L)ᶜ) =
      ∑ P : {P : Set X // P ∈ geodesicComplementComponents L}, TauCeti.eulerChar P.val := by
  let := M.geodesicComplementUnion_finiteCWType L hL hdis hgeo hcompact
  let (P : {P : Set X // P ∈ geodesicComplementComponents L}) : TauCeti.FiniteCWType P.val :=
    M.geodesicComplement_finiteCWType L hL hdis hgeo P.val P.property (hcompact P)
  let := finiteCWType_sigma (fun P : {P : Set X // P ∈ geodesicComplementComponents L} => P.val)
  change TauCeti.eulerChar ↥((⋃₀ L)ᶜ) =
    ∑ P : {P : Set X // P ∈ geodesicComplementComponents L}, TauCeti.eulerChar P.val
  rw [(geodesicOpenCutHomeomorph M L hL (fun C hC => by
    obtain ⟨q, _hq, htrace⟩ := hgeo C hC
    exact ⟨q, htrace⟩)).symm.eulerChar_eq,
    eulerChar_sigma (fun P : {P : Set X // P ∈ geodesicComplementComponents L} => P.val)]

/-- The same complete original complement has Euler characteristic equal
to the sum over the genuine literal completed pieces. -/
theorem HyperbolicSurfaceModel.geodesicComplementUnion_eulerChar_eq_completed_sum
    [Fintype {P : Set X // P ∈ geodesicComplementComponents L}]
    (seed : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, M.discCover ⁻¹' P.val)
    (W : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, HubbardCutCompletion M P.val (seed P)) :
    let _ := M.geodesicComplementUnion_finiteCWType L hL hdis hgeo hcompact
    let _ (P : {P : Set X // P ∈ geodesicComplementComponents L}) :=
      M.geodesicComplementCut_finiteCWType L hL hdis hgeo P.val P.property (seed P) (hcompact P)
    TauCeti.eulerChar ↥((⋃₀ L)ᶜ) =
      ∑ P : {P : Set X // P ∈ geodesicComplementComponents L},
        TauCeti.eulerChar (HubbardCut M P.val (seed P)) := by
  let := M.geodesicComplementUnion_finiteCWType L hL hdis hgeo hcompact
  let (P : {P : Set X // P ∈ geodesicComplementComponents L}) : TauCeti.FiniteCWType P.val :=
    M.geodesicComplement_finiteCWType L hL hdis hgeo P.val P.property (hcompact P)
  let (P : {P : Set X // P ∈ geodesicComplementComponents L}) :
      TauCeti.FiniteCWType (HubbardCut M P.val (seed P)) :=
    M.geodesicComplementCut_finiteCWType L hL hdis hgeo P.val P.property (seed P) (hcompact P)
  change TauCeti.eulerChar ↥((⋃₀ L)ᶜ) =
    ∑ P : {P : Set X // P ∈ geodesicComplementComponents L}, TauCeti.eulerChar (HubbardCut M P.val (seed P))
  rw [M.geodesicComplementUnion_eulerChar_eq_sum L hL hdis hgeo hcompact]
  apply Finset.sum_congr rfl
  intro P _hP
  exact M.geodesicComplementCut_eulerChar_eq L hL hdis hgeo P.val P.property (seed P) (hcompact P) (W P)

end LowDimensionalTopology.Geometry.Surfaces
