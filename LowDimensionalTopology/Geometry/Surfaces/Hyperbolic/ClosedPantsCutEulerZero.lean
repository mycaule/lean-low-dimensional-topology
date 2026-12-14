/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsBoundaryLabels
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsFiniteSums
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NegativeEulerNonElementary
public import LowDimensionalTopology.External.TauCeti.Topology.CWComplex.Classical.Circle

/-!
# The actual cut and its entire two-sided boundary have Euler characteristic zero

Each unchanged original simple geodesic trace is homeomorphic to the circle.
The original disjoint cut and all actual completed boundary copies therefore
have produced finite CW type and Euler characteristic zero.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic
open LowDimensionalTopology.Unproved.Teichmuller

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R)

/-- A full single-traversal actual geodesic trace is the unchanged
geometric circle, without any ambient compactness hypothesis. -/
def OriginalClosedGeodesic.traceCircleHomeomorph
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) :
    range q.curve ≃ₜ Circle := by
  let := R.t2Space
  have hcont : Continuous (q.periodic.lift : AddCircle (1 : ℝ) → X) :=
    continuous_coinduced_dom.2 q.continuous
  have hrange : range (q.periodic.lift : AddCircle (1 : ℝ) → X) = range q.curve := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      induction z using QuotientAddGroup.induction_on with
      | H t => exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨(t : AddCircle (1 : ℝ)), q.periodic.lift_coe t⟩
  exact ((hcont.isClosedEmbedding hq).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hrange)).symm.trans (AddCircle.homeomorphCircle one_ne_zero)

variable (L : Set (Set X)) (hL : L.Finite) (hdis : L.Pairwise Disjoint)
  (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
    Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)

include hgeo

/-- Every actual original cuff has produced finite CW type. -/
theorem geodesicCuff_finiteCWType (T : L) : TauCeti.FiniteCWType T.val := by
  obtain ⟨q, hq, htrace⟩ := hgeo T.val T.property
  exact ((Homeomorph.setCongr htrace.symm).trans (q.traceCircleHomeomorph M hq)).finiteCWType

/-- Every unchanged actual original cuff has Euler characteristic zero. -/
theorem geodesicCuff_eulerChar (T : L) :
    let _ := geodesicCuff_finiteCWType M L hgeo T
    TauCeti.eulerChar T.val = 0 := by
  let := geodesicCuff_finiteCWType M L hgeo T
  obtain ⟨q, hq, htrace⟩ := hgeo T.val T.property
  let E := (Homeomorph.setCongr htrace.symm).trans (q.traceCircleHomeomorph M hq)
  change TauCeti.eulerChar T.val = 0
  rw [E.eulerChar_eq]
  exact circle_eulerChar inferInstance

include hL hdis

/-- The original geometric disjoint cuff union is the actual topological
disjoint union of its unchanged complete traces. -/
def geodesicCutFamilyHomeomorph : (Σ T : L, T.val) ≃ₜ ↥(⋃₀ L) := by
  let := R.t2Space
  let : Finite L := hL.to_subtype
  let (T : L) : CompactSpace T.val := by
    obtain ⟨q, _hq, htrace⟩ := hgeo T.val T.property
    exact isCompact_iff_compactSpace.mp (htrace ▸ q.isCompact_trace)
  let f : C((Σ T : L, T.val), ↥(⋃₀ L)) :=
    ⟨fun p => ⟨p.2.val, mem_sUnion.mpr ⟨p.1.val, p.1.property, p.2.property⟩⟩,
      (continuous_sigma fun _ => continuous_subtype_val).subtype_mk _⟩
  have hfi : Function.Injective f := by
    rintro ⟨T, x⟩ ⟨U, y⟩ h
    have hxy : x.val = y.val := congrArg Subtype.val h
    have hTU : T = U := by
      apply Subtype.ext
      by_contra hn
      exact disjoint_left.mp (hdis T.property U.property hn) x.property (hxy.symm ▸ y.property)
    cases hTU
    exact congrArg (Sigma.mk T) (Subtype.ext hxy)
  have hfs : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨T, hT, hxT⟩ := mem_sUnion.mp hx
    exact ⟨⟨⟨T, hT⟩, x, hxT⟩, rfl⟩
  exact (Equiv.ofBijective f ⟨hfi, hfs⟩).toHomeomorphOfContinuousClosed
    f.continuous f.continuous.isClosedMap

/-- The entire unchanged original finite cut has produced finite CW type. -/
theorem geodesicCut_finiteCWType : TauCeti.FiniteCWType ↥(⋃₀ L) := by
  let : Finite L := hL.to_subtype
  let (T : L) := geodesicCuff_finiteCWType M L hgeo T
  let := finiteCWType_sigma (fun T : L => T.val)
  exact (geodesicCutFamilyHomeomorph M L hL hdis hgeo).symm.finiteCWType

/-- The Euler characteristic of the unchanged original finite cut is zero. -/
theorem geodesicCut_eulerChar :
    let _ := geodesicCut_finiteCWType M L hL hdis hgeo
    TauCeti.eulerChar ↥(⋃₀ L) = 0 := by
  let : Finite L := hL.to_subtype
  let : Fintype L := Fintype.ofFinite L
  let (T : L) := geodesicCuff_finiteCWType M L hgeo T
  let := finiteCWType_sigma (fun T : L => T.val)
  let := geodesicCut_finiteCWType M L hL hdis hgeo
  change TauCeti.eulerChar ↥(⋃₀ L) = 0
  rw [(geodesicCutFamilyHomeomorph M L hL hdis hgeo).symm.eulerChar_eq,
    eulerChar_sigma]
  exact Finset.sum_eq_zero fun T _ => geodesicCuff_eulerChar M L hgeo T

variable
  (seed : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, M.discCover ⁻¹' P.val)
  (W : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, HubbardCutCompletion M P.val (seed P))
  (hcompact : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, IsCompact (closure P.val))

include W hcompact

/-- The full literal boundary of all actual compact completed pieces has
produced finite CW type. -/
theorem geodesicCompletedBoundary_finiteCWType :
    TauCeti.FiniteCWType (geodesicCompletedBoundary M L seed) := by
  let : Finite L := hL.to_subtype
  let (T : L) := geodesicCuff_finiteCWType M L hgeo T
  let (T : L) := finiteCWType_sigma (fun _k : Fin 2 => T.val)
  let := finiteCWType_sigma (fun T : L => Σ _k : Fin 2, T.val)
  exact (geodesicCompletedBoundaryLabelHomeomorph M L seed W hL hdis hgeo hcompact).symm.finiteCWType

/-- Both complete actual sides of every original cuff contribute zero
Euler characteristic to the full literal completed boundary. -/
theorem geodesicCompletedBoundary_eulerChar :
    let _ := geodesicCompletedBoundary_finiteCWType M L hL hdis hgeo seed W hcompact
    TauCeti.eulerChar (geodesicCompletedBoundary M L seed) = 0 := by
  let : Finite L := hL.to_subtype
  let : Fintype L := Fintype.ofFinite L
  let (T : L) := geodesicCuff_finiteCWType M L hgeo T
  let (T : L) := finiteCWType_sigma (fun _k : Fin 2 => T.val)
  let := finiteCWType_sigma (fun T : L => Σ _k : Fin 2, T.val)
  let := geodesicCompletedBoundary_finiteCWType M L hL hdis hgeo seed W hcompact
  change TauCeti.eulerChar (geodesicCompletedBoundary M L seed) = 0
  rw [(geodesicCompletedBoundaryLabelHomeomorph M L seed W hL hdis hgeo hcompact).symm.eulerChar_eq,
    eulerChar_sigma]
  apply Finset.sum_eq_zero
  intro T _hT
  rw [eulerChar_sigma]
  exact Finset.sum_eq_zero fun _k _ => geodesicCuff_eulerChar M L hgeo T

end LowDimensionalTopology.Geometry.Surfaces
