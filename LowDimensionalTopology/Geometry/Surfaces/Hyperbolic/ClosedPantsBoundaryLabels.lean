/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsCuffPairing
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsReconstruction

/-!
# The topology of all actual two-sided cuff labels

The entire boundary of all actual completed pieces is homeomorphic to the
disjoint union, over original cuffs, of their two complete original-point
copies. The map is the inverse of the actual projection homeomorphism on
each entire intrinsic cuff. This is a topological realization of the full
two-copy census, retaining the original component and point.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic
open LowDimensionalTopology.Geometry.Teichmuller

/-- Forgetting only a predicate in each summand is injective on the
whole disjoint union. -/
theorem sigmaSubtypeVal_injective {ι : Type*} {Y : ι → Type*} (p : ∀ i, Y i → Prop) :
    Function.Injective (fun a : Σ i, {y : Y i // p i y} => (⟨a.1, a.2.val⟩ : Σ i, Y i)) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hij : i = j := (Sigma.mk.inj h).1
  cases hij
  exact congrArg (Sigma.mk i) (Subtype.ext (eq_of_heq (Sigma.mk.inj h).2))

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X))
  (seed : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, M.discCover ⁻¹' P.val)
  (W : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, HubbardCutCompletion M P.val (seed P))

/-- The full actual boundary of every literal completed component, with
the topological disjoint-union structure. -/
abbrev geodesicCompletedBoundary : Type :=
  Σ P : {P : Set X // P ∈ geodesicComplementComponents L},
    GraphMinor.Surface.bd (HubbardCut M P.val (seed P))

/-- The full original projection of all actual completed boundary points. -/
def geodesicCompletedBoundaryProjection : C(geodesicCompletedBoundary M L seed, X) where
  toFun := fun p => (W p.1).projection p.2.val
  continuous_toFun := continuous_sigma fun P => (W P).projection.continuous.comp continuous_subtype_val

/-- Two actual intrinsic cuff copies sharing one completed point are the
same copy. The point lies in a unique intrinsic boundary component. -/
theorem geodesicCompletedCuffCopy_eq_of_point_eq
    (T : Set X) (I J : geodesicCompletedCuffCopies M L seed W T)
    (a : I.2.val.val) (b : J.2.val.val)
    (h : (⟨I.1, a.val⟩ : geodesicCompletedCut M L seed) = ⟨J.1, b.val⟩) : I = J := by
  rcases I with ⟨P, C, hCT⟩
  rcases J with ⟨Q, D, hDT⟩
  have hPQ : P = Q := (Sigma.mk.inj h).1
  cases hPQ
  have hab : a.val = b.val := eq_of_heq (Sigma.mk.inj h).2
  have hCD : C = D := by
    apply Subtype.ext
    obtain ⟨z, _hz, hzC⟩ := C.property
    obtain ⟨w, _hw, hwD⟩ := D.property
    have haCompC : a.val ∈ connectedComponentIn
        (GraphMinor.Surface.bd (HubbardCut M P.val (seed P))) z := by
      rw [hzC]
      exact a.property
    have hC := connectedComponentIn_eq haCompC
    have haD : a.val ∈ D.val := by rw [hab]; exact b.property
    have haComp : a.val ∈ connectedComponentIn
        (GraphMinor.Surface.bd (HubbardCut M P.val (seed P))) w := by
      rw [hwD]
      exact haD
    have hD := connectedComponentIn_eq haComp
    exact (hzC.symm.trans hC).trans (hwD.symm.trans hD).symm
  exact congrArg (Sigma.mk P) (Subtype.ext hCD)

variable (hL : L.Finite) (hdis : L.Pairwise Disjoint)
  (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
    Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
  (hcompact : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, IsCompact (closure P.val))

/-- One complete original cuff-point copy in its actual completed
boundary component, using the inverse of its actual original projection. -/
def geodesicCompletedBoundaryLabelPoint (T : L) (k : Fin 2) :
    C(T.val, geodesicCompletedBoundary M L seed) := by
  let I := geodesicCompletedCuffAtSide M L seed W hL hdis hgeo hcompact T.val T.property k
  let E := geodesicCompletedCuffCopyProjectionHomeomorph M L seed W hL hdis hgeo hcompact T.val I
  have hbd (a : I.2.val.val) : a.val ∈ GraphMinor.Surface.bd (HubbardCut M I.1.val (seed I.1)) := by
    obtain ⟨z, _hz, hzC⟩ := I.2.val.property
    have ha : a.val ∈ connectedComponentIn
        (GraphMinor.Surface.bd (HubbardCut M I.1.val (seed I.1))) z := by
      rw [hzC]
      exact a.property
    exact connectedComponentIn_subset _ _ ha
  exact ⟨fun x => ⟨I.1, (E.symm x).val, hbd (E.symm x)⟩,
    continuous_sigmaMk.comp ((continuous_subtype_val.comp E.symm.continuous).subtype_mk _)⟩

/-- Every original point is retained literally by its labelled actual
boundary-copy map. -/
theorem geodesicCompletedBoundaryLabelPoint_projection (T : L) (k : Fin 2) (x : T.val) :
    geodesicCompletedBoundaryProjection M L seed W
      (geodesicCompletedBoundaryLabelPoint M L seed W hL hdis hgeo hcompact T k x) = x.val := by
  let I := geodesicCompletedCuffAtSide M L seed W hL hdis hgeo hcompact T.val T.property k
  let E := geodesicCompletedCuffCopyProjectionHomeomorph M L seed W hL hdis hgeo hcompact T.val I
  change (W I.1).projection (E.symm x).val = x.val
  exact (geodesicCompletedCuffCopyProjectionHomeomorph_coe M L seed W hL hdis hgeo hcompact T.val I _).symm.trans
    (congrArg Subtype.val (E.apply_symm_apply x))

/-- The complete actual topological two-copy boundary map. -/
def geodesicCompletedBoundaryLabelMap :
    C((Σ T : L, Σ _k : Fin 2, T.val), geodesicCompletedBoundary M L seed) where
  toFun p := geodesicCompletedBoundaryLabelPoint M L seed W hL hdis hgeo hcompact p.1 p.2.1 p.2.2
  continuous_toFun := continuous_sigma fun T => continuous_sigma fun k =>
    (geodesicCompletedBoundaryLabelPoint M L seed W hL hdis hgeo hcompact T k).continuous

/-- Distinct original cuff points and distinct actual sides remain
distinct in the complete literal boundary family. -/
theorem geodesicCompletedBoundaryLabelMap_injective :
    Function.Injective (geodesicCompletedBoundaryLabelMap M L seed W hL hdis hgeo hcompact) := by
  rintro ⟨T, k, x⟩ ⟨U, l, y⟩ h
  have hxy : x.val = y.val := by
    have hh := congrArg (geodesicCompletedBoundaryProjection M L seed W) h
    simpa only [geodesicCompletedBoundaryLabelMap, ContinuousMap.coe_mk,
      geodesicCompletedBoundaryLabelPoint_projection] using hh
  have hTU : T = U := by
    apply Subtype.ext
    by_contra hn
    exact disjoint_left.mp (hdis T.property U.property hn) x.property (hxy.symm ▸ y.property)
  cases hTU
  let I := geodesicCompletedCuffAtSide M L seed W hL hdis hgeo hcompact T.val T.property k
  let J := geodesicCompletedCuffAtSide M L seed W hL hdis hgeo hcompact T.val T.property l
  let E := geodesicCompletedCuffCopyProjectionHomeomorph M L seed W hL hdis hgeo hcompact T.val I
  let F := geodesicCompletedCuffCopyProjectionHomeomorph M L seed W hL hdis hgeo hcompact T.val J
  have hp : (⟨I.1, (E.symm x).val⟩ : geodesicCompletedCut M L seed) = ⟨J.1, (F.symm y).val⟩ :=
    congrArg (fun b : geodesicCompletedBoundary M L seed => (⟨b.1, b.2.val⟩ : geodesicCompletedCut M L seed)) h
  have hIJ := geodesicCompletedCuffCopy_eq_of_point_eq M L seed W T.val I J (E.symm x) (F.symm y) hp
  have hkl : k = l :=
    (geodesicCompletedCuffCopiesEquivFinTwo M L seed W hL hdis hgeo hcompact T.val T.property).symm.injective hIJ
  cases hkl
  exact congrArg (Sigma.mk T) (congrArg (Sigma.mk k) (Subtype.ext hxy))

/-- Every actual completed boundary point has one of the two original
cuff-side labels; completeness follows from the genuine full fibre census. -/
theorem geodesicCompletedBoundaryLabelMap_surjective :
    Function.Surjective (geodesicCompletedBoundaryLabelMap M L seed W hL hdis hgeo hcompact) := by
  intro b
  let x := (W b.1).projection b.2.val
  have hxcut : x ∈ ⋃₀ L :=
    (geodesicCompletedCut_boundary_iff M L seed W hL hdis hgeo ⟨b.1, b.2.val⟩).mp b.2.property
  obtain ⟨T, hTL, hxT⟩ := mem_sUnion.mp hxcut
  let U : L := ⟨T, hTL⟩
  let xT : U.val := ⟨x, hxT⟩
  let f (k : Fin 2) : geodesicCompletedCutFiber M L seed W x :=
    let c := geodesicCompletedBoundaryLabelMap M L seed W hL hdis hgeo hcompact ⟨U, k, xT⟩
    ⟨c.1, c.2.val, geodesicCompletedBoundaryLabelPoint_projection M L seed W hL hdis hgeo hcompact U k xT⟩
  have hf : Function.Injective f := by
    intro k l hkl
    have hp := congrArg (fun z : geodesicCompletedCutFiber M L seed W x =>
      (⟨z.1, z.2.val⟩ : geodesicCompletedCut M L seed)) hkl
    have hb := sigmaSubtypeVal_injective
      (fun (P : {P : Set X // P ∈ geodesicComplementComponents L}) (a : HubbardCut M P.val (seed P)) =>
        a ∈ GraphMinor.Surface.bd (HubbardCut M P.val (seed P))) hp
    have hi := geodesicCompletedBoundaryLabelMap_injective M L seed W hL hdis hgeo hcompact hb
    exact congrArg (fun p : Σ T : L, Σ _k : Fin 2, T.val => p.2.1) hi
  have hcard := geodesicCompletedCutFiber_card_eq_two M L seed W hL hdis hgeo x hxcut
  let : Finite (geodesicCompletedCutFiber M L seed W x) := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  have hbij : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨hf, by rw [Nat.card_fin, hcard]⟩
  obtain ⟨k, hk⟩ := hbij.2 ⟨b.1, b.2.val, rfl⟩
  refine ⟨⟨U, k, xT⟩, ?_⟩
  apply sigmaSubtypeVal_injective
    (fun (P : {P : Set X // P ∈ geodesicComplementComponents L}) (a : HubbardCut M P.val (seed P)) =>
      a ∈ GraphMinor.Surface.bd (HubbardCut M P.val (seed P)))
  exact congrArg (fun z : geodesicCompletedCutFiber M L seed W x =>
    (⟨z.1, z.2.val⟩ : geodesicCompletedCut M L seed)) hk

/-- The full intrinsic boundary topology is exactly the two complete
original cuff-point copies, through their actual original projections. -/
def geodesicCompletedBoundaryLabelHomeomorph :
    (Σ T : L, Σ _k : Fin 2, T.val) ≃ₜ geodesicCompletedBoundary M L seed := by
  let : Finite L := hL.to_subtype
  let (T : L) : CompactSpace T.val := by
    obtain ⟨q, _hq, htrace⟩ := hgeo T.val T.property
    exact isCompact_iff_compactSpace.mp (htrace ▸ q.isCompact_trace)
  let (P : {P : Set X // P ∈ geodesicComplementComponents L}) :
      T2Space (HubbardCut M P.val (seed P)) := by
    let := (pantsNielsenExtensionRiemannSurface M P.val (seed P)).t2Space
    exact (hubbardCutClosedKernelHomeomorph M P.val (seed P)).isEmbedding.t2Space
  let F := geodesicCompletedBoundaryLabelMap M L seed W hL hdis hgeo hcompact
  exact (Equiv.ofBijective F
    ⟨geodesicCompletedBoundaryLabelMap_injective M L seed W hL hdis hgeo hcompact,
      geodesicCompletedBoundaryLabelMap_surjective M L seed W hL hdis hgeo hcompact⟩).toHomeomorphOfContinuousClosed
    F.continuous F.continuous.isClosedMap

/-- The full boundary homeomorphism preserves the actual original cuff
point on each of its two copies. -/
theorem geodesicCompletedBoundaryLabelHomeomorph_projection
    (p : Σ T : L, Σ _k : Fin 2, T.val) :
    geodesicCompletedBoundaryProjection M L seed W
      (geodesicCompletedBoundaryLabelHomeomorph M L seed W hL hdis hgeo hcompact p) = p.2.2.val :=
  geodesicCompletedBoundaryLabelPoint_projection M L seed W hL hdis hgeo hcompact p.1 p.2.1 p.2.2

end LowDimensionalTopology.Geometry.Surfaces
