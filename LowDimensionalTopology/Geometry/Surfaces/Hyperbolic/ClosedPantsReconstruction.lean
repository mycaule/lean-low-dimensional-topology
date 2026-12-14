/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsBoundaryIncidence
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteGeodesicComponents
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutFrontierCensus
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Recovering the original surface from all actual completed cut components

The disjoint union of the literal completed pieces maps onto the unchanged
original surface. Its fibres have cardinality one off the cut and two on the
cut. For compact component closures this is a genuine quotient map, and its
kernel quotient is homeomorphic to the original surface. Thus the boundary
incidence census describes the actual gluing topology.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped Classical

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic Mobius
open LowDimensionalTopology.Unproved.Teichmuller

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X))
  (seed : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, M.discCover ⁻¹' P.val)
  (W : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, HubbardCutCompletion M P.val (seed P))

/-- The topological disjoint union of all literal actual completed pieces. -/
abbrev geodesicCompletedCut : Type :=
  Σ P : {P : Set X // P ∈ geodesicComplementComponents L}, HubbardCut M P.val (seed P)

/-- The actual original projection on the whole disjoint union of all
literal completed pieces. -/
def geodesicCompletedCutProjection : C(geodesicCompletedCut M L seed, X) where
  toFun := fun a => (W a.1).projection a.2
  continuous_toFun := continuous_sigma fun P => (W P).projection.continuous

variable (hL : L.Finite) (hdis : L.Pairwise Disjoint)
  (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
    Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)

include hL hdis hgeo in
/-- A completed point is on its intrinsic boundary exactly when its
unchanged original projection lies on an actual cutting geodesic. -/
theorem geodesicCompletedCut_boundary_iff
    (a : geodesicCompletedCut M L seed) :
    a.2 ∈ GraphMinor.Surface.bd (HubbardCut M a.1.val (seed a.1)) ↔
      geodesicCompletedCutProjection M L seed W a ∈ ⋃₀ L := by
  have hgeo' : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, htrace⟩ := hgeo C hC
    exact ⟨q, htrace⟩
  rw [M.geodesicComplementCut_boundary_eq L hL hgeo' a.1.val a.1.property (seed a.1) (W a.1)]
  change a.2 ∉ range (W a.1).inclusion ↔ (W a.1).projection a.2 ∈ ⋃₀ L
  constructor
  · intro ha
    apply M.geodesicComplement_frontier_subset_cut L hL hgeo' a.1.val a.1.property
    rw [← M.geodesicComplementCut_boundary_projection L hL hdis hgeo a.1.val a.1.property
      (seed a.1) (W a.1)]
    exact ⟨a.2, ha, rfl⟩
  · intro hx ⟨p, hp⟩
    have hpx : p.val = (W a.1).projection a.2 :=
      ((W a.1).projection_inclusion p).symm.trans (congrArg (W a.1).projection hp)
    obtain ⟨z, _hz, hzP⟩ := a.1.property
    exact connectedComponentIn_subset (⋃₀ L)ᶜ z (hzP.symm ▸ (hpx ▸ p.property)) hx

include hL hdis hgeo in
/-- Away from the cut, the complete literal completed-cut fibre has only
one point. The component is also determined, rather than prescribed. -/
theorem geodesicCompletedCutFiber_subsingleton_off_cut
    (x : X) (hx : x ∉ ⋃₀ L) :
    Subsingleton (geodesicCompletedCutFiber M L seed W x) := by
  refine ⟨?_⟩
  rintro ⟨P, a, ha⟩ ⟨Q, b, hb⟩
  have haint : a ∈ range (W P).inclusion := by
    by_contra hn
    have hbd : a ∈ GraphMinor.Surface.bd (HubbardCut M P.val (seed P)) := by
      have hgeo' : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
        intro C hC
        obtain ⟨q, _hq, htrace⟩ := hgeo C hC
        exact ⟨q, htrace⟩
      rwa [M.geodesicComplementCut_boundary_eq L hL hgeo' P.val P.property (seed P) (W P)]
    exact hx (ha ▸ (geodesicCompletedCut_boundary_iff M L seed W hL hdis hgeo ⟨P, a⟩).mp hbd)
  have hbint : b ∈ range (W Q).inclusion := by
    by_contra hn
    have hbd : b ∈ GraphMinor.Surface.bd (HubbardCut M Q.val (seed Q)) := by
      have hgeo' : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
        intro C hC
        obtain ⟨q, _hq, htrace⟩ := hgeo C hC
        exact ⟨q, htrace⟩
      rwa [M.geodesicComplementCut_boundary_eq L hL hgeo' Q.val Q.property (seed Q) (W Q)]
    exact hx (hb ▸ (geodesicCompletedCut_boundary_iff M L seed W hL hdis hgeo ⟨Q, b⟩).mp hbd)
  obtain ⟨p, hp⟩ := haint
  obtain ⟨q, hq⟩ := hbint
  have hpx : p.val = x := ((W P).projection_inclusion p).symm.trans
    ((congrArg (W P).projection hp).trans ha)
  have hqx : q.val = x := ((W Q).projection_inclusion q).symm.trans
    ((congrArg (W Q).projection hq).trans hb)
  have hPQ : P = Q := by
    apply Subtype.ext
    by_contra hn
    exact disjoint_left.mp (geodesicComplementComponents_pairwise_disjoint L P.property Q.property hn)
      (hpx ▸ p.property) (hqx ▸ q.property)
  cases hPQ
  have hpq : p = q := Subtype.ext (hpx.trans hqx.symm)
  exact congrArg (Sigma.mk P) (Subtype.ext (hp.symm.trans ((congrArg (W P).inclusion hpq).trans hq)))

include hL hdis hgeo in
/-- Every original point has an actual representative in the disjoint
union of all literal completed components. -/
theorem geodesicCompletedCutProjection_surjective :
    Function.Surjective (geodesicCompletedCutProjection M L seed W) := by
  intro x
  by_cases hx : x ∈ ⋃₀ L
  · have hcard := geodesicCompletedCutFiber_card_eq_two M L seed W hL hdis hgeo x hx
    have hnonempty : Nonempty (geodesicCompletedCutFiber M L seed W x) :=
      (Nat.card_pos_iff.mp (by omega : 0 < Nat.card (geodesicCompletedCutFiber M L seed W x))).1
    obtain ⟨P, a, ha⟩ := hnonempty
    exact ⟨⟨P, a⟩, ha⟩
  · let P : {P : Set X // P ∈ geodesicComplementComponents L} :=
      ⟨connectedComponentIn (⋃₀ L)ᶜ x, component_mem_geodesicComplementComponents L hx⟩
    exact ⟨⟨P, (W P).inclusion ⟨x, mem_connectedComponentIn hx⟩⟩,
      (W P).projection_inclusion ⟨x, mem_connectedComponentIn hx⟩⟩

include hL hdis hgeo in
/-- The entire original completed-cut fibre has cardinality one away from
the original cut. -/
theorem geodesicCompletedCutFiber_card_eq_one_off_cut
    (x : X) (hx : x ∉ ⋃₀ L) :
    Nat.card (geodesicCompletedCutFiber M L seed W x) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨geodesicCompletedCutFiber_subsingleton_off_cut M L seed W hL hdis hgeo x hx, ?_⟩
  obtain ⟨⟨P, a⟩, ha⟩ := geodesicCompletedCutProjection_surjective M L seed W hL hdis hgeo x
  exact ⟨P, a, ha⟩

include hL hdis hgeo in
/-- The full actual fibre census is one off the geodesic cut and two on
it, on the unchanged original carriers and projections. -/
theorem geodesicCompletedCutFiber_card
    (x : X) : Nat.card (geodesicCompletedCutFiber M L seed W x) = if x ∈ ⋃₀ L then 2 else 1 := by
  classical
  split_ifs with hx
  · exact geodesicCompletedCutFiber_card_eq_two M L seed W hL hdis hgeo x hx
  · exact geodesicCompletedCutFiber_card_eq_one_off_cut M L seed W hL hdis hgeo x hx

include hL hdis hgeo in
/-- With compact component closures, the union of all completed actual
pieces has the genuine compact disjoint-union topology. -/
theorem geodesicCompletedCut_compactSpace
    (hcompact : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, IsCompact (closure P.val)) :
    CompactSpace (geodesicCompletedCut M L seed) := by
  let : Finite {P : Set X // P ∈ geodesicComplementComponents L} :=
    (finite_geodesicComplementComponents L hL hdis hgeo).to_subtype
  let (P : {P : Set X // P ∈ geodesicComplementComponents L}) :
      CompactSpace (HubbardCut M P.val (seed P)) :=
    M.geodesicComplementCut_compactSpace P.val (seed P) L hL hdis hgeo P.property (hcompact P)
  exact inferInstanceAs (CompactSpace (Σ P : {P : Set X // P ∈ geodesicComplementComponents L},
    HubbardCut M P.val (seed P)))

include hL hdis hgeo in
/-- The actual gluing projection is a quotient map for the original
surface topology. -/
theorem geodesicCompletedCutProjection_isQuotientMap
    (hcompact : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, IsCompact (closure P.val)) :
    IsQuotientMap (geodesicCompletedCutProjection M L seed W) := by
  let := R.t2Space
  let := geodesicCompletedCut_compactSpace M L seed hL hdis hgeo hcompact
  exact (geodesicCompletedCutProjection M L seed W).continuous.isClosedMap.isQuotientMap
    (geodesicCompletedCutProjection M L seed W).continuous
    (geodesicCompletedCutProjection_surjective M L seed W hL hdis hgeo)

/-- Gluing exactly those actual completed points with the same original
projection recovers the unchanged original topological surface. -/
def geodesicCompletedCutReconstructionHomeomorph
    (hcompact : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, IsCompact (closure P.val)) :
    Quotient (Setoid.ker (geodesicCompletedCutProjection M L seed W)) ≃ₜ X :=
  (geodesicCompletedCutProjection_isQuotientMap M L seed W hL hdis hgeo hcompact).homeomorph

end LowDimensionalTopology.Geometry.Surfaces
