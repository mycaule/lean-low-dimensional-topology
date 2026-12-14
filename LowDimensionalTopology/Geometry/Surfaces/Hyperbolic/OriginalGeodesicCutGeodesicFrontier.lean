/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutFrontierCensus

/-! The ambient frontier components of actual finite original geodesic-cut
pieces are exactly their complete prescribed cuff traces. This proves the
original simple-geodesic boundary clause before the pants homeomorphism.
It identifies ambient images, retaining self-gluing and leaving intrinsic
boundary-copy multiplicities separate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius
variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X))

/-- The actual frontier component through a point of a prescribed cuff
is exactly its whole original trace. Ambient components count images and
retain no claim that different intrinsic sides have different projections. -/
theorem HyperbolicSurfaceModel.geodesicComplement_frontier_component_eq_trace
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L)
    (T : Set X) (hTL : T ∈ L) (x : X) (hxT : x ∈ T) (hxf : x ∈ frontier P) :
    connectedComponentIn (frontier P) x = T := by
  classical
  let := R.t2Space
  obtain ⟨q, _hq, htrace⟩ := hgeo T hTL
  have hTconn : IsPreconnected T := htrace ▸ isPreconnected_range q.continuous
  have hTclosed : IsClosed T := (htrace ▸ q.isCompact_trace).isClosed
  have hTF : T ⊆ frontier P :=
    M.geodesicComplement_frontier_contains_trace L hL hdis hgeo P hP T hTL ⟨x, hxT, hxf⟩
  have hOtherClosed : IsClosed (⋃₀ (L \ {T})) := (hL.sdiff.isCompact_sUnion (by
    intro Q hQ
    obtain ⟨r, _hr, rfl⟩ := hgeo Q hQ.1
    exact r.isCompact_trace)).isClosed
  have hgeo' : ∀ C ∈ L, ∃ r : OriginalClosedGeodesic M, range r.curve = C := by
    intro C hC
    obtain ⟨r, _hr, hrt⟩ := hgeo C hC
    exact ⟨r, hrt⟩
  have hfrontCut := M.geodesicComplement_frontier_subset_cut L hL hgeo' P hP
  have hpre : (Subtype.val : frontier P → X) ⁻¹' T =
      (Subtype.val : frontier P → X) ⁻¹' (⋃₀ (L \ {T}))ᶜ := by
    ext z
    constructor
    · intro hzT
      rintro ⟨Q, hQL, hzQ⟩
      exact (disjoint_left.mp (hdis hTL hQL.1
        (by simpa only [mem_singleton_iff] using Ne.symm hQL.2))) hzT hzQ
    · intro hzO
      obtain ⟨Q, hQL, hzQ⟩ := mem_sUnion.mp (hfrontCut z.property)
      by_cases hQT : Q = T
      · exact hQT ▸ hzQ
      · exact False.elim (hzO (mem_sUnion.mpr ⟨Q, ⟨hQL, hQT⟩, hzQ⟩))
  have hrelative : IsClopen ((Subtype.val : frontier P → X) ⁻¹' T) := by
    refine ⟨hTclosed.preimage continuous_subtype_val, ?_⟩
    rw [hpre]
    exact hOtherClosed.isOpen_compl.preimage continuous_subtype_val
  apply subset_antisymm
  · rw [connectedComponentIn_eq_image hxf]
    rintro z ⟨v, hv, rfl⟩
    exact hrelative.connectedComponent_subset hxT hv
  · exact hTconn.subset_connectedComponentIn hxT hTF

/-- Every actual component frontier carries the same original simple full
geodesic required by the geometric pants boundary clause, without assuming
the component's pants homeomorphism. -/
theorem HyperbolicSurfaceModel.geodesicComplement_geodesicFrontier
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) :
    ∀ x ∈ frontier P, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧
      range q.curve = connectedComponentIn (frontier P) x := by
  have hgeo' : ∀ C ∈ L, ∃ r : OriginalClosedGeodesic M, range r.curve = C := by
    intro C hC
    obtain ⟨r, _hr, htrace⟩ := hgeo C hC
    exact ⟨r, htrace⟩
  intro x hx
  obtain ⟨T, hTL, hxT⟩ := mem_sUnion.mp
    (M.geodesicComplement_frontier_subset_cut L hL hgeo' P hP hx)
  obtain ⟨q, hq, htrace⟩ := hgeo T hTL
  exact ⟨q, hq, htrace.trans
    (M.geodesicComplement_frontier_component_eq_trace L hL hdis hgeo P hP T hTL x hxT hx).symm⟩

/-- The actual ambient frontier-component family is finite. Intrinsic
cut-side multiplicities and the pants boundary count remain separate. -/
theorem HyperbolicSurfaceModel.geodesicComplement_frontier_components_finite
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) :
    {T : Set X | ∃ x ∈ frontier P, connectedComponentIn (frontier P) x = T}.Finite := by
  have hgeo' : ∀ C ∈ L, ∃ r : OriginalClosedGeodesic M, range r.curve = C := by
    intro C hC
    obtain ⟨r, _hr, htrace⟩ := hgeo C hC
    exact ⟨r, htrace⟩
  apply hL.subset
  rintro T ⟨x, hx, rfl⟩
  obtain ⟨Q, hQL, hxQ⟩ := mem_sUnion.mp
    (M.geodesicComplement_frontier_subset_cut L hL hgeo' P hP hx)
  rw [M.geodesicComplement_frontier_component_eq_trace L hL hdis hgeo P hP Q hQL x hxQ hx]
  exact hQL

end LowDimensionalTopology.Geometry.Surfaces
