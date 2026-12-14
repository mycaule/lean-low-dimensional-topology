/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutBoundaryCharts
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsBoundaryAxes

/-! Every ambient frontier of a finite original geodesic-cut component
consists of whole original cuff traces. Local component-side geometry makes
the frontier clopen in the same finite cut union; actual connected original
traces then force their whole image to belong. Intrinsic boundary copies
and the pants boundary count are not identified here. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius
variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X))

/-- The actual frontier of a finite original geodesic-cut component lies
in that same finite cut. -/
theorem HyperbolicSurfaceModel.geodesicComplement_frontier_subset_cut
    (hL : L.Finite)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) : frontier P ⊆ ⋃₀ L := by
  let := R.t2Space
  let := R.toRiemannAtlas.locallyPathConnectedSpace
  have hK : IsClosed (⋃₀ L) := (hL.isCompact_sUnion (by
    intro C hC
    obtain ⟨q, rfl⟩ := hgeo C hC
    exact q.isCompact_trace)).isClosed
  obtain ⟨y, _hy, rfl⟩ := hP
  intro x hx
  have hh := frontier_connectedComponentIn_open_subset hK.isOpen_compl y hx
  rw [frontier_compl] at hh
  exact hK.closure_eq ▸ frontier_subset_closure hh

/-- The whole actual component frontier is a clopen subset of the actual
finite cut union, with no boundary-component count assumption. -/
theorem HyperbolicSurfaceModel.geodesicComplement_frontier_isClopen_in_cut
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) :
    IsClopen ((Subtype.val : (⋃₀ L) → X) ⁻¹' frontier P) := by
  classical
  let := R.t2Space
  let := R.toRiemannAtlas.locallyPathConnectedSpace
  have hgeo' : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, htrace⟩ := hgeo C hC
    exact ⟨q, htrace⟩
  have hK : IsClosed (⋃₀ L) := (hL.isCompact_sUnion (by
    intro C hC
    obtain ⟨q, rfl⟩ := hgeo' C hC
    exact q.isCompact_trace)).isClosed
  refine ⟨isClosed_frontier.preimage continuous_subtype_val, isOpen_iff_mem_nhds.mpr ?_⟩
  intro x hxf
  have hxK := M.geodesicComplement_frontier_subset_cut L hL hgeo' P hP hxf
  obtain ⟨e, hxe, _hxAxis, heAxis⟩ := M.geodesicCut_exists_axis_chart L hL hdis hgeo x.val hxK
  obtain ⟨y, _hy, hPy⟩ := hP
  have hxf' : x.val ∈ frontier (connectedComponentIn (⋃₀ L)ᶜ y) := by rwa [hPy]
  obtain ⟨W, hW, hxW, _hWsub, hfront⟩ :=
    axis_chart_component_frontier_neighborhood (⋃₀ L) hK y x.val e hxe heAxis hxf'
  have hfrontP : frontier P ∩ W = (⋃₀ L) ∩ W := by simpa only [hPy] using hfront
  apply Filter.mem_of_superset ((hW.preimage continuous_subtype_val).mem_nhds hxW)
  intro z hzW
  exact ((Set.ext_iff.mp hfrontP z.val).mpr ⟨z.property, hzW⟩).1

/-- If one point of a prescribed original cuff lies on the component
frontier, its entire same original trace lies there. -/
theorem HyperbolicSurfaceModel.geodesicComplement_frontier_contains_trace
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L)
    (T : Set X) (hT : T ∈ L) (hne : (T ∩ frontier P).Nonempty) : T ⊆ frontier P := by
  obtain ⟨q, _hq, htrace⟩ := hgeo T hT
  have hconn : IsPreconnected T := htrace ▸ isPreconnected_range q.continuous
  let : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp hconn
  let f : T → (⋃₀ L) := fun x => ⟨x.val, mem_sUnion.mpr ⟨T, hT, x.property⟩⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have hclopen : IsClopen ((Subtype.val : T → X) ⁻¹' frontier P) :=
    (M.geodesicComplement_frontier_isClopen_in_cut L hL hdis hgeo P hP).preimage hf
  obtain ⟨x, hxT, hxf⟩ := hne
  have hall := hclopen.eq_univ ⟨⟨x, hxT⟩, hxf⟩
  intro z hz
  have h : (⟨z, hz⟩ : T) ∈ (Subtype.val : T → X) ⁻¹' frontier P := hall.symm ▸ mem_univ _
  exact h

/-- The actual component frontier consists of complete traces selected
from the same prescribed cuff family. This counts no intrinsic copies and
allows different pieces, or two sides of one piece, to use one cuff. -/
theorem HyperbolicSurfaceModel.geodesicComplement_frontier_eq_sUnion
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) :
    frontier P = ⋃₀ {T ∈ L | T ⊆ frontier P} := by
  have hgeo' : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, htrace⟩ := hgeo C hC
    exact ⟨q, htrace⟩
  apply subset_antisymm
  · intro x hx
    obtain ⟨T, hTL, hxT⟩ := mem_sUnion.mp
      (M.geodesicComplement_frontier_subset_cut L hL hgeo' P hP hx)
    exact mem_sUnion.mpr ⟨T,
      ⟨hTL, M.geodesicComplement_frontier_contains_trace L hL hdis hgeo P hP T hTL ⟨x, hxT, hx⟩⟩, hxT⟩
  · rintro x ⟨T, ⟨_hTL, hTF⟩, hxT⟩
    exact hTF hxT

end LowDimensionalTopology.Geometry.Surfaces
