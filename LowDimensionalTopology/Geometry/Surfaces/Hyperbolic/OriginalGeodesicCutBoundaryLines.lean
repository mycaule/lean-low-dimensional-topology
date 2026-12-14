/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutBoundaryCharts
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutLiftConvexity
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.ClosedLocalLines

/-! Entire native line germs and complete frontier lines of actual finite
original geodesic-cut lifts. True simple covering strips exclude the other
finite traces. The actual component frontier then continues along complete
native lines, with the same ambient piece and chosen lift retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius
variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X))

/-- Every point of the full inverse image of the finite original cut lies
in an open strip whose entire cut is one complete native line. -/
theorem HyperbolicSurfaceModel.halfPlane_geodesicCut_isolated_line
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (u : ℍ) (hu : M.halfPlaneCover u ∈ ⋃₀ L) :
    ∃ (l : HalfPlaneLine) (O : Set ℍ), IsOpen O ∧ u ∈ O ∧
      l.carrier ⊆ O ∧ O ∩ M.halfPlaneCover ⁻¹' ⋃₀ L = l.carrier := by
  classical
  let := R.t2Space
  obtain ⟨C, hCL, huC⟩ := mem_sUnion.mp hu
  obtain ⟨q, hq, htrace⟩ := hgeo C hCL
  obtain ⟨l, O, hO, huO, hlO, hOl⟩ :=
    q.trace_preimage_isolated_line hq u (htrace.symm ▸ huC)
  have hOtherCompact : IsCompact (⋃₀ (L \ {C})) :=
    hL.sdiff.isCompact_sUnion fun Q hQ => by
      obtain ⟨r, _hr, rfl⟩ := hgeo Q hQ.1
      exact r.isCompact_trace
  let V := M.halfPlaneCover ⁻¹' (⋃₀ (L \ {C}))ᶜ
  have hV : IsOpen V := hOtherCompact.isClosed.isOpen_compl.preimage
    M.halfPlaneCover_covering.continuous
  have hQl (w : ℍ) (hw : w ∈ l.carrier) : M.halfPlaneCover w ∈ C := by
    have hh : w ∈ O ∩ M.halfPlaneCover ⁻¹' range q.curve := hOl.symm ▸ hw
    exact htrace ▸ hh.2
  have hlV : l.carrier ⊆ V := by
    intro w hw
    rintro ⟨Q, hQL, hwQ⟩
    exact (disjoint_left.mp (hdis hCL hQL.1
      (by simpa only [mem_singleton_iff] using Ne.symm hQL.2))) (hQl w hw) hwQ
  have hul : u ∈ l.carrier := hOl ▸ ⟨huO, htrace.symm ▸ huC⟩
  refine ⟨l, O ∩ V, hO.inter hV, ⟨huO, hlV hul⟩,
    (fun w hw => ⟨hlO hw, hlV hw⟩), subset_antisymm ?_ ?_⟩
  · rintro w ⟨⟨hwO, hwV⟩, C', hC'L, hwC'⟩
    have hwC : M.halfPlaneCover w ∈ C := by
      by_cases he : C' = C
      · exact he ▸ hwC'
      · exact False.elim (hwV (mem_sUnion.mpr ⟨C', ⟨hC'L, he⟩, hwC'⟩))
    exact hOl ▸ ⟨hwO, htrace.symm ▸ hwC⟩
  · intro w hw
    exact ⟨⟨hlO hw, hlV hw⟩, mem_sUnion.mpr ⟨C, hCL, hQl w hw⟩⟩

/-- A chosen native chamber of an actual finite cut has genuine complete-
line germs along its entire frontier, before any pants classification. -/
theorem HyperbolicSurfaceModel.halfPlane_geodesicCut_frontier_line_germ
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (s : ℍ) (u : ℍ)
    (hu : u ∈ frontier (connectedComponentIn (M.halfPlaneCover ⁻¹' ⋃₀ L)ᶜ s)) :
    ∃ l : HalfPlaneLine, u ∈ l.carrier ∧ ∃ W : Set ℍ, IsOpen W ∧ u ∈ W ∧
      frontier (connectedComponentIn (M.halfPlaneCover ⁻¹' ⋃₀ L)ᶜ s) ∩ W = l.carrier ∩ W := by
  classical
  let := R.t2Space
  let K := M.halfPlaneCover ⁻¹' ⋃₀ L
  let C := connectedComponentIn Kᶜ s
  have hK : IsClosed K := (hL.isCompact_sUnion (by
    intro Q hQ
    obtain ⟨q, _hq, rfl⟩ := hgeo Q hQ
    exact q.isCompact_trace)).isClosed.preimage M.halfPlaneCover_covering.continuous
  have huK : u ∈ K := by
    by_contra hn
    obtain ⟨w, hwu, hws⟩ := mem_closure_iff.mp (frontier_subset_closure hu)
      (connectedComponentIn Kᶜ u) hK.isOpen_compl.connectedComponentIn
      (mem_connectedComponentIn hn)
    have hcomp : C = connectedComponentIn Kᶜ u :=
      (connectedComponentIn_eq hws).trans (connectedComponentIn_eq hwu).symm
    rw [(hK.isOpen_compl.connectedComponentIn).frontier_eq] at hu
    have huC : u ∈ C := by
      rw [hcomp]
      exact mem_connectedComponentIn hn
    exact hu.2 huC
  obtain ⟨l, O, hO, huO, _hlO, hOl⟩ :=
    M.halfPlane_geodesicCut_isolated_line L hL hdis hgeo u huK
  obtain ⟨g, _hg, hl⟩ := l.exists_normalizer
  let e0 := (realGLActionHomeomorph g).toOpenPartialHomeomorph.trans UpperHalfPlane.ofComplex.symm
  let e := e0.restrOpen O hO
  have hsource (w : ℍ) : w ∈ e.source ↔ w ∈ O := by
    change (w ∈ univ ∧ True) ∧ w ∈ O ↔ w ∈ O
    simp only [mem_univ, true_and]
  have haxis (w : ℍ) (hw : w ∈ e.source) : w ∈ K ↔ (e w).re = 0 := by
    change w ∈ K ↔ (g • w).re = 0
    have hkl : w ∈ K ↔ w ∈ l.carrier := by
      constructor
      · intro h
        exact hOl ▸ ⟨(hsource w).mp hw, h⟩
      · intro h
        exact ((show w ∈ O ∩ K from hOl.symm ▸ h)).2
    exact hkl.trans (Set.ext_iff.mp hl w)
  obtain ⟨W, hW, huW, hWsub, hfront⟩ :=
    axis_chart_component_frontier_neighborhood K hK s u e ((hsource u).mpr huO) haxis hu
  have hul : u ∈ l.carrier := hOl ▸ ⟨huO, huK⟩
  refine ⟨l, hul, W, hW, huW, hfront.trans ?_⟩
  ext w
  constructor
  · rintro ⟨hwK, hwW⟩
    exact ⟨hOl ▸ ⟨(hsource w).mp (hWsub hwW), hwK⟩, hwW⟩
  · rintro ⟨hwl, hwW⟩
    exact ⟨(show w ∈ O ∩ K from hOl.symm ▸ hwl).2, hwW⟩

/-- Every actual chosen-lift frontier component of an original finite
geodesic cut is an entire native complete line, rather than only an arc. -/
theorem HyperbolicSurfaceModel.halfPlane_geodesicComplement_frontier_line_component
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.halfPlaneCover ⁻¹' P)
    (u : ℍ) (hu : u ∈ frontier (connectedComponentIn (M.halfPlaneCover ⁻¹' P) s.val)) :
    ∃ l : HalfPlaneLine, u ∈ l.carrier ∧
      connectedComponentIn (frontier (connectedComponentIn (M.halfPlaneCover ⁻¹' P) s.val)) u = l.carrier := by
  obtain ⟨x, _hx, rfl⟩ := hP
  have hcomp := connectedComponentIn_preimage_connectedComponentIn M.halfPlaneCover
    M.halfPlaneCover_covering.continuous (⋃₀ L)ᶜ x s.val s.property
  rw [preimage_compl] at hcomp
  rw [hcomp] at hu ⊢
  exact exists_line_component_of_closed_locally_lines isClosed_frontier
    (M.halfPlane_geodesicCut_frontier_line_germ L hL hdis hgeo s.val) u hu

end LowDimensionalTopology.Geometry.Surfaces
