/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutLocalSides
public import Mathlib.Analysis.Complex.ReImTopology

/-! A true component frontier of a finite original geodesic cut has an
actual axis chart. One real half-ball belongs to the same component, and
all nearby axis points are in its closure. The construction allows two
local sides to belong to the same global piece; no pants premise occurs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces

/-- At a true component frontier point of a closed cut which is locally an
actual chart axis, the entire nearby frontier is that same axis. The two
local sides are allowed to belong to the same global component. -/
theorem axis_chart_component_frontier_neighborhood
    {X : Type} [TopologicalSpace X] [LocallyConnectedSpace X]
    (K : Set X) (hK : IsClosed K) (y x : X)
    (e : OpenPartialHomeomorph X ℂ) (hx : x ∈ e.source)
    (haxis : ∀ z ∈ e.source, z ∈ K ↔ (e z).re = 0)
    (hxf : x ∈ frontier (connectedComponentIn Kᶜ y)) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ e.source ∧
      frontier (connectedComponentIn Kᶜ y) ∩ W = K ∩ W := by
  let C := connectedComponentIn Kᶜ y
  have hC : IsOpen C := hK.isOpen_compl.connectedComponentIn
  have hfront : frontier C ⊆ K := by
    intro z hz
    by_contra hn
    have hzcl := frontier_subset_closure hz
    obtain ⟨w, hwz, hwy⟩ := mem_closure_iff.mp hzcl (connectedComponentIn Kᶜ z)
      hK.isOpen_compl.connectedComponentIn (mem_connectedComponentIn hn)
    have hcomp : C = connectedComponentIn Kᶜ z :=
      (connectedComponentIn_eq hwy).trans (connectedComponentIn_eq hwz).symm
    rw [hC.frontier_eq] at hz
    exact hz.2 (hcomp.symm ▸ mem_connectedComponentIn hn)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hx))
  let B := Metric.ball (e x) r
  let W := e.symm '' B
  have hW : IsOpen W := e.symm.isOpen_image_of_subset_source Metric.isOpen_ball hball
  have hxW : x ∈ W := ⟨e x, Metric.mem_ball_self hr, e.left_inv hx⟩
  have hWsub : W ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hball hz)
  have hWB {z : X} (hz : z ∈ W) : e z ∈ B := by
    obtain ⟨a, ha, rfl⟩ := hz
    rwa [e.right_inv (hball ha)]
  obtain ⟨p, hpW, hpC⟩ := mem_closure_iff.mp (frontier_subset_closure hxf) W hW hxW
  have hpne : (e p).re ≠ 0 := by
    intro hp0
    exact (connectedComponentIn_subset Kᶜ y hpC) ((haxis p (hWsub hpW)).mpr hp0)
  have hside : ∃ H : Set ℂ, IsPreconnected H ∧ H ⊆ B ∧
      (∀ z ∈ H, z.re ≠ 0) ∧ e p ∈ H ∧
      (∀ z ∈ B, z.re = 0 → z ∈ closure H) := by
    by_cases hp : 0 < (e p).re
    · refine ⟨B ∩ {z : ℂ | 0 < z.re},
        ((convex_ball (e x) r).inter ((convex_Ioi (0 : ℝ)).linear_preimage Complex.reLm)).isPreconnected,
        inter_subset_left, ?_, ⟨hWB hpW, hp⟩, ?_⟩
      · intro z hz
        exact hz.2.ne'
      · intro z hzB hz0
        apply Metric.isOpen_ball.inter_closure
        refine ⟨hzB, ?_⟩
        change z ∈ closure (Complex.re ⁻¹' Ioi 0)
        rw [Complex.closure_preimage_re, closure_Ioi]
        exact hz0.ge
    · have hpn : (e p).re < 0 := lt_of_le_of_ne (not_lt.mp hp) hpne
      refine ⟨B ∩ {z : ℂ | z.re < 0},
        ((convex_ball (e x) r).inter ((convex_Iio (0 : ℝ)).linear_preimage Complex.reLm)).isPreconnected,
        inter_subset_left, ?_, ⟨hWB hpW, hpn⟩, ?_⟩
      · intro z hz
        exact hz.2.ne
      · intro z hzB hz0
        apply Metric.isOpen_ball.inter_closure
        refine ⟨hzB, ?_⟩
        change z ∈ closure (Complex.re ⁻¹' Iio 0)
        rw [Complex.closure_preimage_re, closure_Iio]
        exact hz0.le
  obtain ⟨H, hH, hHB, hHnz, hpH, hHcl⟩ := hside
  let A := e.symm '' H
  have hA : IsPreconnected A := hH.image e.symm
    (e.symm.continuousOn.mono (hHB.trans hball))
  have hAK : A ⊆ Kᶜ := by
    rintro _ ⟨z, hz, rfl⟩ hzk
    have hz0 := (haxis _ (e.map_target (hball (hHB hz)))).mp hzk
    rw [e.right_inv (hball (hHB hz))] at hz0
    exact hHnz z hz hz0
  have hpA : p ∈ A := ⟨e p, hpH, e.left_inv (hWsub hpW)⟩
  have hAC : A ⊆ C := by
    rw [show C = connectedComponentIn Kᶜ p from connectedComponentIn_eq hpC]
    exact hA.subset_connectedComponentIn hpA hAK
  refine ⟨W, hW, hxW, hWsub, subset_antisymm (fun z hz => ⟨hfront hz.1, hz.2⟩) ?_⟩
  rintro z ⟨hzK, hzW⟩
  have hze : e z ∈ e.target := e.map_source (hWsub hzW)
  have hzcl : e z ∈ closure H := hHcl (e z) (hWB hzW) ((haxis z (hWsub hzW)).mp hzK)
  have hec : ContinuousAt e.symm (e z) := e.symm.continuousOn.continuousAt
    (e.open_target.mem_nhds hze)
  have hzA : z ∈ closure A := by
    have hh := hec.continuousWithinAt.mem_closure_image hzcl
    rwa [e.left_inv (hWsub hzW)] at hh
  refine ⟨?_, hzW⟩
  rw [hC.frontier_eq]
  refine ⟨closure_mono hAC hzA, ?_⟩
  intro hzC
  exact connectedComponentIn_subset Kᶜ y hzC hzK

open Hyperbolic Mobius
variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X))

/-- A finite disjoint original geodesic cut has a genuine axis chart for
its entire local union, after excluding the other actual compact traces. -/
theorem HyperbolicSurfaceModel.geodesicCut_exists_axis_chart
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (x : X) (hx : x ∈ ⋃₀ L) :
    ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source ∧ (e x).re = 0 ∧
      ∀ z ∈ e.source, z ∈ ⋃₀ L ↔ (e z).re = 0 := by
  classical
  let := R.t2Space
  obtain ⟨C, hCL, hxC⟩ := mem_sUnion.mp hx
  obtain ⟨q, hq, htrace⟩ := hgeo C hCL
  obtain ⟨e, hxe, hxAxis, heAxis⟩ := q.exists_axis_chart hq x (htrace.symm ▸ hxC)
  have hOtherCompact : IsCompact (⋃₀ (L \ {C})) :=
    hL.sdiff.isCompact_sUnion fun Q hQ => by
      obtain ⟨r, _hr, rfl⟩ := hgeo Q hQ.1
      exact r.isCompact_trace
  let V := (⋃₀ (L \ {C}))ᶜ
  have hV : IsOpen V := hOtherCompact.isClosed.isOpen_compl
  have hxV : x ∈ V := by
    rintro ⟨Q, hQL, hxQ⟩
    exact (disjoint_left.mp (hdis hCL hQL.1
      (by simpa only [mem_singleton_iff] using Ne.symm hQL.2))) hxC hxQ
  let e' := e.restrOpen V hV
  refine ⟨e', ⟨hxe, hxV⟩, hxAxis, ?_⟩
  intro z hz
  change z ∈ ⋃₀ L ↔ (e z).re = 0
  have hcut : z ∈ ⋃₀ L ↔ z ∈ C := by
    constructor
    · rintro ⟨Q, hQL, hzQ⟩
      by_cases hQC : Q = C
      · simpa only [hQC] using hzQ
      · exact False.elim (hz.2 (mem_sUnion.mpr ⟨Q, ⟨hQL, hQC⟩, hzQ⟩))
    · intro hzC
      exact mem_sUnion.mpr ⟨C, hCL, hzC⟩
  exact hcut.trans (by simpa only [htrace] using heAxis z hz.1)

/-- Every actual complementary component frontier has a true complex
chart in which its entire local frontier is exactly the axis. No pants
or retained-boundary structure is assumed. -/
theorem HyperbolicSurfaceModel.geodesicComplement_frontier_axis_chart
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L)
    (x : X) (hxf : x ∈ frontier P) :
    ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source ∧ (e x).re = 0 ∧
      ∀ z ∈ e.source, z ∈ frontier P ↔ (e z).re = 0 := by
  classical
  let := R.t2Space
  let := R.toRiemannAtlas.locallyPathConnectedSpace
  have hK : IsClosed (⋃₀ L) := (hL.isCompact_sUnion (by
    intro C hC
    obtain ⟨q, _hq, rfl⟩ := hgeo C hC
    exact q.isCompact_trace)).isClosed
  obtain ⟨y, _hy, hPy⟩ := hP
  have hxf' : x ∈ frontier (connectedComponentIn (⋃₀ L)ᶜ y) := by rwa [hPy]
  have hxK : x ∈ ⋃₀ L := by
    by_contra hn
    obtain ⟨w, hwx, hwy⟩ := mem_closure_iff.mp (frontier_subset_closure hxf')
      (connectedComponentIn (⋃₀ L)ᶜ x) hK.isOpen_compl.connectedComponentIn
      (mem_connectedComponentIn hn)
    have hcomp : connectedComponentIn (⋃₀ L)ᶜ y = connectedComponentIn (⋃₀ L)ᶜ x :=
      (connectedComponentIn_eq hwy).trans (connectedComponentIn_eq hwx).symm
    rw [(hK.isOpen_compl.connectedComponentIn).frontier_eq] at hxf'
    exact hxf'.2 (hcomp.symm ▸ mem_connectedComponentIn hn)
  obtain ⟨e, hxe, hxAxis, heAxis⟩ := M.geodesicCut_exists_axis_chart L hL hdis hgeo x hxK
  obtain ⟨W, hW, hxW, hWsub, hfront⟩ :=
    axis_chart_component_frontier_neighborhood (⋃₀ L) hK y x e hxe heAxis hxf'
  have hfrontP : frontier P ∩ W = (⋃₀ L) ∩ W := by simpa only [hPy] using hfront
  let e' := e.restrOpen W hW
  refine ⟨e', ⟨hxe, hxW⟩, hxAxis, ?_⟩
  intro z hz
  change z ∈ frontier P ↔ (e z).re = 0
  have hfrontiff : z ∈ frontier P ↔ z ∈ ⋃₀ L := by
    constructor
    · intro hf
      exact ((Set.ext_iff.mp hfrontP z).mp ⟨hf, hz.2⟩).1
    · intro hcut
      exact ((Set.ext_iff.mp hfrontP z).mpr ⟨hcut, hz.2⟩).1
  exact hfrontiff.trans (heAxis z (hWsub hz.2))

end LowDimensionalTopology.Geometry.Surfaces
