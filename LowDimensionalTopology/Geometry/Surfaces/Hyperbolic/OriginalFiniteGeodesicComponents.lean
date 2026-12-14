/-
Copyright (c) 2026 gpt-lean-low-dimensional-topology contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology contributors
-/
module
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Data.Finset.Union
public import Mathlib.Tactic.Choose
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicTraceStrips
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AxisPowerLoops
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.Developing.AnalyticFrames
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Algebra.Field.Periodic
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.GeodesicPantsDecomposition
public import LowDimensionalTopology.Geometry.Teichmuller.HubbardDecomposition
/-!
# Finitely many actual complementary pieces for finite simple geodesic cuts

Compactness of the cut turns its actual finite local complementary pieces into
finitely many global components. The empty cut is included. For the geometric
consumer, the existing isolated covering-line theorem supplies actual complex
axis charts for each single-traversal original geodesic. Real half-balls then
supply the local connected pieces. The final theorem applies to the original
Hubbard component family, using actual simple original-period witnesses.

Maximal-family finiteness and geometric pants classification remain separate
obligations.
-/
@[expose] public section
noncomputable section
open Set Topology
namespace LowDimensionalTopology.Geometry.Auxiliary

section
variable {X : Type*} [TopologicalSpace X] [ConnectedSpace X] [LocallyConnectedSpace X]

/-- Every complementary component meets the compact cut in its closure, when the cut is nonempty. -/
theorem component_closure_meets_cut {K : Set X} (hK : IsClosed K) (hKne : K.Nonempty)
    {x : X} (hx : x ∈ Kᶜ) : (closure (connectedComponentIn Kᶜ x) ∩ K).Nonempty := by
  by_contra hnone
  have hcl : closure (connectedComponentIn Kᶜ x) ⊆ Kᶜ :=
    fun z hz hzK => hnone ⟨z, hz, hzK⟩
  have hclC : closure (connectedComponentIn Kᶜ x) ⊆ connectedComponentIn Kᶜ x :=
    isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx)) hcl
  have hCeq : closure (connectedComponentIn Kᶜ x) = connectedComponentIn Kᶜ x :=
    subset_antisymm hclC subset_closure
  have hCclosed : IsClosed (connectedComponentIn Kᶜ x) := by
    rw [← hCeq]
    exact isClosed_closure
  have hCclopen : IsClopen (connectedComponentIn Kᶜ x) :=
    ⟨hCclosed, hK.isOpen_compl.connectedComponentIn⟩
  have hCu : connectedComponentIn Kᶜ x = univ :=
    hCclopen.eq_univ
      ⟨x, mem_connectedComponentIn hx⟩
  obtain ⟨z, hz⟩ := hKne
  have hzC : z ∈ connectedComponentIn Kᶜ x := hCu.symm ▸ mem_univ z
  exact connectedComponentIn_subset _ _ hzC hz

private def componentOfSubset (K A : Set X) : Set X := by
  classical
  exact if h : A.Nonempty then connectedComponentIn Kᶜ h.choose else ∅

/-- A compact cut with finitely many connected local complementary pieces has finitely many
actual global complementary components. The empty cut is included. -/
theorem finite_complement_components_of_compact_locally_finite
    {K : Set X} (hK : IsCompact K) (hKclosed : IsClosed K)
    (hlocal : ∀ x ∈ K, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∃ F : Finset (Set X), (∀ A ∈ F, IsPreconnected A) ∧ (⋃ A ∈ F, A) = W \ K) :
    {P : Set X | ∃ x ∈ Kᶜ, connectedComponentIn Kᶜ x = P}.Finite := by
  classical
  by_cases hKne : K.Nonempty
  · choose W hopen hmem F hconn hcover using fun x : K => hlocal x.val x.property
    have hcov : K ⊆ ⋃ x : K, W x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
    obtain ⟨J, hJ⟩ := hK.elim_finite_subcover W hopen hcov
    let candidates : Finset (Set X) := J.biUnion fun z => (F z).image (componentOfSubset K)
    apply candidates.finite_toSet.subset
    rintro P ⟨x, hx, rfl⟩
    obtain ⟨z, hzcl, hzK⟩ := component_closure_meets_cut hKclosed hKne hx
    obtain ⟨j, hjJ, hzW⟩ := mem_iUnion₂.mp (hJ hzK)
    obtain ⟨p, hpW, hpC⟩ := (mem_closure_iff.mp hzcl) (W j) (hopen j) hzW
    have hpV := connectedComponentIn_subset _ _ hpC
    have hpLocal : p ∈ ⋃ A ∈ F j, A := (hcover j).symm ▸ ⟨hpW, hpV⟩
    obtain ⟨A, hAF, hpA⟩ := mem_iUnion₂.mp hpLocal
    have hAne : A.Nonempty := ⟨p, hpA⟩
    have hAV : A ⊆ Kᶜ := by
      intro a ha
      have hm : a ∈ ⋃ B ∈ F j, B := mem_iUnion₂.mpr ⟨A, hAF, ha⟩
      exact ((hcover j) ▸ hm).2
    have hAc : A ⊆ connectedComponentIn Kᶜ p :=
      (hconn j A hAF).subset_connectedComponentIn hpA hAV
    have hchosen : componentOfSubset K A = connectedComponentIn Kᶜ x := by
      rw [componentOfSubset, _root_.dite_eq_left hAne]
      exact (connectedComponentIn_eq (hAc hAne.choose_spec)).symm.trans
        (connectedComponentIn_eq hpC).symm
    exact Finset.mem_biUnion.mpr ⟨j, hjJ, Finset.mem_image.mpr ⟨A, hAF, hchosen⟩⟩
  · have hempty : K = ∅ := not_nonempty_iff_eq_empty.mp hKne
    apply (finite_singleton (univ : Set X)).subset
    rintro P ⟨x, hx, rfl⟩
    simp only [hempty, compl_empty, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ,
      mem_singleton_iff]

end
end LowDimensionalTopology.Geometry.Auxiliary

open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X} {M : HyperbolicSurfaceModel R}

/-- A true simple original period circle has a genuine complex chart in which its whole local
trace is exactly the real-coordinate axis. No topological local-flatness certificate is supplied. -/
theorem OriginalClosedGeodesic.exists_axis_chart
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (x : X) (hx : x ∈ range q.curve) :
    ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source ∧ (e x).re = 0 ∧
      ∀ y ∈ e.source, y ∈ range q.curve ↔ (e y).re = 0 := by
  obtain ⟨u, rfl⟩ := M.halfPlaneCover_surjective x
  obtain ⟨L, O, hO, huO, _hLO, htrace⟩ := q.trace_preimage_isolated_line hq u hx
  obtain ⟨g, _hg, hL⟩ := L.exists_normalizer
  obtain ⟨E, huE, hE⟩ := M.halfPlaneCover_covering.isLocalHomeomorph u
  let E' := E.restrOpen O hO
  have huE' : u ∈ E'.source := ⟨huE, huO⟩
  have hproj : (E' : ℍ → X) = M.halfPlaneCover := hE.symm
  let e := (E'.symm.trans (realGLActionHomeomorph g).toOpenPartialHomeomorph).trans
    UpperHalfPlane.ofComplex.symm
  have heSource {y : X} : y ∈ e.source ↔ y ∈ E'.target := by
    change (y ∈ E'.target ∧ True) ∧ True ↔ _
    simp only [and_true]
  have heVal (y : X) : e y = ((g • (E'.symm y) : ℍ) : ℂ) := rfl
  have huTarget : M.halfPlaneCover u ∈ E'.target := by
    rw [← hproj]
    exact E'.map_source huE'
  have hinv : E'.symm (M.halfPlaneCover u) = u := by
    rw [← hproj]
    exact E'.left_inv huE'
  have huL : u ∈ L.carrier := htrace ▸ ⟨huO, hx⟩
  have huAxis : (g • u).re = 0 := (Set.ext_iff.mp hL u).mp huL
  refine ⟨e, heSource.mpr huTarget, ?_, fun y hy => ?_⟩
  · rw [heVal, hinv]
    exact huAxis
  · have hyE := heSource.mp hy
    have hvO : E'.symm y ∈ O := (E'.map_target hyE).2
    have hp : M.halfPlaneCover (E'.symm y) = y := by
      rw [← hproj]
      exact E'.right_inv hyE
    have hv : E'.symm y ∈ M.halfPlaneCover ⁻¹' range q.curve ↔ E'.symm y ∈ L.carrier := by
      constructor
      · intro h
        exact htrace ▸ ⟨hvO, h⟩
      · intro h
        exact (show E'.symm y ∈ O ∩ M.halfPlaneCover ⁻¹' range q.curve from htrace.symm ▸ h).2
    rw [heVal]
    exact (show y ∈ range q.curve ↔ E'.symm y ∈ L.carrier by simpa only [mem_preimage, hp] using hv).trans
      (Set.ext_iff.mp hL (E'.symm y))

/-- The two genuine connected half-balls cover the local complement in an actual axis chart. -/
theorem axis_chart_local_complement {K : Set X} (e : OpenPartialHomeomorph X ℂ)
    (x : X) (hx : x ∈ e.source)
    (haxis : ∀ y ∈ e.source, y ∈ K ↔ (e y).re = 0) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∃ F : Finset (Set X), (∀ A ∈ F, IsPreconnected A) ∧ (⋃ A ∈ F, A) = W \ K := by
  classical
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hx))
  let B := Metric.ball (e x) r
  let Pplus := e.symm '' (B ∩ {z : ℂ | 0 < z.re})
  let Pminus := e.symm '' (B ∩ {z : ℂ | z.re < 0})
  let W := e.symm '' B
  have hW : IsOpen W := e.symm.isOpen_image_of_subset_source Metric.isOpen_ball hball
  have hxW : x ∈ W := ⟨e x, Metric.mem_ball_self hr, e.left_inv hx⟩
  have hplus : IsPreconnected Pplus :=
    ((convex_ball (e x) r).inter ((convex_Ioi (0 : ℝ)).linear_preimage Complex.reLm)).isPreconnected.image
      e.symm (e.symm.continuousOn.mono (fun z hz => hball hz.1))
  have hminus : IsPreconnected Pminus :=
    ((convex_ball (e x) r).inter ((convex_Iio (0 : ℝ)).linear_preimage Complex.reLm)).isPreconnected.image
      e.symm (e.symm.continuousOn.mono (fun z hz => hball hz.1))
  have hout (z : ℂ) (hz : z ∈ B) (hn : z.re ≠ 0) : e.symm z ∈ W \ K := by
    refine ⟨⟨z, hz, rfl⟩, fun hy => ?_⟩
    have hzero := (haxis _ (e.map_target (hball hz))).mp hy
    rw [e.right_inv (hball hz)] at hzero
    exact hn hzero
  refine ⟨W, hW, hxW, {Pplus, Pminus}, ?_, ?_⟩
  · intro A hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact hplus
    · exact hminus
  · have hF : (⋃ A ∈ ({Pplus, Pminus} : Finset (Set X)), A) = Pplus ∪ Pminus := by
      ext y
      simp
    rw [hF]
    apply subset_antisymm
    · rintro y (hy | hy)
      · obtain ⟨z, hz, rfl⟩ := hy
        exact hout z hz.1 hz.2.ne'
      · obtain ⟨z, hz, rfl⟩ := hy
        exact hout z hz.1 hz.2.ne
    · rintro y ⟨⟨z, hz, rfl⟩, hnK⟩
      have hne : z.re ≠ 0 := by
        intro he
        apply hnK
        apply (haxis _ (e.map_target (hball hz))).mpr
        rw [e.right_inv (hball hz)]
        exact he
      by_cases hp : 0 < z.re
      · exact Or.inl ⟨z, ⟨hz, hp⟩, rfl⟩
      · exact Or.inr ⟨z, ⟨hz, lt_of_le_of_ne (not_lt.mp hp) hne⟩, rfl⟩

theorem OriginalClosedGeodesic.isCompact_trace (q : OriginalClosedGeodesic M) :
    IsCompact (range q.curve) := by
  rw [← q.periodic.image_Icc zero_lt_one (0 : ℝ)]
  exact isCompact_Icc.image q.continuous

/-- A finite actual disjoint family of single-traversal original geodesic traces has only finitely
many actual complementary components, on the same possibly noncompact hyperbolic surface. -/
theorem finite_geodesicComplementComponents (L : Set (Set X)) (hL : L.Finite)
    (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ P ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = P) :
    (geodesicComplementComponents L).Finite := by
  classical
  let := R.t2Space
  let := R.connectedSpace
  let := R.toRiemannAtlas.toChartedSpace
  have hcompact (P : Set X) (hP : P ∈ L) : IsCompact P := by
    obtain ⟨q, _hq, rfl⟩ := hgeo P hP
    exact q.isCompact_trace
  have hK := hL.isCompact_sUnion hcompact
  have hlocal (x : X) (hx : x ∈ ⋃₀ L) :
      ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
        ∃ F : Finset (Set X), (∀ A ∈ F, IsPreconnected A) ∧ (⋃ A ∈ F, A) = W \ ⋃₀ L := by
    obtain ⟨P, hPL, hxP⟩ := mem_sUnion.mp hx
    obtain ⟨q, hq, htrace⟩ := hgeo P hPL
    obtain ⟨e, hxe, _hxAxis, heAxis⟩ := q.exists_axis_chart hq x (htrace.symm ▸ hxP)
    have hOtherCompact : IsCompact (⋃₀ (L \ {P})) :=
      hL.sdiff.isCompact_sUnion fun Q hQ => hcompact Q hQ.1
    let O := (⋃₀ (L \ {P}))ᶜ
    have hOo : IsOpen O := hOtherCompact.isClosed.isOpen_compl
    have hxO : x ∈ O := by
      rintro ⟨Q, hQL, hxQ⟩
      exact (disjoint_left.mp (hdis hPL hQL.1 (by simpa only [mem_singleton_iff] using Ne.symm hQL.2)))
        hxP hxQ
    let e' := e.restrOpen O hOo
    have hxe' : x ∈ e'.source := ⟨hxe, hxO⟩
    have hAxis' (y : X) (hy : y ∈ e'.source) : y ∈ ⋃₀ L ↔ (e' y).re = 0 := by
      change y ∈ ⋃₀ L ↔ (e y).re = 0
      have hcut : y ∈ ⋃₀ L ↔ y ∈ P := by
        constructor
        · rintro ⟨Q, hQL, hyQ⟩
          by_cases hQP : Q = P
          · simpa only [hQP] using hyQ
          · exact False.elim (hy.2 (mem_sUnion.mpr ⟨Q, ⟨hQL, hQP⟩, hyQ⟩))
        · intro hyP
          exact mem_sUnion.mpr ⟨P, hPL, hyP⟩
      exact hcut.trans (by simpa only [htrace] using heAxis y hy.1)
    exact axis_chart_local_complement e' x hxe' hAxis'
  exact Auxiliary.finite_complement_components_of_compact_locally_finite hK hK.isClosed hlocal

open LowDimensionalTopology.Unproved.Teichmuller in
/-- The finite original circle family has finitely many actual Hubbard pieces. The inputs retain
single-traversal geodesic witnesses; no finiteness or local-complement certificate is assumed. -/
theorem finite_hubbardPieces_of_single_traversal
    (C : Set (EssentialSimpleCircle X)) (hC : C.Finite)
    (hdis : C.PairwiseDisjoint (fun c => range c.val))
    (hgeo : ∀ c ∈ C, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = range c.val) :
    (hubbardPieces C).Finite := by
  classical
  let := R.t2Space
  let L : Set (Set X) := (fun c : EssentialSimpleCircle X => range c.val) '' C
  have hL : L.Finite := hC.image _
  have hLd : L.Pairwise Disjoint := by
    rintro P ⟨c, hc, rfl⟩ Q ⟨d, hd, rfl⟩ hne
    exact hdis hc hd (fun he => hne (congrArg (fun c : EssentialSimpleCircle X => range c.val) he))
  have hLg : ∀ P ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = P := by
    rintro P ⟨c, hc, rfl⟩
    exact hgeo c hc
  have hfin := finite_geodesicComplementComponents L hL hLd hLg
  have hUnion : ⋃₀ L = hubbardCurveUnion C := by
    ext x
    simp [L, hubbardCurveUnion]
  have hK : IsClosed (hubbardCurveUnion C) := by
    apply IsCompact.isClosed
    exact hC.isCompact_biUnion fun c _ => isCompact_range c.val.continuous
  have heq : hubbardPieces C = geodesicComplementComponents L := by
    unfold hubbardPieces geodesicComplementComponents
    simp only [sUnion_singleton, hUnion, hK.closure_eq]
  exact heq.symm ▸ hfin

end LowDimensionalTopology.Geometry.Surfaces
