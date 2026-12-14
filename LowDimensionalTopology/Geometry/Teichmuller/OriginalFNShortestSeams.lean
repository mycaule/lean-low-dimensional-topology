/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicShortestArc
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalShortestArcNativeTrace
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalConvexFrontierSegment
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ProjectedStrictInwardOrthogonalGerms
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.NativeShortestBoundaryPairs

/-! Complete shortest seams on a specified original intrinsic FN pants.
Actual nearest covering fibers give a native segment; the original frontier
components force its strict interior into the open kernel. Varying the two
endpoints on their complete lifted cuffs proves orthogonality, and genuine
regular native germs project into the unchanged original analytic atlas.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
    {cuff : Fin 3 → OriginalClosedGeodesic M}

/-- The entire native preimage of the specified open intrinsic kernel is
convex in its own specified model. -/
theorem OriginalFNIntrinsicPants.kernel_preimage_hConvex
    (D : OriginalFNIntrinsicPants M C cuff) :
    HConvex (D.model.halfPlaneCover ⁻¹' D.kernel) := by
  let N := pantsNielsenExtensionModel M C D.seed
  let E : ℍ ≃ₜ extendedUnitDisc := cayleyHomeomorph.trans discFiniteHomeomorph.symm
  let w : M.halfPlaneCover ⁻¹' C := ⟨E.symm D.seed.val, by
    change M.discCover (E (E.symm D.seed.val)) ∈ C
    rw [E.apply_symm_apply]
    exact D.seed.property⟩
  have hN : HConvex (N.halfPlaneCover ⁻¹' D.kernel) := by
    rw [pantsNielsenExtensionModel_halfPlane_preimage_kernel]
    exact D.pants.halfPlane_component_hConvex M C w
  obtain ⟨U, hU⟩ := D.model.exists_analyticHomeomorph_realSL N
    (Homeomorph.refl D.Extension) (RiemannAnalyticMap.id D.riemannSurface.toRiemannAtlas)
  have hpre : D.model.halfPlaneCover ⁻¹' D.kernel =
      (U • · : ℍ → ℍ) ⁻¹' (N.halfPlaneCover ⁻¹' D.kernel) := by
    ext u
    change D.model.halfPlaneCover u ∈ D.kernel ↔ N.halfPlaneCover (U • u) ∈ D.kernel
    rw [hU]
    rfl
  rw [hpre]
  exact hN.isometry_preimage (isometry_smul ℍ U)

/-- Each labelled cuff is exactly the actual frontier component through
any of its original points. -/
theorem OriginalFNIntrinsicPants.cuff_connectedComponentIn
    (D : OriginalFNIntrinsicPants M C cuff) (i : Fin 3)
    {x : D.Extension} (hx : x ∈ range (D.cuff i).curve) :
    connectedComponentIn (frontier D.kernel) x = range (D.cuff i).curve := by
  have hi : range (D.cuff i).curve ∈
      {T | ∃ y ∈ frontier D.kernel, connectedComponentIn (frontier D.kernel) y = T} :=
    D.frontier_census ▸ mem_range_self i
  obtain ⟨y, _hy, he⟩ := hi
  have hxy : x ∈ connectedComponentIn (frontier D.kernel) y := he.symm ▸ hx
  exact (connectedComponentIn_eq hxy).symm.trans he

/-- On the given original intrinsic pants, every ordered pair of distinct
cuffs admits an actual globally shortest original C1 geodesic seam. Its
whole strict interior lies in the open kernel, both endpoint germs are
regular, inward and orthogonal in the same original atlas, and the minimum
quantifies over every original rectifiable competitor. -/
theorem OriginalFNIntrinsicPants.exists_shortest_orthogonal_c1_seam
    (D : OriginalFNIntrinsicPants M C cuff) (i j : Fin 3) (hij : i ≠ j) :
    ∃ p : HyperbolicSurfaceC1CurvePiece D.model,
      IsOriginalGeodesicArc D.model p.curve ∧
      range p.curve ⊆ closure D.kernel ∧
      (∀ a ∈ Ioo (0 : I) 1, p.curve a ∈ D.kernel) ∧
      p.curve 0 ∈ range (D.cuff i).curve ∧ p.curve 1 ∈ range (D.cuff j).curve ∧
      HasRegularOrthogonalInwardGerms D.riemannSurface
        (range p.curve ∩ D.kernel) (range (D.cuff i).curve) (p.curve 0) ∧
      HasRegularOrthogonalInwardGerms D.riemannSurface
        (range p.curve ∩ D.kernel) (range (D.cuff j).curve) (p.curve 1) ∧
      ∀ c : RiemannSurfaceRectifiableCurvePiece D.riemannSurface,
        range c.curve ⊆ closure D.kernel → c.curve 0 ∈ range (D.cuff i).curve →
        c.curve 1 ∈ range (D.cuff j).curve →
          ENNReal.ofReal p.length ≤ D.model.rectifiableCurveLength c := by
  have hfront (k : Fin 3) : range (D.cuff k).curve ⊆ frontier D.kernel := by
    intro x hx
    rw [D.frontier_eq_iUnion_cuff]
    exact mem_iUnion.mpr ⟨k, hx⟩
  have hdis : Disjoint (range (D.cuff i).curve) (range (D.cuff j).curve) := by
    apply disjoint_left.mpr
    intro x hi hj
    exact hij (D.cuff_index_eq_of_common_point hi hj)
  obtain ⟨u, v, p, huv, hp0, hp1, hpA, hpB, htrace, hclosed, hgeo, _hlen, hnear, hmin⟩ :=
    D.model.exists_shortest_c1_arc_native_trace (closure D.kernel)
      D.closed_kernel_preimage_hConvex (range (D.cuff i).curve) (range (D.cuff j).curve)
      (D.cuff i).isCompact_trace (D.cuff j).isCompact_trace
      ⟨(D.cuff i).curve 0, mem_range_self 0⟩ ⟨(D.cuff j).curve 0, mem_range_self 0⟩ hdis
      ((hfront i).trans frontier_subset_closure) ((hfront j).trans frontier_subset_closure)
  have huA : D.model.halfPlaneCover u ∈ range (D.cuff i).curve := hp0 ▸ hpA
  have hvB : D.model.halfPlaneCover v ∈ range (D.cuff j).curve := hp1 ▸ hpB
  have hcomp : D.model.halfPlaneCover v ∉
      connectedComponentIn (frontier D.kernel) (D.model.halfPlaneCover u) := by
    rw [D.cuff_connectedComponentIn i huA]
    intro hvi
    exact hij (D.cuff_index_eq_of_common_point hvi hvB)
  have hopen : openHSegment u v ⊆ D.model.halfPlaneCover ⁻¹' D.kernel :=
    D.model.openHSegment_subset_preimage_of_distinct_frontier_components D.kernel
      (isOpen_pantsNielsenKernel _ _ _ D.pants) D.kernel_preimage_hConvex
      u v (hfront i huA) (hfront j hvB) hcomp
  have hopenInto : D.model.halfPlaneCover '' openHSegment u v ⊆ range p.curve ∩ D.kernel := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨?_, hopen hw⟩
    rw [htrace]
    exact ⟨w, ((mem_openHSegment_iff huv).mp hw).1, rfl⟩
  have hinterior : ∀ a ∈ Ioo (0 : I) 1, p.curve a ∈ D.kernel := by
    intro a ha
    obtain ⟨w, hw, hpw⟩ := htrace ▸ mem_range_self a
    have hwu : w ≠ u := by
      intro he
      have hea : p.curve a = p.curve 0 :=
        hpw.symm.trans ((congrArg D.model.halfPlaneCover he).trans hp0.symm)
      exact (ne_of_gt ha.1) (hgeo.1 hea)
    have hwv : w ≠ v := by
      intro he
      have hea : p.curve a = p.curve 1 :=
        hpw.symm.trans ((congrArg D.model.halfPlaneCover he).trans hp1.symm)
      exact (ne_of_lt ha.2) (hgeo.1 hea)
    have hwopen := (mem_openHSegment_iff huv).mpr ⟨hw, hwu, hwv⟩
    exact hpw ▸ hopen hwopen
  obtain ⟨L, huL, hL⟩ := (D.cuff i).exists_complete_line_through_lift u huA
  obtain ⟨K, hvK, hK⟩ := (D.cuff j).exists_complete_line_through_lift v hvB
  have hnearLK : ∀ a ∈ L.carrier, ∀ b ∈ K.carrier, dist u v ≤ dist a b := by
    intro a ha b hb
    have haA : D.model.halfPlaneCover a ∈ range (D.cuff i).curve :=
      hL.symm ▸ mem_image_of_mem D.model.halfPlaneCover ha
    have hbB : D.model.halfPlaneCover b ∈ range (D.cuff j).curve :=
      hK.symm ▸ mem_image_of_mem D.model.halfPlaneCover hb
    exact (hnear _ haA _ hbB).trans (D.model.distance_halfPlaneCover_le a b)
  obtain ⟨N, huorth, hvorth⟩ :=
    L.exists_common_perpendicular_of_minimizing_endpoints K u v huL hvK huv hnearLK
  have hNu : N.OrthogonalAt L u :=
    ⟨huorth.2.1, huorth.1, (real_inner_comm _ _).trans huorth.2.2⟩
  have hNv : N.OrthogonalAt K v :=
    ⟨hvorth.2.1, hvorth.1, (real_inner_comm _ _).trans hvorth.2.2⟩
  obtain ⟨a, ha, hau⟩ := L.exists_point_ne u
  obtain ⟨b, hb, hbv⟩ := K.exists_point_ne v
  have hstart : HasRegularOrthogonalInwardGerms D.riemannSurface
      (range p.curve ∩ D.kernel) (range (D.cuff i).curve) (p.curve 0) := by
    rw [hp0, hL]
    exact (D.model.regularOrthogonalInwardGerms_projected N L u v a
      hNu huv hau.symm hvorth.2.1 ha).mono hopenInto (subset_refl _)
  have hend : HasRegularOrthogonalInwardGerms D.riemannSurface
      (range p.curve ∩ D.kernel) (range (D.cuff j).curve) (p.curve 1) := by
    rw [hp1, hK]
    have hg := D.model.regularOrthogonalInwardGerms_projected N K v u b
      hNv huv.symm hbv.symm huorth.2.1 hb
    rw [openHSegment_comm huv.symm] at hg
    exact hg.mono hopenInto (subset_refl _)
  exact ⟨p, hgeo, hclosed, hinterior, hpA, hpB, hstart, hend, hmin⟩

end LowDimensionalTopology.Geometry.Teichmuller
