/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutLiftConvexity
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalDisjointCircleGeodesics
public import LowDimensionalTopology.Geometry.Fuchsian.Signature.Realization.GeneralSignatureTargetCore
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutFrontierCensus
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SimpleClosedGeodesicRepresentatives
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.GeodesicDecompositionMaximality
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicCircle
public import LowDimensionalTopology.Geometry.Surfaces.EssentialSimpleCircleRangeClassUnconditional

/-! # Straightening an actual circle inside an actual cut component

The actual circle lift stays in one convex chamber of the full lifted cut.
Its two limiting endpoints put its geodesic axis in that chamber's closure.
This retains the original component, rather than merely showing that the
straightened curve avoids the cutting curves somewhere on the surface.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology UpperHalfPlane OnePoint Pointwise

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Fuchsian Mobius Teichmuller

/-- Straightening the same original free class of an actual circle inside a
cut component stays in the closure of that same component. -/
theorem OriginalClosedGeodesic.trace_subset_cut_closure_of_circle
    {X : Type} [TopologicalSpace X] [CompactSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (L : Set (Set X))
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L)
    (c : EssentialSimpleCircle X) (hcP : range c.val ⊆ P)
    (q : OriginalClosedGeodesic M)
    (hfree : LiZhongQC.FreelyHomotopic (circleRepresentativeLoop c.val) q.toLoop) :
    range q.curve ⊆ closure P := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcov, _hAH, hA, ht⟩ := exists_hyperbolic_cover_of_not_null hp
    (circleRepresentativeLoop c.val) (essentialSimpleCircle_loop_not_null c)
  have hq := q.trace_eq_axis_image_of_circle_freeHomotopy hp c hfree A hAΓ hA ht hcov
  obtain ⟨Q, S, haxis, _hclosed, hconn, hzero, hinfty, _hboundary, hproj⟩ :=
    exists_normalized_periodic_trace_of_covers_circle hp c.val A hAΓ hA ht hcov
  have hSne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, image_empty, closure_empty] at hzero
    exact hzero
  obtain ⟨u, hu⟩ := hSne
  let z : M.halfPlaneCover ⁻¹' P := ⟨Q⁻¹ • u, hcP (hproj u hu)⟩
  let K := connectedComponentIn (M.halfPlaneCover ⁻¹' P) z.val
  have hSK : (fun v : ℍ => Q⁻¹ • v) '' S ⊆ K := by
    apply (hconn.image _ (continuous_const_smul Q⁻¹).continuousOn).subset_connectedComponentIn
      (show z.val ∈ (fun v : ℍ => Q⁻¹ • v) '' S from ⟨u, hu, rfl⟩)
    rintro _ ⟨v, hv, rfl⟩
    exact hcP (hproj v hv)
  let V := (fun v : ℍ => Q • v) '' K
  have hSV : S ⊆ V := by
    intro v hv
    exact ⟨Q⁻¹ • v, hSK ⟨v, hv, rfl⟩, smul_inv_smul Q v⟩
  have hV : HConvex V :=
    (M.halfPlane_geodesicComplement_component_hConvex L hgeo P hP z).isometry_image
      (realGL_isometry (Matrix.SpecialLinearGroup.mapGL ℝ Q))
  have hends : (HalfPlaneLine.vertical 0).idealEndpoints ⊆
      closure (halfPlaneBoundaryPoint '' V) := by
    rw [vertical_idealEndpoints]
    intro v hv
    have hcl : closure (halfPlaneBoundaryPoint '' S) ⊆
        closure (halfPlaneBoundaryPoint '' V) := closure_mono (image_mono hSV)
    rcases hv with rfl | rfl
    · exact hcl (by simpa only [Complex.ofReal_zero] using hzero)
    · exact hcl hinfty
  have hline := halfPlaneLine_subset_closure_of_ideal_closure V hV
    (HalfPlaneLine.vertical 0) hends
  rw [hq]
  rintro x ⟨v, hv, rfl⟩
  have hv' : Q • v ∈ closure V := hline (by rw [← haxis]; exact ⟨v, hv, rfl⟩)
  have hm : M.halfPlaneCover (Q⁻¹ • (Q • v)) ∈ closure P := by
    apply map_mem_closure
      (M.halfPlaneCover_covering.continuous.comp (continuous_const_smul Q⁻¹)) hv'
    rintro _ ⟨w, hw, rfl⟩
    change M.halfPlaneCover (Q⁻¹ • (Q • w)) ∈ P
    rw [inv_smul_smul]
    exact connectedComponentIn_subset (M.halfPlaneCover ⁻¹' P) z.val hw
  simpa only [inv_smul_smul] using hm

/-- A nonperipheral original circle inside an actual finite cut component
has its actual simple geodesic representative strictly inside that component.
Nonperipheral here is tested in the original free classes, against every
actual circle whose image is one of the specified cutting curves. -/
theorem exists_simple_closed_geodesic_in_cut_of_nonperipheral_circle
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) (L : Set (Set X))
    (hL : L.Finite)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L)
    (c : EssentialSimpleCircle X) (hcP : range c.val ⊆ P)
    (hnonper : ∀ d : EssentialSimpleCircle X, range d.val ∈ L → c.freeClass ≠ d.freeClass) :
    ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧
      LiZhongQC.FreelyHomotopic (circleRepresentativeLoop c.val) q.toLoop ∧
      range q.curve ⊆ P := by
  let := R.compactSpace
  let := R.t2Space
  obtain ⟨q, hfree, hq⟩ := simpleClosedGeodesicRepresentatives R g M hg hgenus c
  have hgeo' : ∀ C ∈ L, ∃ r : OriginalClosedGeodesic M, range r.curve = C := by
    intro C hC
    obtain ⟨r, _hr, htrace⟩ := hgeo C hC
    exact ⟨r, htrace⟩
  have hclosure := q.trace_subset_cut_closure_of_circle L hgeo' P hP c hcP hfree
  have hPc : P ⊆ (⋃₀ L)ᶜ := by
    obtain ⟨x, _hx, rfl⟩ := hP
    exact connectedComponentIn_subset _ _
  obtain ⟨c', hc'trace, hc'free⟩ := q.exists_essentialSimpleCircle hq
  have hcc' : c.freeClass = c'.freeClass := by
    apply (EssentialSimpleCircle.freeClass_eq_iff _ _).mpr
    exact Or.inl ((circleRepresentativeLoop_freelyHomotopic_iff c.val c'.val).mp
      (LiZhongQC.s30b_fh_trans hfree (LiZhongQC.s30b_fh_symm hc'free)))
  have hdis (C : Set X) (hC : C ∈ L) : Disjoint (range q.curve) C := by
    obtain ⟨r, hr, hrtrace⟩ := hgeo C hC
    obtain ⟨d, hdtrace, hdfree⟩ := r.exists_essentialSimpleCircle hr
    have hdL : range d.val ∈ L := by rw [hdtrace, hrtrace]; exact hC
    have hne : range q.curve ≠ range r.curve := by
      intro he
      exact hnonper d hdL (hcc'.trans
        (c'.freeClass_eq_of_range_eq d (hc'trace.trans (he.trans hdtrace.symm))))
    rw [← hrtrace]
    apply q.disjoint_of_disjoint_circle_representatives_of_trace_ne r c d hfree hdfree _ hne
    apply Set.disjoint_left.mpr
    intro x hxc hxd
    exact hPc (hcP hxc) (mem_sUnion.mpr ⟨range d.val, hdL, hxd⟩)
  refine ⟨q, hq, hfree, ?_⟩
  intro x hx
  by_contra hxP
  have hfront : x ∈ frontier P := by
    exact ⟨hclosure hx, fun h => hxP (interior_subset h)⟩
  obtain ⟨C, hC, hxC⟩ := M.geodesicComplement_frontier_subset_cut L hL hgeo' P hP hfront
  exact Set.disjoint_left.mp (hdis C hC) hx hxC

/-- Maximality forces every actual essential circle contained in a component
to have the original unoriented free class of one of the cutting cuffs. -/
theorem IsGeodesicDecomposingSystem.circle_in_component_is_peripheral
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {L : Set (Set X)}
    (hL : IsGeodesicDecomposingSystem M L) (hfinite : L.Finite)
    (P : Set X) (hP : P ∈ hL.pantsDecomposition)
    (c : EssentialSimpleCircle X) (hcP : range c.val ⊆ P) :
    ∃ d : EssentialSimpleCircle X, range d.val ∈ L ∧ c.freeClass = d.freeClass := by
  by_contra h
  have hnonper : ∀ d : EssentialSimpleCircle X, range d.val ∈ L → c.freeClass ≠ d.freeClass := by
    intro d hd he
    exact h ⟨d, hd, he⟩
  obtain ⟨q, hq, _hfree, hqP⟩ :=
    exists_simple_closed_geodesic_in_cut_of_nonperipheral_circle R hg hgenus M L hfinite
      (fun _ hC => hL.exists_geodesic hC) P hP c hcP hnonper
  exact hL.not_simple_closed_geodesic_subset_pantsComponent hP q hq hqP

end LowDimensionalTopology.Geometry.Surfaces
