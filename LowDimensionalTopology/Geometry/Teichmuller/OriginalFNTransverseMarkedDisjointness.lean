/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNThreeBlockData
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCompletedCutFibres
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedCuffExistence
import all LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedCuffExistence

/-! The actual support condition in the original three-block data excludes
every other cuff. This remains true after choosing the simple geodesic in
the same marked transverse free class on any actual marked target. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic LiZhongQC

/-- Disjoint simple original geodesics retain disjoint simple geodesic
representatives after any marked homeomorphism of closed surfaces. -/
theorem exists_marked_simple_geodesic_disjoint_of_original_disjoint
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ClosedRiemannSurface X) (S : ClosedRiemannSurface Y)
    {g : ℕ} (hg : 2 ≤ g) (hS : S.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (N : HyperbolicSurfaceModel S.toRiemannSurface)
    (q r : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X))
    (hdis : Disjoint (range q.curve) (range r.curve))
    (e : X ≃ₜ Y) (qTarget : OriginalClosedGeodesic N)
    (hqTarget : Function.Injective (qTarget.periodic.lift : AddCircle (1 : ℝ) → Y))
    (hqfree : FreelyHomotopic ⟨e q.toLoop.1, q.toLoop.2.map e.continuous⟩ qTarget.toLoop) :
    ∃ rTarget : OriginalClosedGeodesic N,
      Function.Injective (rTarget.periodic.lift : AddCircle (1 : ℝ) → Y) ∧
      FreelyHomotopic ⟨e r.toLoop.1, r.toLoop.2.map e.continuous⟩ rTarget.toLoop ∧
      Disjoint (range qTarget.curve) (range rTarget.curve) := by
  let := R.compactSpace
  let := S.compactSpace
  obtain ⟨c, hctrace, hcfree⟩ := r.exists_essentialSimpleCircle hr
  obtain ⟨d, hdtrace, hdfree⟩ := q.exists_essentialSimpleCircle hq
  let c' := c.mapHomeomorph e
  let d' := d.mapHomeomorph e
  obtain ⟨rTarget, hrfree, hrTarget⟩ := simpleClosedGeodesicRepresentatives S g N hg hS c'
  have hdTarget : FreelyHomotopic (circleRepresentativeLoop d'.val) qTarget.toLoop :=
    s30b_fh_trans (s30b_fh_map e.continuous hdfree) hqfree
  have hcd : Disjoint (range c'.val) (range d'.val) := by
    apply Set.disjoint_left.mpr
    rintro y ⟨a, ha⟩ ⟨b, hb⟩
    have hab : c.val a = d.val b := e.injective (ha.trans hb.symm)
    have hc : c.val a ∈ range r.curve := hctrace ▸ mem_range_self a
    have hd : c.val a ∈ range q.curve := hab.symm ▸ hdtrace ▸ mem_range_self b
    exact Set.disjoint_left.mp hdis hd hc
  have hne : range rTarget.curve ≠ range qTarget.curve := by
    intro heq
    have hclasses := circle_class_eq_of_simple_trace_eq rTarget qTarget hrTarget hqTarget
      c' d' hrfree hdTarget heq
    have hsource : c.freeClass = d.freeClass := (essentialSimpleFreeClassEquiv e).injective hclasses
    have htr := trace_eq_of_circle_class_eq r q hq c d hcfree hdfree hsource
    have hmem : r.curve 0 ∈ range q.curve := htr ▸ mem_range_self 0
    exact Set.disjoint_left.mp hdis hmem (mem_range_self 0)
  refine ⟨rTarget, hrTarget, s30b_fh_trans
    (s30b_fh_symm (s30b_fh_map e.continuous hcfree)) hrfree, ?_⟩
  exact (rTarget.disjoint_of_disjoint_circle_representatives_of_trace_ne qTarget
    c' d' hrfree hdTarget hcd hne).symm

/-- The given three-block support itself excludes every other cuff,
including the case of two copies belonging to the same pants. -/
theorem OriginalFNThreeBlockData.tau0_disjoint_other_cuff
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} {D₀ : OriginalFNRealization M inc}
    (T : OriginalFNThreeBlockData D₀) (j k : Fin (3 * g - 3)) (hkj : k ≠ j) :
    Disjoint (range (D₀.cuff k).curve) (range (T.tau0 j).curve) := by
  apply Set.disjoint_left.mpr
  intro x hxk hxt
  have hoff (a : Fin (2 * g - 2)) : x ∉ (D₀.component a).val := by
    intro hxa
    exact D₀.component_subset_off_cut a hxa (mem_sUnion.mpr ⟨_, mem_range_self k, hxk⟩)
  rcases T.tau0_support j hxt with (hleft | hcuff) | hright
  · exact hoff _ hleft
  · exact Set.disjoint_left.mp (D₀.decomposing.pairwise_disjoint
      (mem_range_self k) (mem_range_self j) (fun he => hkj (D₀.distinct he))) hxk hcuff
  · exact hoff _ hright

/-- On every marked target, the same transverse free class has a simple
geodesic representative disjoint from each specified other actual cuff. -/
theorem OriginalFNThreeBlockData.exists_marked_tau0_disjoint_other_cuff
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    {D₀ : OriginalFNRealization M inc} (T : OriginalFNThreeBlockData D₀)
    (m : MarkedRiemannSurface.{0, 0} R)
    {N : HyperbolicSurfaceModel m.surface.toRiemannSurface}
    (D : OriginalFNRealization N inc) (t : OriginalFNMarkedTransport D₀ m D)
    (j k : Fin (3 * g - 3)) (hkj : k ≠ j) :
    ∃ r : OriginalClosedGeodesic N,
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → m.carrier) ∧
      FreelyHomotopic ⟨m.markingMap (T.tau0 j).toLoop.1,
        (T.tau0 j).toLoop.2.map m.markingMap.continuous⟩ r.toLoop ∧
      Disjoint (range (D.cuff k).curve) (range r.curve) := by
  have hS : m.surface.HasGenus g := by
    obtain ⟨e⟩ := hR
    exact ⟨m.marking.toHomeomorph.symm.trans e⟩
  exact exists_marked_simple_geodesic_disjoint_of_original_disjoint R m.surface
    (by omega) hS M N (D₀.cuff k) (T.tau0 j) (D₀.simple k) (T.tau0_simple j)
    (T.tau0_disjoint_other_cuff j k hkj) m.marking.toHomeomorph (D.cuff k)
    (D.simple k) (t.cuff_orientation k)

end LowDimensionalTopology.Geometry.Teichmuller
