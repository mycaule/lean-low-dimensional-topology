/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNTransverseMarkedDisjointness
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedCuffExistence
import all LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedCuffExistence

/-!
# Actual transverse geodesics on marked targets

The marked simple representative is constructed from the original embedded
circle. Equality of target traces would identify the original unoriented
circle classes. Disjointness on the target would, under the inverse marking,
give disjoint original geodesic representatives, contradicting their actual
intersection and uniqueness of the original full free geodesic trace.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic LiZhongQC

/-- Distinct intersecting simple original geodesics have distinct
intersecting simple representatives on every actual marked target, with
the same full oriented free classes and the prescribed target cuff. -/
theorem exists_marked_simple_geodesic_intersecting_of_original_intersecting
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (q τ : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hτ : Function.Injective (τ.periodic.lift : AddCircle (1 : ℝ) → X))
    (hne : range τ.curve ≠ range q.curve)
    (hinter : (range τ.curve ∩ range q.curve).Nonempty)
    (m : MarkedRiemannSurface.{0,0} R)
    (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
    (qTarget : OriginalClosedGeodesic N)
    (hqTarget : Function.Injective (qTarget.periodic.lift : AddCircle (1 : ℝ) → m.carrier))
    (hqfree : FreelyHomotopic
      ⟨m.markingMap q.toLoop.1, q.toLoop.2.map m.markingMap.continuous⟩ qTarget.toLoop) :
    ∃ τTarget : OriginalClosedGeodesic N,
      Function.Injective (τTarget.periodic.lift : AddCircle (1 : ℝ) → m.carrier) ∧
      FreelyHomotopic ⟨m.markingMap τ.toLoop.1,
        τ.toLoop.2.map m.markingMap.continuous⟩ τTarget.toLoop ∧
      range τTarget.curve ≠ range qTarget.curve ∧
      (range τTarget.curve ∩ range qTarget.curve).Nonempty := by
  let := R.compactSpace
  let := m.surface.compactSpace
  let e := m.marking.toHomeomorph
  obtain ⟨c, _hctrace, hcfree⟩ := τ.exists_essentialSimpleCircle hτ
  obtain ⟨d, _hdtrace, hdfree⟩ := q.exists_essentialSimpleCircle hq
  let c' := c.mapHomeomorph e
  let d' := d.mapHomeomorph e
  have hS : m.surface.HasGenus g := by
    obtain ⟨u⟩ := hR
    exact ⟨e.symm.trans u⟩
  obtain ⟨τTarget, hτfree, hτTarget⟩ := simpleClosedGeodesicRepresentatives
    m.surface g N (by omega) hS c'
  have hdTarget : FreelyHomotopic (circleRepresentativeLoop d'.val) qTarget.toLoop :=
    s30b_fh_trans (s30b_fh_map e.continuous hdfree) hqfree
  have hτTargetfree : FreelyHomotopic
      ⟨m.markingMap τ.toLoop.1, τ.toLoop.2.map m.markingMap.continuous⟩ τTarget.toLoop :=
    s30b_fh_trans (s30b_fh_symm (s30b_fh_map e.continuous hcfree)) hτfree
  have hneTarget : range τTarget.curve ≠ range qTarget.curve := by
    intro he
    have hclass := circle_class_eq_of_simple_trace_eq τTarget qTarget hτTarget hqTarget
      c' d' hτfree hdTarget he
    have hsource : c.freeClass = d.freeClass :=
      (essentialSimpleFreeClassEquiv e).injective hclass
    exact hne (trace_eq_of_circle_class_eq τ q hq c d hcfree hdfree hsource)
  refine ⟨τTarget, hτTarget, hτTargetfree, hneTarget, ?_⟩
  by_contra hnot
  have hdis : Disjoint (range qTarget.curve) (range τTarget.curve) := by
    apply Set.disjoint_left.mpr
    intro x hxq hxτ
    exact hnot ⟨x, hxτ, hxq⟩
  have hqback : FreelyHomotopic
      ⟨e.symm qTarget.toLoop.1, qTarget.toLoop.2.map e.symm.continuous⟩ q.toLoop :=
    s30b_fh_trans (s30b_fh_symm (s30b_fh_map e.symm.continuous hqfree))
      (s30b_fh_of_eq (fun t => e.symm_apply_apply (q.toLoop.2 t)))
  obtain ⟨τBack, _hτBack, hτBackfree, hdisBack⟩ :=
    exists_marked_simple_geodesic_disjoint_of_original_disjoint m.surface R
      (by omega) hR N M qTarget τTarget hqTarget hτTarget hdis e.symm q hq hqback
  have hτback : FreelyHomotopic τ.toLoop τBack.toLoop :=
    s30b_fh_trans
      (s30b_fh_of_eq (fun t => (e.symm_apply_apply (τ.toLoop.2 t)).symm))
      (s30b_fh_trans (s30b_fh_map e.symm.continuous hτTargetfree) hτBackfree)
  have htrace := τ.trace_eq_of_freelyHomotopic_general τBack hτback
  obtain ⟨x, hxτ, hxq⟩ := hinter
  exact Set.disjoint_left.mp hdisBack hxq (htrace ▸ hxτ)

end LowDimensionalTopology.Geometry.Teichmuller
