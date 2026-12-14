/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SimpleClosedGeodesicRepresentatives
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalDisjointCircleGeodesics
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicCircle
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffFreeHomotopyClock
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicNoncompactUniqueness
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMirrorMarkedTransport

/-! Construct all prescribed global cuff representatives on any actual
marked target, in its specified hyperbolic model. Their original full
oriented free classes, simplicity, geometric distinctness and pairwise
disjointness are proved together. Maximality, simultaneous ambient
straightening and a complete target pants realization are not asserted. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic LiZhongQC

private theorem trace_eq_of_circle_class_eq
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q r : OriginalClosedGeodesic M)
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X))
    (c d : EssentialSimpleCircle X)
    (hc : FreelyHomotopic (circleRepresentativeLoop c.val) q.toLoop)
    (hd : FreelyHomotopic (circleRepresentativeLoop d.val) r.toLoop)
    (hclass : c.freeClass = d.freeClass) : range q.curve = range r.curve := by
  rcases (c.freeClass_eq_iff d).mp hclass with hhom | hhom
  · exact q.trace_eq_of_freelyHomotopic_general r
      (s30b_fh_trans (s30b_fh_symm hc) (s30b_fh_trans (circleRepresentativeLoop_homotopic hhom) hd))
  · have hrev := originalFreeHomotopy_reverse hd
    have hqr : FreelyHomotopic q.toLoop ⟨r.toLoop.1, r.toLoop.2.symm⟩ :=
      s30b_fh_trans (s30b_fh_symm hc)
        (s30b_fh_trans (circleRepresentativeLoop_homotopic hhom)
          (s30b_fh_trans (circleRepresentativeLoop_reverse d.val) hrev))
    obtain ⟨r', _hr', hpoint, _hlen, hfree⟩ := r.exists_actual_parametric_reverse hr
    apply (q.trace_eq_of_freelyHomotopic_general r'
      (s30b_fh_trans hqr (s30b_fh_symm hfree))).trans
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨-t, (hpoint t).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨-t, by rw [hpoint, neg_neg]⟩

private theorem circle_class_eq_of_simple_trace_eq
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q r : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X))
    (c d : EssentialSimpleCircle X)
    (hc : FreelyHomotopic (circleRepresentativeLoop c.val) q.toLoop)
    (hd : FreelyHomotopic (circleRepresentativeLoop d.val) r.toLoop)
    (htrace : range q.curve = range r.curve) : c.freeClass = d.freeClass := by
  apply Eq.symm
  apply (d.freeClass_eq_iff c).mpr
  rcases q.free_or_reverse_of_simple_trace_eq r hq hr htrace with hfree | hfree
  · left
    exact (circleRepresentativeLoop_freelyHomotopic_iff d.val c.val).mp
      (s30b_fh_trans hd (s30b_fh_trans hfree (s30b_fh_symm hc)))
  · right
    have hrev := originalFreeHomotopy_reverse hc
    exact (circleRepresentativeLoop_freelyHomotopic_iff d.val (c.val.comp circleReversal)).mp
      (s30b_fh_trans hd (s30b_fh_trans hfree
        (s30b_fh_trans (s30b_fh_symm hrev) (s30b_fh_symm (circleRepresentativeLoop_reverse c.val)))))

/-- All original reference cuffs have actual distinct disjoint simple
closed-geodesic representatives on any marked target in the specified
target model, with exactly their marked oriented full free classes.
No simultaneous-straightening or target-realization certificate is used. -/
theorem OriginalFNRealization.exists_marked_simple_disjoint_cuffs
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc) (m : MarkedRiemannSurface.{0,0} R)
    (N : HyperbolicSurfaceModel m.surface.toRiemannSurface) :
    ∃ q : Fin (3 * g - 3) → OriginalClosedGeodesic N,
      (∀ j, Function.Injective ((q j).periodic.lift : AddCircle (1 : ℝ) → m.carrier)) ∧
      Function.Injective (fun j => range (q j).curve) ∧
      IsSimpleGeodesicFamily N (range (fun j => range (q j).curve)) ∧
      ∀ j, FreelyHomotopic
        ⟨m.markingMap (D₀.cuff j).toLoop.1, (D₀.cuff j).toLoop.2.map m.markingMap.continuous⟩
        (q j).toLoop := by
  classical
  let := R.compactSpace
  let := m.surface.compactSpace
  have hc (j : Fin (3 * g - 3)) := (D₀.cuff j).exists_essentialSimpleCircle (D₀.simple j)
  choose c hctrace hcfree using hc
  let d (j : Fin (3 * g - 3)) := (c j).mapHomeomorph m.marking.toHomeomorph
  have hmgenus : m.surface.HasGenus g := by
    obtain ⟨e⟩ := hgenus
    exact ⟨m.marking.toHomeomorph.symm.trans e⟩
  have hq (j : Fin (3 * g - 3)) := simpleClosedGeodesicRepresentatives m.surface g N
    (Nat.succ_le_of_lt hg) hmgenus (d j)
  choose q hqfree hqsimple using hq
  have hdistinct : Function.Injective (fun j => range (q j).curve) := by
    intro i j htrace
    have hdclass := circle_class_eq_of_simple_trace_eq (q i) (q j) (hqsimple i) (hqsimple j)
      (d i) (d j) (hqfree i) (hqfree j) htrace
    have hcclass : (c i).freeClass = (c j).freeClass :=
      (essentialSimpleFreeClassEquiv m.marking.toHomeomorph).injective hdclass
    exact D₀.distinct (trace_eq_of_circle_class_eq (D₀.cuff i) (D₀.cuff j) (D₀.simple j)
      (c i) (c j) (hcfree i) (hcfree j) hcclass)
  have hdis (i j : Fin (3 * g - 3)) (hij : i ≠ j) : Disjoint (range (q i).curve) (range (q j).curve) := by
    have hold : Disjoint (range (c i).val) (range (c j).val) := by
      rw [hctrace, hctrace]
      exact D₀.decomposing.pairwise_disjoint (mem_range_self i) (mem_range_self j)
        (fun h => hij (D₀.distinct h))
    have hdd : Disjoint (range (d i).val) (range (d j).val) := by
      apply Set.disjoint_left.mpr
      rintro x ⟨a, hax⟩ ⟨b, hbx⟩
      have hab : (c i).val a = (c j).val b :=
        m.marking.toHomeomorph.injective (hax.trans hbx.symm)
      exact Set.disjoint_left.mp hold (mem_range_self a) ⟨b, hab.symm⟩
    exact (q i).disjoint_of_disjoint_circle_representatives_of_trace_ne (q j)
      (d i) (d j) (hqfree i) (hqfree j) hdd (fun h => hij (hdistinct h))
  refine ⟨q, hqsimple, hdistinct, ⟨?_, ?_⟩, ?_⟩
  · rintro C ⟨j, rfl⟩
    exact ⟨q j, hqsimple j, rfl⟩
  · rintro C ⟨i, rfl⟩ D ⟨j, rfl⟩ hne
    exact hdis i j (fun h => hne (congrArg (fun k => range (q k).curve) h))
  · intro j
    exact s30b_fh_trans (s30b_fh_symm (s30b_fh_map m.markingMap.continuous (hcfree j))) (hqfree j)

end LowDimensionalTopology.Geometry.Teichmuller
