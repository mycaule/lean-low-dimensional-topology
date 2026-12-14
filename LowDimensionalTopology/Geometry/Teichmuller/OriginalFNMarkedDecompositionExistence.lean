/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedCuffExistence
import all LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedCuffExistence
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.GeodesicDecompositionMaximality

/-! The actual marked geodesic representatives of a reference FN cuff
system form a complete decomposing system in any specified target model.
An extra target curve would pull back to a source geodesic disjoint from
every reference cuff, contradicting the given original maximality. This
does not assume simultaneous ambient straightening or a cardinal bound. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic LiZhongQC

private theorem marked_cuff_family_maximal
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc) (m : MarkedRiemannSurface.{0,0} R)
    (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
    (q : Fin (3 * g - 3) → OriginalClosedGeodesic N)
    (hqsimple : ∀ j, Function.Injective ((q j).periodic.lift : AddCircle (1 : ℝ) → m.carrier))
    (hfamily : IsSimpleGeodesicFamily N (range (fun j => range (q j).curve)))
    (hqfree : ∀ j, FreelyHomotopic
      ⟨m.markingMap (D₀.cuff j).toLoop.1, (D₀.cuff j).toLoop.2.map m.markingMap.continuous⟩
      (q j).toLoop) :
    IsGeodesicDecomposingSystem N (range (fun j => range (q j).curve)) := by
  let := R.compactSpace
  let := m.surface.compactSpace
  refine ⟨hfamily, ?_⟩
  intro K hK hsub C hC
  by_contra hnot
  obtain ⟨r, hr, htr⟩ := hK.1 C hC
  obtain ⟨a, hatrace, hafree⟩ := r.exists_essentialSimpleCircle hr
  let b := a.mapHomeomorph m.marking.toHomeomorph.symm
  obtain ⟨s, hsfree, hssimple⟩ := simpleClosedGeodesicRepresentatives R g M
    (Nat.succ_le_of_lt hg) hgenus b
  have hdis (i : Fin (3 * g - 3)) : Disjoint (range (D₀.cuff i).curve) (range s.curve) := by
    obtain ⟨c, hctrace, hcfree⟩ := (q i).exists_essentialSimpleCircle (hqsimple i)
    let d := c.mapHomeomorph m.marking.toHomeomorph.symm
    have hback := s30b_fh_map m.marking.toHomeomorph.symm.continuous
      (s30b_fh_trans hcfree (s30b_fh_symm (hqfree i)))
    have hdfree : FreelyHomotopic (circleRepresentativeLoop d.val) (D₀.cuff i).toLoop :=
      s30b_fh_trans hback (s30b_fh_of_eq
        (fun t => m.marking.toHomeomorph.symm_apply_apply ((D₀.cuff i).toLoop.2 t)))
    have htarget : Disjoint (range c.val) (range a.val) := by
      rw [hctrace, hatrace, htr]
      exact hK.2 (hsub (mem_range_self i)) hC (fun h => hnot ⟨i, h⟩)
    have hsource : Disjoint (range d.val) (range b.val) := by
      apply Set.disjoint_left.mpr
      rintro x ⟨u, hux⟩ ⟨v, hvx⟩
      have huv : c.val u = a.val v :=
        m.marking.toHomeomorph.symm.injective (hux.trans hvx.symm)
      exact Set.disjoint_left.mp htarget (mem_range_self u) ⟨v, huv.symm⟩
    rcases (D₀.cuff i).trace_eq_or_disjoint_of_disjoint_circle_representatives s
      d b hdfree hsfree hsource with heq | hdis
    · have hclass := circle_class_eq_of_simple_trace_eq (D₀.cuff i) s
        (D₀.simple i) hssimple d b hdfree hsfree heq
      have hca : c.freeClass = a.freeClass :=
        (essentialSimpleFreeClassEquiv m.marking.toHomeomorph.symm).injective hclass
      have hnewtrace := trace_eq_of_circle_class_eq (q i) r hr c a hcfree hafree hca
      exact False.elim (hnot ⟨i, hnewtrace.trans htr⟩)
    · exact hdis
  apply D₀.decomposing.not_simple_closed_geodesic_subset_complement s hssimple
  intro x hx hunion
  obtain ⟨B, ⟨i, rfl⟩, hxi⟩ := Set.mem_sUnion.mp hunion
  exact Set.disjoint_left.mp (hdis i) hxi hx

/-- The prescribed original reference cuffs determine an actual ordered
decomposing system on every marked target in its specified hyperbolic model.
Simplicity, geometric distinctness, inclusion maximality and each oriented
full free class are all produced without a target-geometry certificate. -/
theorem OriginalFNRealization.exists_marked_decomposing_cuffs
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc) (m : MarkedRiemannSurface.{0,0} R)
    (N : HyperbolicSurfaceModel m.surface.toRiemannSurface) :
    ∃ q : Fin (3 * g - 3) → OriginalClosedGeodesic N,
      (∀ j, Function.Injective ((q j).periodic.lift : AddCircle (1 : ℝ) → m.carrier)) ∧
      Function.Injective (fun j => range (q j).curve) ∧
      IsGeodesicDecomposingSystem N (range (fun j => range (q j).curve)) ∧
      ∀ j, FreelyHomotopic
        ⟨m.markingMap (D₀.cuff j).toLoop.1, (D₀.cuff j).toLoop.2.map m.markingMap.continuous⟩
        (q j).toLoop := by
  obtain ⟨q, hqsimple, hqdistinct, hqfamily, hqfree⟩ :=
    D₀.exists_marked_simple_disjoint_cuffs hg hgenus m N
  exact ⟨q, hqsimple, hqdistinct,
    marked_cuff_family_maximal hg hgenus D₀ m N q hqsimple hqfamily hqfree, hqfree⟩

end LowDimensionalTopology.Geometry.Teichmuller
