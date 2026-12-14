/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.ThickMarkedOrbit
public import LowDimensionalTopology.Geometry.Teichmuller.CircleNullHomotopyDescent

/-! Free classes carried by actual marked lifts. Their full lengths are bounded by
the displacement of the corresponding transformation at a common base point. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius Fuchsian
open Filter

namespace ThickMarking

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)

open LiZhongQC

/-- Lift a full loop once and retain its genuine endpoint transformation. -/
theorem exists_loop_deck (M : HyperbolicSurfaceModel R.toRiemannSurface) (α : Loop X) :
    ∃ (a : deck M.halfPlaneCover) (w : C(unitInterval, ℍ)),
      (∀ t, M.halfPlaneCover (w t) = α.2 t) ∧ w 1 = a • w 0 := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨_, _, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨z, hz⟩ := hp.2.2.1 (α.2 0)
  obtain ⟨w, hw, _⟩ := hp.1.exists_path_lifts α.2.toContinuousMap z hz.symm
  have hw' (t : unitInterval) : M.halfPlaneCover (w t) = α.2 t := congrFun hw t
  obtain ⟨a, ha⟩ := covering_exists_deck_map hp.1 (w 0) (w 1)
    (by rw [hw', hw', α.2.source, α.2.target])
  exact ⟨a, w, hw', ha.symm⟩

/-- Comparison with a displacement at the origin does not require the
given lift of the loop to start at the origin. -/
theorem exists_geodesic_le_displacement (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (α : Loop X) (hα : ¬ IsNullHomotopicLoop α) (a : deck M.halfPlaneCover)
    (w : C(unitInterval, ℍ)) (hw : ∀ t, M.halfPlaneCover (w t) = α.2 t)
    (ha : w 1 = a • w 0) :
    ∃ q : OriginalClosedGeodesic M, FreelyHomotopic α q.toLoop ∧
      q.length.toReal ≤ dist UpperHalfPlane.I (a • UpperHalfPlane.I) := by
  let := R.compactSpace
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hA'⟩ := matrix_of_deck M a
  have hdeck (z : ℍ) : M.halfPlaneCover (A • z) = M.halfPlaneCover z := by
    rw [← hA', deck.proj_smul a]
  have hAΓ : A ∈ Γ := (hΓ A).mpr hdeck
  rw [hA'] at ha
  have hA : realSLMobius A ≠ 1 := by
    intro he
    let z := UpperHalfPlane.I
    have hfix : A • z = z := by simpa [he] using (realSLMobius_action A z).symm
    have hc : Covers M.halfPlaneCover A (constantLoop (M.halfPlaneCover z)) := by
      refine ⟨fun _ => z, continuousOn_const, ?_, hfix.symm⟩
      intro t ht
      rw [Path.extend_extends' _ (⟨t, ht⟩ : unitInterval)]
      rfl
    exact hα ⟨_, s30b_fh_symm (s30a_fh_bwd hp hAΓ hc w ha α fun t => (hw t).symm)⟩
  have hmem := (M.cayley_conjugate_mem_group_iff_deck A).mpr hdeck
  have hne' : cayleyMobius * realSLMobius A * cayleyMobius⁻¹ ≠ 1 := by
    intro h
    apply hA
    have h' := congrArg (fun a => cayleyMobius⁻¹ * a * cayleyMobius) h
    simpa [mul_assoc] using h'
  have hh := (mobiusHyperbolic_conjugation _ _).mp (M.hyperbolic_of_compact _ hmem hne')
  have ht := (realSLMobius_hyperbolic_iff A hA).mp hh
  obtain ⟨q, hq, _⟩ := M.exists_original_closed_geodesic_of_hyperbolic_deck A hdeck hA ht
  refine ⟨q, s30b_fh_symm (s30a_fh_bwd hp hAΓ hq w ha α fun t => (hw t).symm), ?_⟩
  obtain ⟨_, _, _, hpos, _⟩ := exists_unitSpeed_axis_with_actual_period A hA ht
  rw [q.length_eq_translationLength_of_covers hp A hAΓ ht hq, ENNReal.toReal_ofReal hpos.le]
  have hb : BddBelow (range (hDisplacement (hSLIsometry A))) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩
  rw [hA']
  exact csInf_le hb (mem_range_self UpperHalfPlane.I)

variable {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (m : MarkedRiemannSurface.{0, 0} R)
    (M : HyperbolicSurfaceModel m.surface.toRiemannSurface)

/-- Pulling the actual simple periodic circle back by the marking transfers
a marked lower bound on every simple class to the whole covering. -/
theorem separated {δ : ℝ}
    (h : ∀ c, δ < (markedLengthSpectrum R hg hgenus (TeichmullerSpace.mk m) c : ℝ))
    (z w : ℍ) (he : M.halfPlaneCover z = M.halfPlaneCover w) (hne : z ≠ w) :
    δ ≤ dist z w := by
  let := m.surface.compactSpace
  refine M.fiber_separated_of_simple_length_bound m.surface ?_ z w he hne
  intro q hq
  obtain ⟨d, _, hd⟩ := q.exists_essentialSimpleCircle hq
  let c := d.mapHomeomorph m.marking.toHomeomorph.symm
  have hd' : FreelyHomotopic (circleRepresentativeLoop
      (c.mapHomeomorph m.marking.toHomeomorph).1) q.toLoop := by
    have hcd : c.mapHomeomorph m.marking.toHomeomorph = d :=
      EssentialSimpleCircle.mapHomeomorph_symm m.marking.toHomeomorph.symm d
    rw [hcd]
    exact hd
  rw [← markedLengthSpectrum_mk_eq R hg hgenus c m M q hd']
  exact (h c.freeClass).le

/-- The comparison lift can project to any circle map homotopic to the
marked circle. This allows smoothing within the same homotopy class. -/
theorem marked_length_le_of_lift (c : EssentialSimpleCircle X)
    (b : EssentialSimpleCircle m.carrier)
    (h : b.1.Homotopic (c.mapHomeomorph m.marking.toHomeomorph).1)
    (a : deck M.halfPlaneCover) (w : C(unitInterval, ℍ))
    (hw : ∀ t, M.halfPlaneCover (w t) = (circleRepresentativeLoop b.1).2 t)
    (ha : w 1 = a • w 0) :
    (markedLengthSpectrum R hg hgenus (TeichmullerSpace.mk m) c.freeClass : ℝ) ≤
      dist UpperHalfPlane.I (a • UpperHalfPlane.I) := by
  obtain ⟨q, hq, hle⟩ := exists_geodesic_le_displacement m.surface M _
    (essentialSimpleCircle_loop_not_null b) a w hw ha
  rw [markedLengthSpectrum_mk_eq R hg hgenus c m M q
    (s30b_fh_trans (circleRepresentativeLoop_homotopic h.symm) hq)]
  exact hle

end ThickMarking

end LowDimensionalTopology.Geometry.Teichmuller
