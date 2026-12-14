/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.SignedCanonicalChordEndpoints
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalHalfPlaneLineStraightening
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalDiscIsotopyIdealLimits
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalChordCoveringCrossing

/-! The unchanged original two chord lifts admit an actual boundary-fixed
straightening before the alpha sign is decided. The first chord's original
clock decreases down the full vertical axis; the second retains its original
labelled ideal endpoints and its original unique crossing. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped UpperHalfPlane OnePoint unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller.SignedCanonicalFuchsianModel
open Surfaces Surfaces.HandlePresentation Surfaces.HandleChord Hyperbolic Mobius TauCeti

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}
variable {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g} {m : MarkedRiemannSurface.{0, 0} R}

/-- The actual signed chord lifts still cross in a genuine sheet of their
same original covering, without a positive endpoint premise. -/
theorem last_chord_lifts_cross (P : SignedCanonicalFuchsianModel hg e m)
    (a b : C(ℝ, ℍ)) (h0 : a 0 = b 0)
    (hpa : ∀ t, P.model.halfPlaneCover (a t) =
      (m.marking.toHomeomorph.symm.trans e).symm
        (periodicLoop (aChord (finalHandle hg)) t))
    (hpb : ∀ t, P.model.halfPlaneCover (b t) =
      (m.marking.toHomeomorph.symm.trans e).symm
        (periodicLoop (bChord (finalHandle hg)) t)) :
    ∃ N Wp Wm : Set ℍ, IsOpen N ∧ a 0 ∈ N ∧ IsOpen Wp ∧ IsOpen Wm ∧
      IsConnected Wp ∧ IsConnected Wm ∧ Disjoint Wp Wm ∧ N \ range a = Wp ∪ Wm ∧
      (∃ ε > 0, ∀ s, 0 < s → s < ε → b s ∈ Wp) ∧
      (∃ ε > 0, ∀ s, -ε < s → s < 0 → b s ∈ Wm) := by
  let eP := m.marking.toHomeomorph.symm.trans e
  let i := finalHandle hg
  obtain ⟨E, _hEt, ha0, hE0, hae, hap, ham, hbp, hbm⟩ := exists_chord_chart_germs i
  obtain ⟨h01, h12, h23, h3⟩ := chord_angles_ordered i
  have hpa' : ∀ t, (eP ∘ P.model.halfPlaneCover) (a t) = periodicLoop (aChord i) t := by
    intro t
    change eP (P.model.halfPlaneCover (a t)) = _
    rw [hpa]
    exact eP.apply_symm_apply _
  have hpb' : ∀ t, (eP ∘ P.model.halfPlaneCover) (b t) = periodicLoop (bChord i) t := by
    intro t
    change eP (P.model.halfPlaneCover (b t)) = _
    rw [hpb]
    exact eP.apply_symm_apply _
  exact CanonicalAxisSeparation.covering_chord_crossing
    (P.model.halfPlaneCover_covering.homeomorph_comp eP) a.continuous b.continuous
    hpa' hpb' (periodicLoop_periodic (aChord i)) h0 E (1 / 2) _ _ _ _
    ha0 hE0 (by norm_num) h01 h12 h23 h3 hae hap ham hbp hbm

/-- Straighten the whole first actual chord while keeping the second's
native ideal endpoint labels. No alpha endpoint sign is assumed. -/
theorem last_chord_lifts_straightening (P : SignedCanonicalFuchsianModel hg e m)
    (a b : C(ℝ, ℍ)) (h0 : a 0 = b 0)
    (hpa : ∀ t, P.model.halfPlaneCover (a t) =
      (m.marking.toHomeomorph.symm.trans e).symm
        (periodicLoop (aChord (finalHandle hg)) t))
    (hpb : ∀ t, P.model.halfPlaneCover (b t) =
      (m.marking.toHomeomorph.symm.trans e).symm
        (periodicLoop (bChord (finalHandle hg)) t))
    (ha : ∀ t, a (t + 1) = (P.matrices (finalHandle hg, (1 : Fin 2)))⁻¹ • a t)
    (hb : ∀ t, b (t + 1) = (P.matrices (finalHandle hg, (1 : Fin 2)) *
      P.matrices (finalHandle hg, (0 : Fin 2)) *
      (P.matrices (finalHandle hg, (1 : Fin 2)))⁻¹) • b t) :
    ∃ r : ExtendedComplex, ∃ Φ : AmbientIsotopy CanonicalClosedDisc,
      ∃ hfix : ∀ s : I, ∀ u : CanonicalClosedDisc,
        ‖(u : ℂ)‖ = 1 → Φ.toContinuousMap (s, u) = u,
      let F := (canonicalDiscIsotopyToHalfPlane Φ hfix).finalHomeomorph
      IsMobiusAttractingRepellingPair (realSLMobius (P.matrices (finalHandle hg, 0)))
        (P.sign : ℂ) r ∧ r ∈ halfPlaneIdealBoundary ∧
      F (a 0) = UpperHalfPlane.I ∧
      range (F ∘ a) = {w : ℍ | w.re = 0} ∧
      StrictAnti (fun t => (F (a t)).im) ∧
      (∀ s t, F (a s) = F (b t) → s = 0 ∧ t = 0) ∧
      Tendsto (fun t => ((F (b t) : ℂ) : ExtendedComplex)) atTop
        (𝓝 ((realSLMobius (P.matrices (finalHandle hg, 1))).val (P.sign : ℂ))) ∧
      Tendsto (fun t => ((F (b t) : ℂ) : ExtendedComplex)) atBot
        (𝓝 ((realSLMobius (P.matrices (finalHandle hg, 1))).val r)) := by
  obtain ⟨hai, _hbi, hmeet⟩ := P.last_chord_lifts_injective_meet a b h0 hpa hpb ha hb
  obtain ⟨r, hr, hrboundary, hap, ham, hbp, hbm⟩ := P.last_chord_lifts_ideal_endpoints a b ha hb
  let ar : ℝ → ℍ := fun t => a (-t)
  have harc : Continuous ar := a.continuous.comp continuous_neg
  have hari : Function.Injective ar := hai.comp neg_injective
  have harm : Tendsto (fun t => ((ar t : ℂ) : ExtendedComplex)) atBot (𝓝 (0 : ℂ)) :=
    hap.comp tendsto_neg_atBot_atTop
  have harp : Tendsto (fun t => ((ar t : ℂ) : ExtendedComplex)) atTop (𝓝 ∞) :=
    ham.comp tendsto_neg_atTop_atBot
  obtain ⟨Φ, hfix, hanchor, hrange, hmono⟩ :=
    exists_canonical_halfPlane_straightening_full ar harc hari harm harp
  let F := (canonicalDiscIsotopyToHalfPlane Φ hfix).finalHomeomorph
  refine ⟨r, Φ, hfix, hr, hrboundary, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [ar, neg_zero] using hanchor
  · rw [← hrange]
    ext w
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨-t, by simp only [Function.comp_apply, ar, neg_neg]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨-t, by simp only [Function.comp_apply, ar]⟩
  · intro s t hst
    have hh := hmono (neg_lt_neg hst)
    simpa only [ar, neg_neg] using hh
  · intro s t hst
    exact hmeet s t (F.injective hst)
  · apply canonicalDiscIsotopyToHalfPlane_preserves_ideal_limit Φ hfix b
      (realSLMobius_maps_boundary _ ?_) hbp
    simp [coe_mem_halfPlaneIdealBoundary]
  · exact canonicalDiscIsotopyToHalfPlane_preserves_ideal_limit Φ hfix b
      (realSLMobius_maps_boundary _ hrboundary) hbm

end LowDimensionalTopology.Geometry.Teichmuller.SignedCanonicalFuchsianModel
