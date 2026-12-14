/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMirrorRealization
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffParametricReversal
/-! Construct actual original reversed cuffs, including arbitrary given
singular increasing clocks. Then construct all original mirror global
cuffs for any prescribed forward/reverse choice, retaining the literal
curve, simple full period and complete original trace. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

theorem OriginalClosedGeodesic.exists_actual_parametric_reverse
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X} {M : HyperbolicSurfaceModel R}
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) :
    ∃ r : OriginalClosedGeodesic M,
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) ∧
      (∀ t, r.curve t = q.curve (-t)) ∧ r.length = q.length ∧
      LiZhongQC.FreelyHomotopic r.toLoop ⟨q.toLoop.1, q.toLoop.2.symm⟩ := by
  obtain ⟨γ, κ, hγ, hκc, hκm, hproj, _hperiod⟩ := q.exists_actual_arclength_coordinate
  let δ : ℝ → ℍ := fun t => γ (-t)
  let ν : ℝ → ℝ := fun t => -κ (-t)
  have hrange : range δ = range γ := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨-t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨-t, by simp only [δ, neg_neg]⟩
  have hδ : IsHGeodesicParam δ := ⟨hγ.1.comp isometry_neg, hrange.symm ▸ hγ.2⟩
  have hνc : Continuous ν := (hκc.comp continuous_neg).neg
  have hνm : StrictMono ν := fun _ _ h => neg_lt_neg (hκm (neg_lt_neg h))
  have hp (t : ℝ) : M.halfPlaneCover (δ (ν t)) = q.curve (-t) := by
    simp only [δ, ν, neg_neg]
    exact hproj (-t)
  let r : OriginalClosedGeodesic M :=
    { curve := fun t => M.halfPlaneCover (δ (ν t))
      locallyMinimizing := M.original_locallyMinimizingArc_projected_monotone_geodesic hδ hνc hνm
      periodic := by
        intro t
        change M.halfPlaneCover (δ (ν (t + 1))) = M.halfPlaneCover (δ (ν t))
        rw [hp, hp]
        exact (q.periodic (-(t + 1))).symm.trans (congrArg q.curve (by ring)) }
  have hr : ∀ t, r.curve t = q.curve (-t) := hp
  have hsimple : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro s t hst
    have he : (-s : AddCircle (1 : ℝ)) = (-t : AddCircle (1 : ℝ)) := by
      apply hq
      change q.curve (-s) = q.curve (-t)
      rw [← hr s, ← hr t]
      exact hst
    have hn : -(s : AddCircle (1 : ℝ)) = -(t : AddCircle (1 : ℝ)) := by
      simpa only [AddCircle.coe_neg] using he
    exact neg_injective hn
  refine ⟨r, hsimple, hr,
    (originalCuffTwistPhase_of_parametric_reversal q r hq hsimple hr).1, ?_⟩
  apply LiZhongQC.s30b_fh_of_eq
  intro t
  change r.curve (t : ℝ) = q.curve (1 - t)
  rw [hr]
  exact (q.periodic (-(t : ℝ))).symm.trans (congrArg q.curve (by ring))

end LowDimensionalTopology.Geometry.Surfaces
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

theorem OriginalFNRealization.exists_actual_mirror_cuffs
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc)
    (N : HyperbolicSurfaceModel
      (GeneralQC.originalMirrorNative R.toSourceClosedRS).toRiemannSurface)
    (reverse : Fin (3 * g - 3) → Bool) :
    ∃ (ι : ℍ ≃ᵢ ℍ) (target : Fin (3 * g - 3) → OriginalClosedGeodesic N),
      (∀ u, N.halfPlaneCover (ι u) = M.halfPlaneCover u) ∧
      (∀ j, Function.Injective ((target j).periodic.lift : AddCircle (1 : ℝ) → X)) ∧
      (∀ j t, (target j).curve t = if reverse j then (D.cuff j).curve (-t) else (D.cuff j).curve t) ∧
      ∀ j, range (target j).curve = range (D.cuff j).curve := by
  have hs (j : Fin (3 * g - 3)) : ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧
      (∀ t, q.curve t = if reverse j then (D.cuff j).curve (-t) else (D.cuff j).curve t) ∧
      range q.curve = range (D.cuff j).curve := by
    cases hj : reverse j
    · exact ⟨D.cuff j, D.simple j, fun _ => rfl, rfl⟩
    · obtain ⟨q, hq, hp, _hlen, _hfree⟩ :=
        (D.cuff j).exists_actual_parametric_reverse (D.simple j)
      refine ⟨q, hq, hp, ?_⟩
      ext x
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨-t, (hp t).symm⟩
      · rintro ⟨t, rfl⟩
        exact ⟨-t, by rw [hp, neg_neg]⟩
  choose q hqs hqp hqt using hs
  obtain ⟨ι, hι⟩ := GeneralQC.originalMirror_exists_covering_isometry R M N
  have hc (j : Fin (3 * g - 3)) : ∃ r : OriginalClosedGeodesic N,
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) ∧
      (∀ t, r.curve t = if reverse j then (D.cuff j).curve (-t) else (D.cuff j).curve t) ∧
      range r.curve = range (D.cuff j).curve := by
    obtain ⟨r, hr, hp, ht, _hl⟩ :=
      (q j).exists_simple_image_of_covering_isometry (hqs j) (Homeomorph.refl X) ι hι
    refine ⟨r, hr, ?_, ?_⟩
    · intro t
      exact (hp t).trans (hqp j t)
    · have ht' : range r.curve = range (q j).curve := by simpa using ht
      exact ht'.trans (hqt j)
  choose target hts htp htt using hc
  exact ⟨ι, target, hι, hts, htp, htt⟩

end LowDimensionalTopology.Geometry.Teichmuller
