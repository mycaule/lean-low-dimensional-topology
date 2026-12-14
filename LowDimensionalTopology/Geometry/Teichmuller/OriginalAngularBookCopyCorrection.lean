/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularAmbientPantsCorrection

/-! Match the actual inward half correction to the original book-left
copy. A genuine lift of the same selected seam identifies the automatic
intrinsic side with the already proved universal negative-germ predicate.
No preferred seam, frame, smoothness or side witness is added. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian Mobius
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- A real own-frame side is exactly the physical side of this SAME
original incidence copy, measured by its unchanged selected seam. -/
theorem intrinsic_side_iff_book_left
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) (c left : Fin 2) (hleft : OriginalFNCopyLeftGerm D j left)
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (S : Deck)
    (hproject : ∀ z, (D.pants (inc.copy (j, c)).1).projection
      (LiZhongQC.adjustProjection (D.pants (inc.copy (j, c)).1).model.halfPlaneCover (Q * S) z) =
        LiZhongQC.adjustProjection M.halfPlaneCover Q z)
    (haxis : range ((D.pants (inc.copy (j, c)).1).cuff (inc.copy (j, c)).2).curve =
      LiZhongQC.adjustProjection (D.pants (inc.copy (j, c)).1).model.halfPlaneCover (Q * S) ''
        (HalfPlaneLine.vertical 0).carrier)
    (side : Fin 2)
    (hside : ∀ z, LiZhongQC.adjustProjection (D.pants (inc.copy (j, c)).1).model.halfPlaneCover
      (Q * S) z ∈ (D.pants (inc.copy (j, c)).1).kernel →
        if side = 0 then z.re < 0 else 0 < z.re) :
    side = 0 ↔ c = left := by
  let := R.toRiemannAtlas.toChartedSpace
  let P := D.pants (inc.copy (j, c)).1
  let := P.riemannSurface.toRiemannAtlas.toChartedSpace
  let pOwn := LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S)
  obtain ⟨z, hz, hpz⟩ := haxis.le (D.seam_start (j, c))
  obtain ⟨ΓOwn, _hΓOwn, hpOwn⟩ := P.model.exists_halfPlaneCover_uniformization
  have hcover := (LiZhongQC.adjustProjection_isUniformization hpOwn (Q * S)).1
  let v := hcover.liftPath (D.seam (j, c)).curve z hpz.symm
  have hvOwn (u : I) : pOwn (v u) = (D.seam (j, c)).curve u :=
    congrFun (hcover.liftPath_lifts (D.seam (j, c)).curve z hpz.symm) u
  have hv0 : (v 0).re = 0 := (hcover.liftPath_zero (D.seam (j, c)).curve z hpz.symm) ▸ hz
  have hv (u : I) : LiZhongQC.adjustProjection M.halfPlaneCover Q (v u) =
      P.projection ((D.seam (j, c)).curve u) := by
    rw [← hproject]
    change P.projection (pOwn (v u)) = _
    exact congrArg P.projection (hvOwn u)
  let τ : I := ⟨1 / 2, by norm_num⟩
  have hτ : τ ∈ Ioo (0 : I) 1 := by
    change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
    constructor <;> norm_num
  have hin : pOwn (v τ) ∈ P.kernel := (hvOwn τ).symm ▸ D.seam_interior (j, c) τ hτ
  have hneg : (v τ).re < 0 ↔ c = left :=
    (D.normalized_seam_lift_negative_germ_iff j hp A Q s hs hAΓ hcov hQA c v hv τ hτ).symm.trans
      (hleft Γ hp A Q s hs hAΓ hcov hQA c v hv hv0)
  have hsign : side = 0 ↔ (v τ).re < 0 := by
    have hm := hside (v τ) hin
    by_cases h : side = 0
    · exact iff_of_true h (by simpa only [h, ite_true] using hm)
    · have hp' : 0 < (v τ).re := by simpa only [h, ite_false] using hm
      exact iff_of_false h (not_lt_of_ge hp'.le)
  exact hsign.trans hneg

set_option backward.isDefEq.respectTransparency false in
/-- For every original incidence copy, construct the whole completed
source correction with the ORIGINAL book-left assignment and the GIVEN
ambient raw angular frame. All other intrinsic cuffs are fixed pointwise. -/
theorem OriginalFNRealization.exists_book_copy_angular_pants_corrections
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    ∃ left : Fin 2, OriginalFNCopyLeftGerm D j left ∧ ∀ c : Fin 2,
      let P := D.pants (inc.copy (j, c)).1
      let i := (inc.copy (j, c)).2
      ∃ S : Deck,
        (∀ z, P.projection (LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S) z) =
          LiZhongQC.adjustProjection M.halfPlaneCover Q z) ∧
        range (P.cuff i).curve = LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S) ''
          (HalfPlaneLine.vertical 0).carrier ∧
        ∀ t : ℝ, let pOwn := LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S)
          ∃ H : closure P.kernel ≃ₜ closure P.kernel,
            (∀ (z : hCanonicalRegion (hLogDilationSL s)) (hz : pOwn z ∈ closure P.kernel),
              (H ⟨pOwn z, hz⟩).val = pOwn
                (bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t left c z)) ∧
            (∀ y, y.val ∉ pOwn '' closedCanonicalSlopeBand s → H y = y) ∧
            (∀ y, (H y).val ∈ P.kernel ↔ y.val ∈ P.kernel) ∧
            ∀ k : Fin 3, k ≠ i → ∀ y : closure P.kernel,
              y.val ∈ range (P.cuff k).curve → H y = y := by
  obtain ⟨left, hleft, _hunique⟩ := D.existsUnique_copyLeftGerm j
  refine ⟨left, hleft, fun c => ?_⟩
  let P := D.pants (inc.copy (j, c)).1
  let i := (inc.copy (j, c)).2
  have hq := D.simple j
  have hcovP : LiZhongQC.Covers M.halfPlaneCover A
      (D.cuff (inc.copy.symm ((inc.copy (j, c)).1, i)).1).toLoop := by
    simpa only [i, Prod.eta, Equiv.symm_apply_apply] using hcov
  have hqP : Function.Injective
      ((D.cuff (inc.copy.symm ((inc.copy (j, c)).1, i)).1).periodic.lift : AddCircle (1 : ℝ) → X) := by
    have hi : (inc.copy.symm ((inc.copy (j, c)).1, i)).1 = j := by
      simp only [i, Prod.eta, Equiv.symm_apply_apply]
    rw [hi]
    exact hq
  obtain ⟨S, _hS, hproject, haxis, hfamily⟩ :=
    OriginalFNIntrinsicPants.exists_ambient_completed_angular_pants_corrections
      P i hqP hp A Q s hs hAΓ hcovP hQA
  refine ⟨S, hproject, haxis, fun t => ?_⟩
  obtain ⟨side, H, hside, hcollar, hoff, hopen, hother⟩ := hfamily t
  have hsideiff := intrinsic_side_iff_book_left D j c left hleft hp A Q s hs hAΓ hcov hQA
    S hproject haxis side hside
  have hbook (z : ℍ) : bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t 0 side z =
      bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t left c z := by
    classical
    by_cases h : side = 0
    · simp only [bookAngularHalfCollarCorrection, ite_eq_left h, ite_eq_left (hsideiff.mp h)]
    · have hc : c ≠ left := fun he => h (hsideiff.mpr he)
      simp only [bookAngularHalfCollarCorrection, ite_eq_right h, ite_eq_right hc]
  refine ⟨H, ?_, hoff, hopen, hother⟩
  intro z hz
  exact (hcollar z hz).trans (congrArg _ (hbook z))

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
