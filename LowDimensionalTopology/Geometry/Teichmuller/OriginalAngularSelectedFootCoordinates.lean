/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularBookPantsIsometry
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularSignedFootClocks

/-! The actual target selected feet, transported through the same whole
completed source corrections, are the raw marking images of actual
half-corrected points on the original GLOBAL cuff. Own-frame foot lifts
are chosen from the true complete cuff images. The original full BV phase
then gives the exact signed angular parameter. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => SL(2, ℝ)

/-- Both actual selected feet use their own source copies but the SAME
whole-piece H for equal piece labels. Their global normalized coordinates
are constructed from the original complete cuff images. -/
theorem OriginalFNRealization.exists_book_selected_foot_coordinates
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) (Q : Deck) (s : ℝ) (hs : 0 < s) (t : ℝ) (left : Fin 2)
    (S : Fin 2 → Deck)
    (H : ∀ a, closure (D.pants a).kernel ≃ₜ closure (D.pants a).kernel)
    (hproject : ∀ c z, (D.pants (inc.copy (j, c)).1).projection
      (LiZhongQC.adjustProjection (D.pants (inc.copy (j, c)).1).model.halfPlaneCover (Q * S c) z) =
        LiZhongQC.adjustProjection M.halfPlaneCover Q z)
    (haxis : ∀ c, range ((D.pants (inc.copy (j, c)).1).cuff (inc.copy (j, c)).2).curve =
      LiZhongQC.adjustProjection (D.pants (inc.copy (j, c)).1).model.halfPlaneCover (Q * S c) ''
        (HalfPlaneLine.vertical 0).carrier)
    (hH : ∀ c, ∀ (z : hCanonicalRegion (hLogDilationSL s)) (hz :
      LiZhongQC.adjustProjection (D.pants (inc.copy (j, c)).1).model.halfPlaneCover (Q * S c) z ∈
        closure (D.pants (inc.copy (j, c)).1).kernel),
      (H (inc.copy (j, c)).1 ⟨LiZhongQC.adjustProjection
        (D.pants (inc.copy (j, c)).1).model.halfPlaneCover (Q * S c) z, hz⟩).val =
        LiZhongQC.adjustProjection (D.pants (inc.copy (j, c)).1).model.halfPlaneCover (Q * S c)
          (bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t left c z))
    (m : X ≃ₜ Y) (d : Fin 2 → Y)
    (hselected : ∀ c, d c = m ((D.pants (inc.copy (j, c)).1).projection
      (H (inc.copy (j, c)).1
        ⟨(D.seam (j, c)).curve 0, D.seam_closed (j, c) (mem_range_self 0)⟩).val)) :
    ∃ v : Fin 2 → ℍ,
      (∀ c, (v c).re = 0) ∧
      (∀ c, LiZhongQC.adjustProjection M.halfPlaneCover Q (v c) = (D.foot (j, c)).val) ∧
      ∀ c, d c = m (LiZhongQC.adjustProjection M.halfPlaneCover Q
        (bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t left c (v c))) := by
  have hex (c : Fin 2) : ∃ v : ℍ, v ∈ (HalfPlaneLine.vertical 0).carrier ∧
      LiZhongQC.adjustProjection (D.pants (inc.copy (j, c)).1).model.halfPlaneCover
        (Q * S c) v = (D.seam (j, c)).curve 0 := by
    have hm := D.seam_start (j, c)
    rw [haxis c] at hm
    exact hm
  choose v hvaxis hvpoint using hex
  refine ⟨v, hvaxis, ?_, ?_⟩
  · intro c
    exact (hproject c (v c)).symm.trans
      (congrArg (D.pants (inc.copy (j, c)).1).projection (hvpoint c))
  · intro c
    have hz : v c ∈ hCanonicalRegion (hLogDilationSL s) := by
      rw [hCanonicalRegion_logDilation]
      change |Real.sinh s * (v c).re| < (v c).im
      rw [show (v c).re = 0 from hvaxis c, mul_zero, abs_zero]
      exact (v c).im_pos
    have hcl : LiZhongQC.adjustProjection (D.pants (inc.copy (j, c)).1).model.halfPlaneCover
        (Q * S c) (v c) ∈ closure (D.pants (inc.copy (j, c)).1).kernel :=
      (hvpoint c).symm ▸ D.seam_closed (j, c) (mem_range_self 0)
    have hsub : (⟨(D.seam (j, c)).curve 0,
        D.seam_closed (j, c) (mem_range_self 0)⟩ : closure (D.pants (inc.copy (j, c)).1).kernel) =
        ⟨LiZhongQC.adjustProjection (D.pants (inc.copy (j, c)).1).model.halfPlaneCover
          (Q * S c) (v c), hcl⟩ := Subtype.ext (hvpoint c).symm
    rw [hselected c, hsub, hH c ⟨v c, hz⟩ hcl, hproject c]

/-- The actual target selected feet are raw marking images of two real
points on the unchanged original GLOBAL cuff. Their complete source BV
phase is exactly the original signed angular increment, with period L. -/
theorem OriginalFNRealization.exists_book_corrected_source_phase_points
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hA : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (t : ℝ) (left : Fin 2) (S : Fin 2 → Deck)
    (H : ∀ a, closure (D.pants a).kernel ≃ₜ closure (D.pants a).kernel)
    (hproject : ∀ c z, (D.pants (inc.copy (j, c)).1).projection
      (LiZhongQC.adjustProjection (D.pants (inc.copy (j, c)).1).model.halfPlaneCover (Q * S c) z) =
        LiZhongQC.adjustProjection M.halfPlaneCover Q z)
    (haxis : ∀ c, range ((D.pants (inc.copy (j, c)).1).cuff (inc.copy (j, c)).2).curve =
      LiZhongQC.adjustProjection (D.pants (inc.copy (j, c)).1).model.halfPlaneCover (Q * S c) ''
        (HalfPlaneLine.vertical 0).carrier)
    (hH : ∀ c, ∀ (z : hCanonicalRegion (hLogDilationSL s)) (hz :
      LiZhongQC.adjustProjection (D.pants (inc.copy (j, c)).1).model.halfPlaneCover (Q * S c) z ∈
        closure (D.pants (inc.copy (j, c)).1).kernel),
      (H (inc.copy (j, c)).1 ⟨LiZhongQC.adjustProjection
        (D.pants (inc.copy (j, c)).1).model.halfPlaneCover (Q * S c) z, hz⟩).val =
        LiZhongQC.adjustProjection (D.pants (inc.copy (j, c)).1).model.halfPlaneCover (Q * S c)
          (bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t left c z))
    (m : X ≃ₜ Y) (d : Fin 2 → Y)
    (hselected : ∀ c, d c = m ((D.pants (inc.copy (j, c)).1).projection
      (H (inc.copy (j, c)).1
        ⟨(D.seam (j, c)).curve 0, D.seam_closed (j, c) (mem_range_self 0)⟩).val)) :
    ∃ c' : Fin 2 → range (D.cuff j).curve,
      (∀ c, d c = m (c' c).val) ∧
      originalCuffTwistPhase (D.cuff j) (D.simple j) (c' 0) (c' 1) =
        D.phase j * Circle.exp ((if left = 0 then 1 else -1) *
          (2 * Real.pi / (D.cuff j).length.toReal) * t) := by
  obtain ⟨v, hvaxis, hvpoint, hd⟩ :=
    OriginalFNRealization.exists_book_selected_foot_coordinates D j Q s hs t left S H
      hproject haxis hH m d hselected
  obtain ⟨c', hc', hphase⟩ := originalCuff_exists_half_corrected_feet_phase (D.cuff j) (D.simple j)
    hp A Q s hs hA hcov hQA left (fun c => D.foot (j, c)) v hvpoint hvaxis t
  refine ⟨c', ?_, hphase⟩
  intro c
  exact (hd c).trans (congrArg m (hc' c).symm)

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
