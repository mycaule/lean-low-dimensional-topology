/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularActivePieceCoverage

/-! The single correction on every completed source pants retains the
original book-left assignment for every active incidence label. Its actual
target raw chart squares hold simultaneously, also for self-glued cuffs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- The actual physical side of any active local label agrees with its
literal original incidence copy, in the given full ambient frame. -/
theorem active_intrinsic_side_iff_book_left
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) (left : Fin 2) (hleft : OriginalFNCopyLeftGerm D j left)
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (a : Fin (2 * g - 2)) (i : Fin 3) (hi : (inc.copy.symm (a, i)).1 = j)
    (S : Deck)
    (hproject : ∀ z, (D.pants a).projection
      (LiZhongQC.adjustProjection (D.pants a).model.halfPlaneCover (Q * S) z) =
        LiZhongQC.adjustProjection M.halfPlaneCover Q z)
    (haxis : range ((D.pants a).cuff i).curve =
      LiZhongQC.adjustProjection (D.pants a).model.halfPlaneCover (Q * S) ''
        (HalfPlaneLine.vertical 0).carrier)
    (side : Fin 2)
    (hside : ∀ z, LiZhongQC.adjustProjection (D.pants a).model.halfPlaneCover (Q * S) z ∈
      (D.pants a).kernel → if side = 0 then z.re < 0 else 0 < z.re) :
    side = 0 ↔ (inc.copy.symm (a, i)).2 = left := by
  let c := (inc.copy.symm (a, i)).2
  have he : inc.copy (j, c) = (a, i) := by
    have he' : (j, c) = inc.copy.symm (a, i) := Prod.ext hi.symm rfl
    rw [he', Equiv.apply_symm_apply]
  clear_value c
  have ha : (inc.copy (j, c)).1 = a := congrArg Prod.fst he
  have hi' : (inc.copy (j, c)).2 = i := congrArg Prod.snd he
  subst a
  subst i
  simpa only [Prod.eta, Equiv.symm_apply_apply] using
    intrinsic_side_iff_book_left D j c left hleft hp A Q s hs hAΓ hcov hQA S hproject haxis side hside

set_option backward.isDefEq.respectTransparency false in
/-- Produce one genuine correction on each whole completed source piece,
with all original labels and both actual raw chart squares. The same map
handles every active cuff, including both copies of a self-glued cuff. -/
theorem OriginalFNRealization.exists_whole_piece_book_raw_charts
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    ∃ left : Fin 2, OriginalFNCopyLeftGerm D j left ∧ ∀ a : Fin (2 * g - 2),
      let P := D.pants a
      let active := fun i : Fin 3 => (inc.copy.symm (a, i)).1 = j
      ∃ S : Fin 3 → Deck,
        (∀ i, active i → ∀ z, P.projection
          (LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S i) z) =
            LiZhongQC.adjustProjection M.halfPlaneCover Q z) ∧
        (∀ i, active i → LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S i) ''
          hCanonicalRegion (hLogDilationSL s) =
            (P.cuff i).tubularNeighborhood (collarHalfWidth (P.cuff i).length.toReal)) ∧
        ∀ t : ℝ, ∃ H : closure P.kernel ≃ₜ closure P.kernel,
          (∀ y, (H y).val ∈ P.kernel ↔ y.val ∈ P.kernel) ∧
          (∀ i, active i → ∀ (z : hCanonicalRegion (hLogDilationSL s)) (hz :
            LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S i) z ∈ closure P.kernel),
            (H ⟨LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S i) z, hz⟩).val =
              LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S i)
                (bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t left
                  (inc.copy.symm (a, i)).2 z)) ∧
          (∀ (m : X ≃ₜ Y) i, active i → ∀ (z : hCanonicalRegion (hLogDilationSL s)) (hz :
            LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S i) z ∈ closure P.kernel),
            m (P.projection (H ⟨LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S i) z, hz⟩).val) =
              angularRawChartMap (LiZhongQC.adjustProjection M.halfPlaneCover Q) m
                (canonicalBandWidth s hs) t 1
                  (angularBookChartTransition t left (inc.copy.symm (a, i)).2 • z)) ∧
          ∀ (m : X ≃ₜ Y) y, P.projection y.val ∉
            LiZhongQC.adjustProjection M.halfPlaneCover Q '' closedCanonicalSlopeBand s →
            m (P.projection (H y).val) = m (P.projection y.val) := by
  obtain ⟨left, hleft, _hunique⟩ := D.existsUnique_copyLeftGerm j
  refine ⟨left, hleft, fun a => ?_⟩
  obtain ⟨S, hproject, haxis, hU, hfamily⟩ :=
    OriginalFNRealization.exists_actual_piece_corrections D j hp A Q s hs hAΓ hcov hQA a
  refine ⟨S, hproject, hU, fun t => ?_⟩
  obtain ⟨side, H, hside, hcollar, hoff, hopen⟩ := hfamily t
  have hbook (i : Fin 3) (hi : (inc.copy.symm (a, i)).1 = j) (z : ℍ) :
      bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t 0 (side i) z =
        bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t left (inc.copy.symm (a, i)).2 z := by
    have he := active_intrinsic_side_iff_book_left D j left hleft hp A Q s hs hAΓ hcov hQA
      a i hi (S i) (hproject i hi) (haxis i hi) (side i) (hside i hi)
    by_cases h : side i = 0
    · simp only [bookAngularHalfCollarCorrection, ite_eq_left h, ite_eq_left (he.mp h)]
    · have hc : (inc.copy.symm (a, i)).2 ≠ left := fun hc => h (he.mpr hc)
      simp only [bookAngularHalfCollarCorrection, ite_eq_right h, ite_eq_right hc]
  have hH (i : Fin 3) (hi : (inc.copy.symm (a, i)).1 = j)
      (z : hCanonicalRegion (hLogDilationSL s))
      (hz : LiZhongQC.adjustProjection (D.pants a).model.halfPlaneCover (Q * S i) z ∈
        closure (D.pants a).kernel) :=
    (hcollar i hi z hz).trans (congrArg _ (hbook i hi z))
  refine ⟨H, hopen, hH, ?_, ?_⟩
  · intro m i hi z hz
    exact completed_pants_correction_raw_collar_square (D.pants a) Q (S i) s hs
      (hproject i hi) t left (inc.copy.symm (a, i)).2 H (hH i hi) m z hz
  · intro m y hy
    rw [hoff y hy]

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
