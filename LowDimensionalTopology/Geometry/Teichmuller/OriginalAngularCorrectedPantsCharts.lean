/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularBookCopyCorrection
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularRawChartMaps

/-! Couple each genuine completed source correction to the actual raw
angular target charts. On the whole collar its original native parameter
differs from the raw collar chart by a literal positive SL dilation;
outside the actual compact support it is the raw exterior chart. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)

/-- The actual SL overlap from the source pants parameter to the single
raw collar parameter, including the original full negative left shift. -/
def angularBookChartTransition (t : ℝ) (left c : Fin 2) : Deck :=
  if c = left then verticalDilationSL (Real.exp (-t)) (Real.exp_pos _) else 1

set_option backward.isDefEq.respectTransparency false in
/-- This transition is the literal source correction formula everywhere. -/
theorem bookAngularHalfCorrection_eq_raw_parameter
    (θ : Width) (t : ℝ) (left c : Fin 2) (z : ℍ) :
    bookAngularHalfCollarCorrection θ t left c z =
      elementaryMap θ (-t) (angularBookChartTransition t left c • z) := by
  classical
  by_cases h : c = left
  · simp only [bookAngularHalfCollarCorrection, angularBookChartTransition, ite_eq_left h]
    rfl
  · simp only [bookAngularHalfCollarCorrection, angularBookChartTransition, ite_eq_right h, one_smul]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The SAME whole completed pants correction agrees on every canonical
collar point with the actual raw target chart, after the actual SL shift. -/
theorem completed_pants_correction_raw_collar_square
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}
    (P : OriginalFNIntrinsicPants M C global) (Q S : Deck) (s : ℝ) (hs : 0 < s)
    (hproject : ∀ z, P.projection (LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S) z) =
      LiZhongQC.adjustProjection M.halfPlaneCover Q z)
    (t : ℝ) (left c : Fin 2) (H : closure P.kernel ≃ₜ closure P.kernel)
    (hH : ∀ (z : hCanonicalRegion (hLogDilationSL s))
      (hz : LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S) z ∈ closure P.kernel),
      (H ⟨LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S) z, hz⟩).val =
        LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S)
          (bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t left c z))
    (m : X ≃ₜ Y) (z : hCanonicalRegion (hLogDilationSL s))
    (hz : LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S) z ∈ closure P.kernel) :
    m (P.projection (H ⟨LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S) z, hz⟩).val) =
      angularRawChartMap (LiZhongQC.adjustProjection M.halfPlaneCover Q) m
        (canonicalBandWidth s hs) t 1 (angularBookChartTransition t left c • z) := by
  rw [hH, hproject, bookAngularHalfCorrection_eq_raw_parameter]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Outside the actual global compact support, the same source correction
is exactly the actual raw exterior chart, with its literal native point. -/
theorem completed_pants_correction_raw_exterior_square
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}
    (P : OriginalFNIntrinsicPants M C global) (Q S : Deck) (s : ℝ) (hs : 0 < s)
    (hproject : ∀ z, P.projection (LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S) z) =
      LiZhongQC.adjustProjection M.halfPlaneCover Q z)
    (t : ℝ) (H : closure P.kernel ≃ₜ closure P.kernel)
    (hoff : ∀ y, y.val ∉ LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S) ''
      closedCanonicalSlopeBand s → H y = y)
    (m : X ≃ₜ Y) (z : ℍ)
    (hz : LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S) z ∈ closure P.kernel)
    (hglobal : LiZhongQC.adjustProjection M.halfPlaneCover Q z ∉
      LiZhongQC.adjustProjection M.halfPlaneCover Q '' closedCanonicalSlopeBand s) :
    m (P.projection (H ⟨LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S) z, hz⟩).val) =
      angularRawChartMap (LiZhongQC.adjustProjection M.halfPlaneCover Q) m
        (canonicalBandWidth s hs) t 0 z := by
  have hnot : LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S) z ∉
      LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S) '' closedCanonicalSlopeBand s := by
    rintro ⟨w, hw, hwe⟩
    exact hglobal ⟨w, hw, (hproject w).symm.trans ((congrArg P.projection hwe).trans (hproject z))⟩
  rw [hoff _ hnot, hproject]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Produce the actual source corrections together with their genuine
raw target chart squares. No target chart identity is an added premise. -/
theorem OriginalFNRealization.exists_book_corrected_pants_raw_charts
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : ClosedRiemannSurface X}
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
      ∃ S : Deck, ∀ t : ℝ, ∃ H : closure P.kernel ≃ₜ closure P.kernel,
        (∀ y, (H y).val ∈ P.kernel ↔ y.val ∈ P.kernel) ∧
        (∀ (m : X ≃ₜ Y) (z : hCanonicalRegion (hLogDilationSL s))
          (hz : LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S) z ∈ closure P.kernel),
          m (P.projection (H ⟨LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S) z, hz⟩).val) =
            angularRawChartMap (LiZhongQC.adjustProjection M.halfPlaneCover Q) m
              (canonicalBandWidth s hs) t 1 (angularBookChartTransition t left c • z)) ∧
        ∀ (m : X ≃ₜ Y) (z : ℍ)
          (hz : LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S) z ∈ closure P.kernel),
          LiZhongQC.adjustProjection M.halfPlaneCover Q z ∉
            LiZhongQC.adjustProjection M.halfPlaneCover Q '' closedCanonicalSlopeBand s →
          m (P.projection (H ⟨LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S) z, hz⟩).val) =
            angularRawChartMap (LiZhongQC.adjustProjection M.halfPlaneCover Q) m
              (canonicalBandWidth s hs) t 0 z := by
  obtain ⟨left, hleft, hfamily⟩ :=
    OriginalFNRealization.exists_book_copy_angular_pants_corrections D j hp A Q s hs hAΓ hcov hQA
  refine ⟨left, hleft, fun c => ?_⟩
  obtain ⟨S, hproject, _haxis, hfamily⟩ := hfamily c
  refine ⟨S, fun t => ?_⟩
  obtain ⟨H, hH, hoff, hopen, _hother⟩ := hfamily t
  refine ⟨H, hopen, ?_, ?_⟩
  · intro m z hz
    exact completed_pants_correction_raw_collar_square _ Q S s hs hproject t left c H hH m z hz
  · intro m z hz hglobal
    exact completed_pants_correction_raw_exterior_square _ Q S s hs hproject t H hoff m z hz hglobal

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
