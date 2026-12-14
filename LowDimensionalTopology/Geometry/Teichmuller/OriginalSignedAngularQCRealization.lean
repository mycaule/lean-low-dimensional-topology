/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

Uses the existing credited Wu Xiaobin LiZhongQC realization APIs,
Apache-2.0; see THIRD_PARTY_NOTICES.md.
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalSignedAngularCuffSupport
public import LowDimensionalTopology.Geometry.Teichmuller.AngularTwistCanonicalCoefficientCurve
public import LowDimensionalTopology.Geometry.Teichmuller.AngularTwistCoefficientGammaCompatibility
public import LowDimensionalTopology.Geometry.Teichmuller.GeneralQCCoefficientRealization
public import LowDimensionalTopology.Geometry.Teichmuller.GeneralQCClosedCompatibility
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNBookLeftCopyTransport

/-! Actual QC markings with the literal angular coefficient exist for
every real parameter and every prescribed original full-cuff frame.
Their normalized lifts and target uniformizations are retained. The actual
negative-real source seam belongs to the unique book-left intrinsic copy.
No identification with an inverse-FN curve is assumed or claimed here. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian GeneralQC
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)

/-- Every actual one-support compatible angular family has actual closed
QC-marked targets, with the same literal coefficients and canonical lifts.
No target marking or final marked-class identity is an input. -/
theorem exists_actual_angular_marked_family
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    (θ : Width) (s : ℝ) [Countable Γ]
    (hsep : ∀ ζ : ℂ,
      ∀ u v : Quotient (QuotientGroup.rightRel (projectiveDilationSubgroup Γ s)),
        rightCosetInfinitesimalZeroExtension θ Γ s u ζ ≠ 0 →
          rightCosetInfinitesimalZeroExtension θ Γ s v ζ ≠ 0 → u = v) :
    let := R.toRiemannAtlas.toChartedSpace
    ∃ (m : ℝ → LiZhongQC.MarkedRS X) (F : ℝ → (ℍ ≃ₜ ℍ)),
      ∀ t : ℝ,
        (∀ z : ℍ, (F t z : ℂ) = LiZhongQC.s27u_fSym (rightCosetCoefficientSum θ Γ s t) z) ∧
        LiZhongQC.IsUniformization (LiZhongQC.s27u_conjGroup Γ (F t))
          (LiZhongQC.s27u_proj p (m t).marking (F t)) ∧
        LiZhongQC.IsNormalizedLift p (LiZhongQC.s27u_proj p (m t).marking (F t))
          (m t).marking (F t) (OnePoint.map (LiZhongQC.s27u_fSym (rightCosetCoefficientSum θ Γ s t))) ∧
        LiZhongQC.s27u_liftCoeff p (m t).marking =ᵐ[volume.restrict LiZhongQC.upperHalf]
          rightCosetCoefficientSum θ Γ s t := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨_v, μ, _ε, _hv, _hvnorm, hμ, _hdecomp, _hε, _hzero, _hvar, _hderiv⟩ :=
    exists_rightCosetCoefficientSum_canonical_variation θ Γ s hsep
  have hraw (t : ℝ) : LiZhongQC.IsBeltramiCoeff (rightCosetCoefficientSum θ Γ s t)
      LiZhongQC.upperHalf ‖(μ t).val‖ := by
    have hp := (planar_isBeltramiCoeff_congr_ae (hμ t)).mp
      (MeasurableBeltramiSpace.isBeltramiCoeff (μ t).val)
    have hm : AEStronglyMeasurable (rightCosetCoefficientSum θ Γ s t) volume := by
      simpa only [Measure.restrict_univ] using hp.1
    have hb : ∀ᵐ z ∂volume, ‖rightCosetCoefficientSum θ Γ s t z‖ ≤ ‖(μ t).val‖ := by
      simpa only [Measure.restrict_univ] using hp.2
    exact ⟨hm.restrict, ae_restrict_of_ae hb⟩
  choose m F hF hU _hΓ _hfree hN _hK hAE using fun t : ℝ =>
    exists_marked_of_compatible_coefficient (Surface.ofRiemannSurface R.toRiemannSurface) hp
      (norm_nonneg (μ t).val) (MeasurableBeltramiBall.norm_lt_one (μ t)) (hraw t)
      (isGammaCompatible_rightCosetCoefficientSum θ Γ s t)
  exact ⟨fun t => toClosedMarked R (m t), F, fun t => ⟨hF t, hU t, hN t, hAE t⟩⟩

/-- For every prescribed original positive full-cuff frame, construct the
actual negative-real seam germ and an actual QC family realizing the raw
angular coefficient at every real parameter. All choices retain that frame.
Only the separate inverse-FN marked-class identification remains outside
this theorem. -/
theorem OriginalFNRealization.exists_left_seam_actual_angular_markings
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (j : Fin (3 * g - 3)) (A Q : Deck) (s : ℝ) (hs : 0 < s) (hA : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    let := R.toRiemannAtlas.toChartedSpace
    let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
    let ΓQ := Γ.map (MulAut.conj Q).toMonoidHom
    let θ := canonicalBandWidth s hs
    ∃ (b : Fin 2) (v : C(I, ℍ)),
      OriginalFNCopyLeftGerm D j b ∧
      (∀ u : I, pQ (v u) =
        (D.pants (inc.copy (j, b)).1).projection ((D.seam (j, b)).curve u)) ∧
      (v 0).re = 0 ∧
      (∃ δ : ℝ, 0 < δ ∧
        ∀ u : I, 0 < (u : ℝ) → (u : ℝ) < δ → (v u).re < 0) ∧
      ∃ (m : ℝ → LiZhongQC.MarkedRS X) (F : ℝ → (ℍ ≃ₜ ℍ)),
        ∀ t : ℝ,
          (∀ z : ℍ, (F t z : ℂ) = LiZhongQC.s27u_fSym (rightCosetCoefficientSum θ ΓQ s t) z) ∧
          LiZhongQC.IsUniformization (LiZhongQC.s27u_conjGroup ΓQ (F t))
            (LiZhongQC.s27u_proj pQ (m t).marking (F t)) ∧
          LiZhongQC.IsNormalizedLift pQ (LiZhongQC.s27u_proj pQ (m t).marking (F t))
            (m t).marking (F t)
            (OnePoint.map (LiZhongQC.s27u_fSym (rightCosetCoefficientSum θ ΓQ s t))) ∧
          LiZhongQC.s27u_liftCoeff pQ (m t).marking =ᵐ[volume.restrict LiZhongQC.upperHalf]
            rightCosetCoefficientSum θ ΓQ s t := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  let ΓQ := Γ.map (MulAut.conj Q).toMonoidHom
  have hcount : (ΓQ : Set Deck).Countable := by
    rw [Subgroup.coe_map]
    exact (LiZhongQC.h36p_countable (LiZhongQC.utm_x2_isFuchsian hp)).image _
  let : Countable ΓQ := hcount.to_subtype
  obtain ⟨b, hb, _huniq⟩ := D.existsUnique_copyLeftGerm j
  obtain ⟨v, hv, hv₀⟩ := D.exists_seam_lift_in_positive_cuff_frame j hp A Q s hs hA hcov hQA b
  have hneg := (hb Γ hp A Q s hs hA hcov hQA b v hv hv₀).mpr rfl
  have hpQ : LiZhongQC.IsUniformization ΓQ (LiZhongQC.adjustProjection M.halfPlaneCover Q) :=
    LiZhongQC.adjustProjection_isUniformization hp Q
  obtain ⟨m, F, hMF⟩ := exists_actual_angular_marked_family R
    hpQ (canonicalBandWidth s hs) s
    (originalCuff_angular_one_support_of_covers (D.cuff j) (D.simple j) hp A Q s hs hA hcov hQA)
  exact ⟨b, v, hb, hv, hv₀, hneg, m, F, hMF⟩

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
