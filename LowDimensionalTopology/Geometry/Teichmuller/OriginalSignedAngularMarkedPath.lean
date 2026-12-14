/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalSignedAngularQCRealization
public import LowDimensionalTopology.Geometry.Teichmuller.AngularTwistSameCanonicalGammaCurve
public import LowDimensionalTopology.Geometry.Teichmuller.NativeBersProjectionTopology
public import LowDimensionalTopology.Geometry.Teichmuller.NativeFrickeCoordinateContinuityProof

/-! The literal angular coefficients determine a continuous original
marked-class path starting at the reference identity. Every QC marking
with those coefficients represents this same path. This is a consequence
of actual normalized-solution uniqueness, not an assumed FN identity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Surfaces.HandlePresentation
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)

/-- The angular compatible-ball curve is continuous for all real parameters,
and its literal coefficient is retained, including the zero initial value. -/
theorem exists_continuous_angular_ball_curve
    (θ : Width) (Γ : Subgroup Deck) (s : ℝ) [Countable Γ]
    (hΓ : LiZhongQC.IsFuchsian Γ)
    (hsep : ∀ ζ : ℂ,
      ∀ u v : Quotient (QuotientGroup.rightRel (projectiveDilationSubgroup Γ s)),
        rightCosetInfinitesimalZeroExtension θ Γ s u ζ ≠ 0 →
          rightCosetInfinitesimalZeroExtension θ Γ s v ζ ≠ 0 → u = v) :
    ∃ μ : C(ℝ, GammaMeasurableBeltrami.Ball Γ),
      (μ 0).val = 0 ∧
      ∀ t : ℝ, GammaMeasurableBeltrami.planeRepresentative (μ t).val.val
        =ᵐ[volume.restrict LiZhongQC.upperHalf] rightCosetCoefficientSum θ Γ s t := by
  obtain ⟨ν, hν, _hνnorm⟩ := exists_rightCosetInfinitesimalSum_native θ Γ s hsep
  obtain ⟨_v, μP, _ε, _hv, _hvnorm, hμP, _hdecomp, _hε, _hzero, _hvar, _hderiv⟩ :=
    exists_rightCosetCoefficientSum_canonical_variation θ Γ s hsep
  obtain ⟨μ, hsame, hclass, hzero, _hderiv, _hBderiv⟩ :=
    exists_same_canonical_gamma_curve θ Γ s hΓ ν hν μP hμP
  have hden (t : ℝ) : 1 - (t : ℂ) * infinitesimalScale θ ≠ 0 := by
    intro he
    have hre := congrArg Complex.re he
    norm_num [infinitesimalScale, Complex.mul_re, Complex.div_re] at hre
  have hlam : Continuous (fun t : ℝ => (t : ℂ) / (1 - (t : ℂ) * infinitesimalScale θ)) :=
    Complex.continuous_ofReal.div
      (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)) hden
  have hc : Continuous μ := by
    apply continuous_induced_rng.mpr
    have hh := hlam.smul (continuous_const : Continuous (fun _ : ℝ => ν))
    exact hh.congr (fun t => (hclass t).symm)
  exact ⟨⟨μ, hc⟩, hzero, fun t => (hsame t).trans (ae_restrict_of_ae (hμP t))⟩

/-- The same raw angular coefficients determine an actual continuous native
QC-metric path. Any actual QC representative with those coefficients has
exactly its class, without a separately supplied marked-class certificate. -/
theorem exists_angular_native_class_path
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    (θ : Width) (s : ℝ)
    (hsep : ∀ ζ : ℂ,
      ∀ u v : Quotient (QuotientGroup.rightRel (projectiveDilationSubgroup Γ s)),
        rightCosetInfinitesimalZeroExtension θ Γ s u ζ ≠ 0 →
          rightCosetInfinitesimalZeroExtension θ Γ s v ζ ≠ 0 → u = v) :
    let := R.toRiemannAtlas.toChartedSpace
    let mT := TeichmullerSpace.qcMetricSpace R hg hgenus
    let : TopologicalSpace (TeichmullerSpace.{0, 0} R) :=
      mT.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    ∃ γ : C(ℝ, TeichmullerSpace.{0, 0} R),
      γ 0 = TeichmullerSpace.basePoint R ∧
      ∀ (t : ℝ) (m : LiZhongQC.MarkedRS X),
        (LiZhongQC.s27u_liftCoeff p m.marking =ᵐ[volume.restrict LiZhongQC.upperHalf]
          rightCosetCoefficientSum θ Γ s t) →
        Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := X)) m = TeichmullerSpace.toSource R (γ t) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  let mT := TeichmullerSpace.qcMetricSpace R hg hgenus
  let : TopologicalSpace (TeichmullerSpace.{0, 0} R) :=
    mT.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  have hΓ := LiZhongQC.utm_x2_isFuchsian hp
  have hfree := LiZhongQC.s27g_actsFreely hp
  let : Countable Γ := (LiZhongQC.h36p_countable hΓ).to_subtype
  obtain ⟨μ, hzero, hμ⟩ := exists_continuous_angular_ball_curve θ Γ s hΓ hsep
  let β := TeichmullerSpace.coefficientProjectionBall R hg hgenus
    (canonicalHandleGroupPresentation g) hΓ hfree hp
  have hβc : Continuous β :=
    TeichmullerSpace.continuous_coefficientProjectionBall_fromQC R hg hgenus hΓ hfree hp
  refine ⟨⟨fun t => β (μ t), hβc.comp μ.continuous⟩, ?_, ?_⟩
  · have he : μ 0 = ⟨0, by simp⟩ := Subtype.ext hzero
    change β (μ 0) = _
    rw [he]
    simpa only [TeichmullerSpace.coefficientProjection, dite_eq_left (by simp :
      ‖(0 : GammaMeasurableBeltrami.Space Γ)‖ < 1)] using
      TeichmullerSpace.coefficientProjection_zero R hg hgenus
        (canonicalHandleGroupPresentation g) hΓ hfree hp
  · intro t m hm
    exact (TeichmullerSpace.coefficientProjectionBall_realization R hg hgenus
      (canonicalHandleGroupPresentation g) hΓ hfree hp (μ t) m
      (hm.trans (hμ t).symm)).symm

/-- The same actual angular marked-class path is continuous in the book's
literal Fricke topology, using the proved continuity of the actual Fricke
coordinates from the QC metric. No topology-identification hypothesis is
introduced, and the same QC representatives still specify its exact class. -/
theorem exists_angular_fricke_class_path
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    (θ : Width) (s : ℝ)
    (hsep : ∀ ζ : ℂ,
      ∀ u v : Quotient (QuotientGroup.rightRel (projectiveDilationSubgroup Γ s)),
        rightCosetInfinitesimalZeroExtension θ Γ s u ζ ≠ 0 →
          rightCosetInfinitesimalZeroExtension θ Γ s v ζ ≠ 0 → u = v) :
    let := R.toRiemannAtlas.toChartedSpace
    let := nativeFrickeTopology hA
    ∃ γ : C(ℝ, TeichmullerSpace.{0, 0} R),
      γ 0 = TeichmullerSpace.basePoint R ∧
      ∀ (t : ℝ) (m : LiZhongQC.MarkedRS X),
        (LiZhongQC.s27u_liftCoeff p m.marking =ᵐ[volume.restrict LiZhongQC.upperHalf]
          rightCosetCoefficientSum θ Γ s t) →
        Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := X)) m = TeichmullerSpace.toSource R (γ t) := by
  let := R.toRiemannAtlas.toChartedSpace
  let mT := TeichmullerSpace.qcMetricSpace R hg hgenus
  let : TopologicalSpace (TeichmullerSpace.{0, 0} R) :=
    mT.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  obtain ⟨γ, hzero, hclass⟩ := exists_angular_native_class_path R hg hgenus hp θ s hsep
  have hqc : @Continuous ℝ (TeichmullerSpace.{0, 0} R) inferInstance
      (TeichmullerSpace.qcMetricSpace R hg hgenus).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      γ := γ.continuous
  have hc := (nativeFrickeCoordinateContinuity R hg hgenus e hA).comp hqc
  let := nativeFrickeTopology hA
  have hbook : Continuous (γ : ℝ → TeichmullerSpace.{0, 0} R) :=
    continuous_induced_rng.mpr hc
  exact ⟨⟨γ, hbook⟩, hzero, hclass⟩

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
