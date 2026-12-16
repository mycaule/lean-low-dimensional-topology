module

public import LowDimensionalTopology.Geometry.Teichmuller.DeformedReferenceChangeDerivative
public import LowDimensionalTopology.Geometry.Teichmuller.DeformedReferenceHarmonicAmbient
public import LowDimensionalTopology.Geometry.Teichmuller.DeformedReferenceGeometricWitness

/-! The complete original harmonic reference prerequisite, using its actual witnesses. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)

local notation "TI" => 𝓘(ℂ, Fin (3*g-3) → ℂ)
local notation "TH" => nonzeroTangentHarmonicEquiv R hp hg hgenus hΓ hfree

/-- The actual full coefficient square, geometric witness and all-point
ambient harmonic law establish the unchanged concrete reference proposition. -/
theorem deformedReferenceHarmonicNaturality :
    letI := canonicalComplexChartedSpace R hg hgenus hΓ hfree hp
    let β := coefficientProjection R hg hgenus hΓ hfree hp
    ∀ ν : Ball Γ,
      let Y := deformedNativeSurface R hgenus hΓ hp ν
      let hY := deformedNativeSurface_hasGenus R hgenus hΓ hp ν
      let hpY := deformedNativeSurface_uniformization R hgenus hΓ hp ν
      let _Δ := deformedGroup hΓ ν
      let hΔ := (deformedGroup_spec hΓ ν).1
      let hfY := deformedNativeSurface_actsFreely R hgenus hΓ hp ν
      letI := canonicalComplexChartedSpace Y hg hY hΔ hfY hpY
      let βY := coefficientProjection Y hg hY hΔ hfY hpY
      let A := deformedReferenceChangeEquiv R hp hg hgenus hΓ ν
      ∃ V : Set (TeichmullerSpace.{0,0} R), IsOpen V ∧ β ν.val ∈ V ∧
        ∀ (μ : Ball Γ), β μ.val ∈ V →
          ∀ (P : Geometry.Fuchsian.HalfPlaneFuchsianGroup
            ((deformedGroup hΓ μ).map Geometry.Hyperbolic.realSLMobius))
            (F : Set ℍ) (hF : Geometry.Fuchsian.IsHalfPlaneFundamentalRegion P F),
            let κ := translatedBall hΓ ν μ
            ∃ (M : Deck) (_hpoint : A (β μ.val) = βY κ.val)
              (P' : Geometry.Fuchsian.HalfPlaneFuchsianGroup
                ((deformedGroup hΔ κ).map Geometry.Hyperbolic.realSLMobius))
              (hF' : Geometry.Fuchsian.IsHalfPlaneFundamentalRegion P' ((fun z : ℍ => M • z) ⁻¹' F))
              (c : (deformedTargetSource Y hY hΔ hpY κ).carrier ≃ₜ
                (deformedTargetSource R hgenus hΓ hp μ).carrier),
              RiemannAnalyticMap (deformedNativeSurface Y hY hΔ hpY κ).toRiemannAtlas
                (deformedNativeSurface R hgenus hΓ hp μ).toRiemannAtlas c ∧
              (∀ z : ℍ, c (deformedTargetCover Y hY hΔ hpY κ z) =
                deformedTargetCover R hgenus hΓ hp μ (M • z)) ∧
              ∀ v : TangentSpace TI (β μ.val),
                (nonzeroTangentHarmonicEquiv Y hpY hg hY hΔ hfY κ P'
                  ((fun z : ℍ => M • z) ⁻¹' F) hF'
                    (tangentSpaceCast TI (A (β μ.val)) (βY κ.val)
                      (mfderiv TI TI A (β μ.val) v))).val.val =
                  pullback M (TH μ P F hF v).val.val := by
  let := canonicalComplexChartedSpace R hg hgenus
    hΓ hfree hp
  let β := coefficientProjection R hg hgenus
    hΓ hfree hp
  intro _ ν
  let Y := deformedNativeSurface R hgenus hΓ hp ν
  let hY := deformedNativeSurface_hasGenus R hgenus hΓ hp ν
  let hpY := deformedNativeSurface_uniformization R hgenus hΓ hp ν
  let hΔ := And.left (deformedGroup_spec hΓ ν)
  let hfY := deformedNativeSurface_actsFreely R hgenus hΓ hp ν
  let := canonicalComplexChartedSpace Y hg hY
    hΔ hfY hpY
  let βY := coefficientProjection Y hg hY
    hΔ hfY hpY
  let A := deformedReferenceChangeEquiv R hp hg hgenus hΓ ν
  refine ⟨univ, isOpen_univ, mem_univ _, ?_⟩
  intro μ _ P F hF
  let κ := translatedBall hΓ ν μ
  have hpoint : A (β μ.val) = βY κ.val := by
    dsimp only [A, β, βY]
    rw [coefficientProjection_ball R hg hgenus hΓ hfree hp μ,
      coefficientProjection_ball Y hg hY hΔ hfY hpY κ]
    exact deformedReferenceChangeEquiv_coefficientProjection
      R hp hg hgenus hΓ hfree ν μ
  obtain ⟨P', hF', c, hc, hcover⟩ :=
    exists_deformedReferenceGeometricWitness R hp hgenus hΓ ν μ P F hF
  refine ⟨(1 : Deck), hpoint, P', hF', c, hc, hcover, ?_⟩
  intro v
  have h := deformedReferenceChangeEquiv_harmonic_ambient
    R hp hg hgenus hΓ hfree ν μ P F hF P'
      ((fun z : ℍ => (1 : Deck) • z) ⁻¹' F) hF' v
  simpa only [GammaMeasurableBeltrami.pullback_one] using h

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
