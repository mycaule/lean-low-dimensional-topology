/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNBookSymmetricSelection
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedReferenceCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNNativeSmoothInverseProof
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedReflectionPhaseExistence
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalReflectionWPIsometryProof
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonLocalCoefficientSmoothnessProof
public import LowDimensionalTopology.Geometry.Teichmuller.NativeFrickeBersRealAnalyticCompatibilityProof
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicIntegralFirstVariation
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalHarmonicEichlerJets
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPCartanAlong

/-! Use the actual matching symmetric target in the book formula.
The normalized polygon is transported to it, and every analysis hypothesis
on that target is proved on the very same marked realization. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane Manifold ContDiff BigOperators

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation GammaMeasurableBeltrami TeichmullerSpace
open NormalizedCoefficientTransport

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : letI := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc)
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hφ : ∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_t : OriginalFNMarkedTransport D₀ m D)
      (j : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D.phase j)
    (hΘ : ∀ j, Circle.exp ∘ (fun x => Θ x j) = fun x => φ x j)
    (hBook : Unproved.Teichmuller.OriginalFNBookLeftCopyTransport D₀)

local notation "I" => Fin (3 * g - 3)
local notation "E" => I → ℂ
local notation "V" => (I → ℝ) × (I → ℝ)
local notation "RI" => 𝓘(ℝ, E)
local notation "FI" => 𝓘(ℝ, V)
local notation "T" => TeichmullerSpace R
local notation "hP" => canonicalHandleGroupPresentation g
local notation "C" => canonicalComplexChartedSpace R hg hgenus hP hΓ hfree hp hsmooth
local notation "realManifold" => Topology.IsOpenEmbedding.isManifold_singleton
  («I» := RI) (n := ω)
  (canonicalBersCoordinates_isOpenEmbedding R hg hgenus hP hΓ hfree hp hsmooth)
local notation "left" => Classical.choose hBook
local notation "Nbook" => originalFNBookNativeCoordinateMap R hg hgenus hA hAlt D₀ Θ left
local notation "omega" => nativeWeilPeterssonRealFundamentalForm
  R hp hg hgenus hΓ hfree hsmooth
local notation "unitLength" => (fun j : I => (Pi.single (M := fun _ => ℝ) j (1 : ℝ), (0 : I → ℝ)))
local notation "L" => (fun (j : I) (q : T) => VectorField.mpullback RI FI Nbook
  (fun y : V => (ContinuousLinearEquiv.symm (NormedSpace.fromTangentSpace (𝕜 := ℝ) y)) (unitLength j)) q)

include hφ hΘ in
/-- The physical WP form and the length-field contraction on the original
space, with only the symmetric geometry still supplied as an input. -/
theorem originalFN_book_formula_of_compatible_symmetric_reference
    (hSym : Unproved.Teichmuller.OriginalFNCompatibleDeformedSymmetricReference
      R hp hg hgenus hΓ D₀) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := C
    letI : IsManifold RI ω T := realManifold
    (∀ (q : T) (v w : TangentSpace RI q),
      omega q ![v, w] = ∑ j,
        ((mvfderiv RI Nbook q v).2 j * (mvfderiv RI Nbook q w).1 j -
          (mvfderiv RI Nbook q v).1 j * (mvfderiv RI Nbook q w).2 j)) ∧
    ∀ (q : T) (j : I) (z : TangentSpace RI q),
      omega q ![L j q, z] =
        -mfderiv RI 𝓘(ℝ) (fun a : T => (Nbook a).2 j) q z := by
  classical
  have hU := originalFNTwistPhaseAnalytic_proved D₀ hg hgenus hA hAlt
  have hRigid := originalFNMarkedCoordinateRigidity_proved R hg hgenus hA hAlt D₀ φ Θ
  have hRealize := originalFNMarkedGluingRealization_proved R hg hgenus hA hAlt D₀ φ Θ
  have hCompat := originalFNNativeSmoothInverse_proved R hp hg hgenus hΓ hfree hsmooth
    hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize
  obtain ⟨ν, F, hF, hmark, N, D₁, t, J, hJ, hc, hpants, h⟩ :=
    exists_originalFN_book_formula_from_symmetric_reference R hp hg hgenus hΓ hfree hsmooth
      D₀ hA hAlt hU φ Θ hφ hΘ hRigid hRealize hBook hCompat hSym
  let Y := deformedNativeSurface R hgenus hΓ hp ν
  let hY := deformedNativeSurface_hasGenus R hgenus hΓ hp ν
  let hpY := deformedNativeSurface_uniformization R hgenus hΓ hp ν
  let hΔ := (deformedGroup_spec hΓ ν).1
  let hfY := deformedNativeSurface_actsFreely R hgenus hΓ hp ν
  let m : MarkedRiemannSurface.{0, 0} R :=
    { carrier := (deformedTargetSource R hgenus hΓ hp ν).carrier
      topology := inferInstance
      surface := Y
      marking := F
      orientation_preserving := hF }
  have hA₁ := canonicalNormalizedModelsAvailable_at_marked_reference R hg hA m
  have hAlt₁ := fun n => (chosenCanonicalModel hA₁ n).canonicalLastPairAxisAlternation
  obtain ⟨φ₁, Θ₁, hφ₁, hΘ₁, _⟩ := exists_originalFN_normalized_branch Y hg hA₁ hY D₁
  have hU₁ := originalFNTwistPhaseAnalytic_proved D₁ hg hY hA₁ hAlt₁
  have hr := originalFNMarkedCoordinateRigidity_proved Y hg hY hA₁ hAlt₁ D₁ φ₁ Θ₁
  have hg₁ := originalFNMarkedGluingRealization_proved Y hg hY hA₁ hAlt₁ D₁ φ₁ Θ₁
  have hi := originalFNNativeSmoothInverse_proved Y hpY hg hY hΔ hfY hsmooth
    hA₁ hAlt₁ D₁ hU₁ φ₁ Θ₁ hφ₁ hΘ₁ hr hg₁
  have hleft : ∀ j, OriginalFNCopyLeftGerm D₁ j (left j) :=
    (Classical.choose_spec hBook).2 m N D₁ t
  have hb := originalFNSameCurveDeformedReferenceMarking_proved Y hpY hg hY hΔ hfY
    hA₁ hAlt₁ D₁ hU₁ φ₁ Θ₁ hφ₁ hΘ₁ hr hg₁ left hleft
  have hwp := nativeWeilPeterssonLocalCoefficientSmoothness Y hpY hg hY hΔ hfY hsmooth
  refine h hA₁ hAlt₁ hU₁ φ₁ Θ₁ hφ₁ hΘ₁ hr hg₁ hi hb
    (originalFNMarkedReflectionPhaseGeometry_proved Y hg hY hA₁ hAlt₁ D₁ J hJ hc hpants)
    (GeneralQC.originalTeichmullerReflectionWPIsometry Y hpY hg hY hΔ J hJ hsmooth)
    hwp (nativeFrickeBersRealAnalyticCompatibility Y hg hY hΔ hfY hpY hsmooth hA₁)
    ?_ HarmonicFirstVariation.canonicalHarmonicEichlerJets ?_
  · intro μ
    exact nativeWeilPeterssonHarmonicIntegralFirstVariation
      (deformedNativeSurface Y hY hΔ hpY μ) (deformedNativeSurface_uniformization Y hY hΔ hpY μ)
      hg (deformedNativeSurface_hasGenus Y hY hΔ hpY μ) (deformedGroup_spec hΔ μ).1
      (deformedNativeSurface_actsFreely Y hY hΔ hpY μ) hsmooth
      HarmonicFirstVariation.canonicalHarmonicEichlerJets
  · let := canonicalComplexChartedSpace Y hg hY hP hΔ hfY hpY hsmooth
    let : IsManifold RI ω (TeichmullerSpace Y) :=
      Topology.IsOpenEmbedding.isManifold_singleton
        (canonicalBersCoordinates_isOpenEmbedding Y hg hY hP hΔ hfY hpY hsmooth)
    intro k U W
    have hflow := sameOriginalFN_unitCurve_localFlowData Y hpY hg hY hΔ hfY hsmooth
      hA₁ hAlt₁ D₁ hU₁ φ₁ Θ₁ hφ₁ hΘ₁ hr hg₁ hi k (left k)
    exact originalWeilPeterssonFormCartanAlong Y hpY hg hY hΔ hfY hsmooth hwp ⊤ 1
      (by norm_num) _ _ U W hflow.1 hflow.2.1 hflow.2.2.1 hflow.2.2.2

end LowDimensionalTopology.Geometry.Teichmuller
