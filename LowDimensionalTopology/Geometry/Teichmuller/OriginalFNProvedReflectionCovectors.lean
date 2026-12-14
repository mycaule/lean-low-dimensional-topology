/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFullCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNNativeSmoothInverseProof
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNReflectionCovectors
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedReflectionPhaseExistence
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalReflectionWPConsequences
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalQuasiconformalSmoothing

/-! The original given compatible anticonformal involution has the actual
FN covector and frame action with all analytic prerequisites supplied.
Its original marked reflection also reverses the entire native WP form. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation GeneralQC TeichmullerSpace GammaMeasurableBeltrami

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) (hΓ : LiZhongQC.IsFuchsian Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0,0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    (D₀ : OriginalFNRealization M inc) (J : X ≃ₜ X)
    (hJ : @LiZhongQC.IsAnticonformalInvolution X inferInstance
      R.toRiemannAtlas.toChartedSpace J)
    (hJcuffs : ∀ j, J '' range (D₀.cuff j).curve = range (D₀.cuff j).curve)
    (hJpants : ∀ a, J '' (D₀.component a).val = (D₀.component a).val)
    (φ : C(nativeFrickeImage hA, Fin (3*g-3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3*g-3) → ℝ))
    (hφ : ∀ (m : MarkedRiemannSurface.{0,0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
      (j : Fin (3*g-3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D.phase j)
    (hΘ : ∀ j, Circle.exp ∘ (fun t => Θ t j) = fun t => φ t j)

local notation "T" => TeichmullerSpace R
local notation "I" => Fin (3*g-3)
local notation "E" => I → ℂ
local notation "F" => (I → ℝ) × (I → ℝ)
local notation "RI" => 𝓘(ℝ, E)
local notation "FI" => 𝓘(ℝ, F)
local notation "hfree" => closedUniformization_deckActsFreely R hp
local notation "C" => canonicalComplexChartedSpace R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hfree hp hsmooth
local notation "realManifold" => Topology.IsOpenEmbedding.isManifold_singleton
  («I» := RI) (n := ω) (canonicalBersCoordinates_isOpenEmbedding R hg hgenus
    (canonicalHandleGroupPresentation g) hΓ hfree hp hsmooth)
local notation "FN" => originalFNNativeRescaledCoordinateMap R hg hgenus hA hAlt D₀ Θ
local notation "rN" => originalNativeTeichmullerReflection R hg hgenus J hJ
local notation "b" => (fun a : I ⊕ I => match a with
  | Sum.inl j => (Pi.single (M := fun _ => ℝ) j (1 : ℝ), (0 : I → ℝ))
  | Sum.inr j => ((0 : I → ℝ), Pi.single (M := fun _ => ℝ) j (1 : ℝ)))

include hJcuffs hJpants φ Θ hφ hΘ in
/-- The unchanged given-J reflection preserves the original length
covectors and reverses the real twist covectors with their actual half-integer
length shifts; its literal inverse-coordinate frame has the same action. -/
theorem exists_originalFNReflection_native_covectors_and_frame_proved :
    let := R.toRiemannAtlas.toChartedSpace
    let := C
    let : IsManifold RI ω T := realManifold
    ∃ n : I → ℤ, ∃ frame : (I ⊕ I) → FormInterior.SmoothVectorField RI (M := T),
      (∀ a q, frame a q = VectorField.mpullback RI FI FN
        (fun y : F => (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (b a)) q) ∧
      (∀ a q, mvfderiv RI FN q (frame a q) = b a) ∧
      (∀ (q : T) (v : TangentSpace RI q),
        (mvfderiv RI FN (rN q) (mfderiv RI RI rN q v)).1 = (mvfderiv RI FN q v).1 ∧
        ∀ j, (mvfderiv RI FN (rN q) (mfderiv RI RI rN q v)).2 j =
          -(mvfderiv RI FN q v).2 j + (n j : ℝ) / 2 * (mvfderiv RI FN q v).1 j) ∧
      (∀ (q : T) j, mfderiv RI RI rN q (frame (Sum.inl j) q) =
        frame (Sum.inl j) (rN q) + ((n j : ℝ) / 2) • frame (Sum.inr j) (rN q)) ∧
      (∀ (q : T) j, mfderiv RI RI rN q (frame (Sum.inr j) q) =
        -frame (Sum.inr j) (rN q)) := by
  have hU := originalFNTwistPhaseAnalytic_proved D₀ hg hgenus hA hAlt
  have hRigid := originalFNMarkedCoordinateRigidity_proved R hg hgenus hA hAlt D₀ φ Θ
  have hRealize := originalFNMarkedGluingRealization_proved R hg hgenus hA hAlt D₀ φ Θ
  have hCompat := originalFNNativeSmoothInverse_proved R hp hg hgenus hΓ hfree hsmooth
    hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize
  exact exists_originalFNReflection_native_covectors_and_frame
    R hp hg hgenus hΓ hsmooth hA hAlt D₀ J hJ hJcuffs hJpants
    hU φ Θ hφ hΘ hRigid hRealize hCompat
    (originalFNMarkedReflectionPhaseGeometry_proved
      R hg hgenus hA hAlt D₀ J hJ hJcuffs hJpants)

end LowDimensionalTopology.Geometry.Teichmuller

namespace LowDimensionalTopology.Geometry.Teichmuller.GeneralQC
open Surfaces LiZhongQC TeichmullerSpace GammaMeasurableBeltrami

/-- The actual marked reflection of any given anticonformal involution
reverses the whole native WP form, with smoothing supplied by its proof. -/
theorem originalNativeTeichmullerReflection_antiSymplectic_proved
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) (hΓ : IsFuchsian Γ)
    (J : X ≃ₜ X)
    (hJ : @IsAnticonformalInvolution X inferInstance R.toRiemannAtlas.toChartedSpace J) :
    let := R.toRiemannAtlas.toChartedSpace
    let := canonicalComplexChartedSpace R hg hgenus
      (canonicalHandleGroupPresentation g) hΓ (closedUniformization_deckActsFreely R hp)
      hp quasiconformalSmoothing_proved
    let RI := 𝓘(ℝ, Fin (3*g-3) → ℂ)
    let rN := originalNativeTeichmullerReflection R hg hgenus J hJ
    let omega := nativeWeilPeterssonRealFundamentalForm R hp hg hgenus hΓ
      (closedUniformization_deckActsFreely R hp) quasiconformalSmoothing_proved
    ∀ q : TeichmullerSpace R,
      (omega (rN q)).compContinuousLinearMap (mfderiv RI RI rN q) = -omega q :=
  originalNativeTeichmullerReflection_antiSymplectic_of_smoothing
    R hp hg hgenus hΓ quasiconformalSmoothing_proved J hJ

end LowDimensionalTopology.Geometry.Teichmuller.GeneralQC
