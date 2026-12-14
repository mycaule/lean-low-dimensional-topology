module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalReflectionWPIsometryProof
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalNativeReflectionAntiSymplectic

/-!
# The original native reflection reverses the WP form

The metric-isometry producer supplies the existing native antisymplectic
theorem's metric premise, preserving the original smoothing hypothesis.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.GeneralQC

open Surfaces LiZhongQC TeichmullerSpace GammaMeasurableBeltrami

/-- The given original reflection reverses the full native WP two-form,
with its metric preservation supplied internally. -/
theorem originalNativeTeichmullerReflection_antiSymplectic_of_smoothing
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) (hΓ : IsFuchsian Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})
    (J : X ≃ₜ X)
    (hJ : @IsAnticonformalInvolution X inferInstance R.toRiemannAtlas.toChartedSpace J) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := canonicalComplexChartedSpace R hg hgenus
      (canonicalHandleGroupPresentation g) hΓ (closedUniformization_deckActsFreely R hp)
      hp hsmooth
    let RI := 𝓘(ℝ, Fin (3 * g - 3) → ℂ)
    let rN := originalNativeTeichmullerReflection R hg hgenus J hJ
    let omega := nativeWeilPeterssonRealFundamentalForm
      R hp hg hgenus hΓ (closedUniformization_deckActsFreely R hp) hsmooth
    ∀ q : TeichmullerSpace R,
      (omega (rN q)).compContinuousLinearMap (mfderiv RI RI rN q) = -omega q := by
  exact originalNativeTeichmullerReflection_antiSymplectic R hp hg hgenus hΓ hsmooth J hJ
    (originalTeichmullerReflectionWPIsometry R hp hg hgenus hΓ J hJ hsmooth)

end LowDimensionalTopology.Geometry.Teichmuller.GeneralQC
