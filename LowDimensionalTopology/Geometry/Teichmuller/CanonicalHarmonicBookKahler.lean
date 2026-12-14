module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalHarmonicEichlerJets
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicBookKahler
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonLocalCoefficientSmoothnessProof

/-!
# The canonical harmonic jets in the original WP Kähler criterion

The same original WP metric and its actual coordinate chart satisfy the
Kähler criterion under the existing smoothing and local coefficient
smoothness premises. The canonical harmonic jets are supplied by their proof.
The final consumer also supplies the proved local smoothness and retains
only the original smoothing premise.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami LiZhongQC

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : IsFuchsian Γ) (hfree : ActsFreely Γ)

/-- The original positive Hermitian WP metric satisfies the book's Kähler
criterion with the canonical harmonic jets proved on every actual reference
surface; only the existing smoothing and local coefficient smoothness
premises remain. -/
theorem nativeWeilPeterssonIsBookKahler_of_canonicalJets
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})
    (hWP : Unproved.Teichmuller.WeilPeterssonLocalCoefficientSmoothness
      R hp hg hgenus hΓ hfree hsmooth) :
    NativeWeilPeterssonIsBookKahler R hp hg hgenus hΓ hfree hsmooth hWP := by
  exact nativeWeilPeterssonIsBookKahler R hp hg hgenus hΓ hfree hsmooth hWP
    HarmonicFirstVariation.canonicalHarmonicEichlerJets.{0}

/-- The same original positive Hermitian WP metric and smooth fundamental
form satisfy the book's Kähler criterion under the original smoothing
premise, using the proved local coefficient smoothness. -/
theorem nativeWeilPeterssonIsBookKahler_of_smoothing
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0}) :
    NativeWeilPeterssonIsBookKahler R hp hg hgenus hΓ hfree hsmooth
      (nativeWeilPeterssonLocalCoefficientSmoothness R hp hg hgenus hΓ hfree hsmooth) := by
  exact nativeWeilPeterssonIsBookKahler_of_canonicalJets R hp hg hgenus hΓ hfree hsmooth
    (nativeWeilPeterssonLocalCoefficientSmoothness R hp hg hgenus hΓ hfree hsmooth)

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
