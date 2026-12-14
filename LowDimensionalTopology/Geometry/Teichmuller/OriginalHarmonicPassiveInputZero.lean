module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicPassiveL2Input

/-!
# The actual passive input at the original parameter

The normalized family is the identity at zero, so its actual weighted input
is the original Cauchy-square input of the harmonic coefficient.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set MeasureTheory
open scoped ComplexConjugate UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation

open Surfaces GammaMeasurableBeltrami LiZhongQC WeilPetersson

universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X) (p : ℍ → X)

/-- The unchanged actual zero-parameter input is exactly the source inner
input, with the literal harmonic representative retained. -/
theorem canonicalPassiveWeightedKernelInput_zero
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (z : ℍ) :
    canonicalPassiveWeightedKernelInput R p q z 0 =
      SourceKernel.innerInput (NativeHarmonicBeltrami.coefficient R p q) z := by
  have hF0 : canonicalBiparameterFamily R p q 0 0 = id := by
    simpa only [map_zero] using
      (canonicalBiparameterFamily_diagonal R p q 0).trans (canonicalFamily_zero R p q)
  have hdz0 : dz (id : ℂ → ℂ) = fun _ => 1 := by
    funext y
    simp only [dz, fderiv_id, ContinuousLinearMap.id_apply]
    rw [I_mul_I]
    ring
  simp only [canonicalPassiveWeightedKernelInput, SourceKernel.innerInput,
    SourceKernel.cauchySquare, hF0, hdz0, id_eq, mul_one]
  apply congrArg SourceKernel.upperExtension
  funext η
  rw [harmonicPlane_eq_coefficient R p q η]
  ring

end LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation
