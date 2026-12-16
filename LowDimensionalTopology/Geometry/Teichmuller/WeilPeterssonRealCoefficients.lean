module

public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonCoordinatePairing
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonLocalCoefficientSmoothnessProof
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonLocalCoefficients
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.Ring

/-!
# Actual real WP coordinate pairings from proved local smoothness

These consumers derive the real-part and finite-coordinate consequences of
the proved local smoothness theorem.
The original source family, actual chart differential and English factor 2
are retained throughout.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane Manifold ContDiff ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces GammaMeasurableBeltrami

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)

local notation "E" => Fin (3*g-3) → ℂ
local notation "TI" => 𝓘(ℂ, E)
local notation "C" => canonicalComplexChartedSpace R hg hgenus hΓ hfree hp
local notation "H" => nativeWeilPeterssonCore R hp hg hgenus hΓ hfree
local notation "K" => nativeWeilPeterssonCoordinateEquiv R hp hg hgenus hΓ hfree
local notation "chart" => nativeWeilPeterssonCoordinateChart R hp hg hgenus hΓ hfree
local notation "coeff" => nativeWeilPeterssonLocalCoefficient R hp hg hgenus hΓ hfree
local notation "realPair" => nativeWeilPeterssonRealCoordinatePairing R hp hg hgenus hΓ hfree

/-- Every actual twice-real-part metric coefficient is smooth under the named
analytic input, with the English normalization retained. -/
theorem contDiffOn_nativeWeilPeterssonRealCoefficient_of_localSmoothness
    (a : TeichmullerSpace.{0,0} R) (j k : Fin (3*g-3)) :
    ContDiffOn ℝ ∞ (fun t => 2 * (coeff a j k t).re) (chart a).target := by
  exact contDiffOn_const.mul (Complex.reCLM.contDiff.comp_contDiffOn
    ((TeichmullerSpace.nativeWeilPeterssonLocalCoefficientSmoothness R hp hg hgenus hΓ hfree) a j k))

/-- Every fixed actual coordinate pair has a smooth original real WP pairing.
The proof reconstructs it from all coefficients, rather than restating hWP. -/
theorem contDiffOn_nativeWeilPeterssonRealCoordinatePairing_of_localSmoothness
    (a : TeichmullerSpace.{0,0} R) (v w : E) :
    ContDiffOn ℝ ∞ (realPair a v w) (chart a).target := by
  have hsum : ContDiffOn ℝ ∞
      (fun t => ∑ j, ∑ k, v j * conj (w k) * coeff a j k t) (chart a).target := by
    exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
      contDiffOn_const.mul ((TeichmullerSpace.nativeWeilPeterssonLocalCoefficientSmoothness
        R hp hg hgenus hΓ hfree) a j k)
  have hreal : ContDiffOn ℝ ∞
      (fun t => 2 * (∑ j, ∑ k, v j * conj (w k) * coeff a j k t).re) (chart a).target :=
    contDiffOn_const.mul (Complex.reCLM.contDiff.comp_contDiffOn hsum)
  exact hreal.congr (fun t _ => nativeWeilPeterssonRealCoordinatePairing_eq_sum
    R hp hg hgenus hΓ hfree a v w t)

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
