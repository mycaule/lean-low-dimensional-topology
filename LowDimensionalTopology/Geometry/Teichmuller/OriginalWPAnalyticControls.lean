module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPPrincipalValueSecondVariation
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonDiagonalControlFromSecondVariation
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonMixedKernelDerivation

/-!
# Analytic controls from the original principal-value second variation

The proved second variation supplies the diagonal and mixed controls for
the same native WP metric and coefficient functions. Its canonical jets
and first variations are supplied internally by the existing analytic proofs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami LiZhongQC NormalizedCoefficientTransport WeilPetersson

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : IsFuchsian Γ) (hfree : ActsFreely Γ)

local notation "E" => Fin (3 * g - 3) → ℂ
local notation "β" => coefficientProjection R hg hgenus hΓ hfree hp
local notation "chart" => nativeWeilPeterssonCoordinateChart R hp hg hgenus hΓ hfree
local notation "coeff" => nativeWeilPeterssonLocalCoefficient R hp hg hgenus hΓ hfree
local notation "μ" => nativeWeilPeterssonSourceDirection R hp hg hgenus hΓ hfree

/-- The diagonal kernel control follows from the actual second variation,
without a caller-supplied principal-value or diagonal-control premise. -/
theorem nativeWeilPeterssonDiagonalKernelControl :
    ∀ (a : Geometry.Teichmuller.TeichmullerSpace.{0,0} R) (ν : Ball Γ)
      (P : Geometry.Fuchsian.HalfPlaneFuchsianGroup
        ((deformedGroup hΓ ν).map Geometry.Hyperbolic.realSLMobius))
      (F : Set ℍ) (hF : Geometry.Fuchsian.IsHalfPlaneFundamentalRegion P F) (v : E),
      (∀ ζ : ℍ, Integrable (SourceKernel.energy (μ ν P F hF v) ζ) flatArea) ∧
      IntegrableOn (fun ζ => ∫ z : ℍ, SourceKernel.energy (μ ν P F hF v) ζ z ∂flatArea)
        F flatArea ∧
      (∀ ζ : ℍ, Continuous (SourceKernel.sesquilinear (μ ν P F hF v) (μ ν P F hF v) ζ)) ∧
      (∫ ζ in F, SourceKernel.sesquilinear (μ ν P F hF v) (μ ν P F hF v) ζ ζ ∂flatArea) =
        ((-(Real.pi ^ 2 / 12) : ℝ) : ℂ) *
          ∑ j, ∑ k, v j * conj (v k) * coeff a j k ((chart a) (β ν.val)) := by
  exact nativeWeilPeterssonDiagonalKernelControl_of_secondVariation
    R hp hg hgenus hΓ hfree

/-- The mixed kernel control uses the actual second variation and its
derived diagonal control, with the original coefficient representatives. -/
theorem nativeWeilPeterssonMixedKernelControl :
    ∀ (ν : Ball Γ)
      (P : Geometry.Fuchsian.HalfPlaneFuchsianGroup
        ((deformedGroup hΓ ν).map Geometry.Hyperbolic.realSLMobius))
      (F : Set ℍ) (hF : Geometry.Fuchsian.IsHalfPlaneFundamentalRegion P F) (v : E),
      IsLinearMap ℂ (fun u : E =>
        SourceKernel.sesquilinear (μ ν P F hF u) (μ ν P F hF v)) ∧
      ∀ u : E,
        let e := fun ζ z : ℍ =>
          ‖SourceKernel.bilinear (μ ν P F hF u) (μ ν P F hF v) ζ z +
            SourceKernel.bilinear (μ ν P F hF v) (μ ν P F hF u) ζ z‖ ^ 2 +
            2 * ‖SourceKernel.sesquilinear (μ ν P F hF u) (μ ν P F hF v) ζ z‖ ^ 2
        (∀ ζ : ℍ, Integrable (e ζ) flatArea) ∧
        IntegrableOn (fun ζ => ∫ z : ℍ, e ζ z ∂flatArea) F flatArea ∧
        ∀ ζ : ℍ, Continuous
          (SourceKernel.sesquilinear (μ ν P F hF u) (μ ν P F hF v) ζ) := by
  exact nativeWeilPeterssonMixedKernelControl_of_secondVariation_diagonal
    R hp hg hgenus hΓ hfree

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
