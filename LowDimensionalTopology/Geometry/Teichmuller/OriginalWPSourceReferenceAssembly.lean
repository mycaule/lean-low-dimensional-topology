module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPDeformedReferenceComplexCurvature
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPReferenceCenter

/-!
# Transporting actual base source identities to the original reference

The established covariance of the actual lowered contraction and the
proved source integral transport have the same genuine reference
derivative. They carry base identities on the actual deformed surfaces
to the original coefficients and regions. The base identities remain
an explicit analytic lemma family, and the original classical inputs
are retained without strengthening their statements.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport WeilPetersson
open Unproved.Teichmuller

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    (hsmooth : QuasiconformalSmoothing.{0})

local notation "E" => Fin (3 * g - 3) → ℂ
local notation "hP" => canonicalHandleGroupPresentation g
local notation "β" => coefficientProjection R hg hgenus hP hΓ hfree hp
local notation "BC" => bersCoordinates R hg hgenus hP hΓ hfree hp
local notation "chart" => nativeWeilPeterssonCoordinateChart R hp hg hgenus hΓ hfree hsmooth
local notation "μ" => nativeWeilPeterssonSourceDirection R hp hg hgenus hΓ hfree hsmooth
local notation "Y" => deformedNativeSurface R hgenus hΓ hp
local notation "hY" => deformedNativeSurface_hasGenus R hgenus hΓ hp
local notation "hpY" => deformedNativeSurface_uniformization R hgenus hΓ hp
local notation "hfY" => deformedNativeSurface_actsFreely R hgenus hΓ hp
local notation "Δ" => deformedGroup hΓ
local notation "c" => (12 / (Real.pi : ℂ) ^ 5)

/-- Actual base source identities on the genuine deformed surfaces give
the original four-direction formula, with its same arbitrary chart point,
coefficient and fundamental region. The original reference-curvature
naturality and classical coordinate inputs are explicit hypotheses. -/
theorem nativeWeilPeterssonLoweredContraction_eq_sourceFour_of_deformedBaseIdentities
    (hWP : WeilPeterssonLocalCoefficientSmoothness R hp hg hgenus hΓ hfree hsmooth)
    (hvariation : ∀ ν : Ball Γ, WeilPeterssonHarmonicIntegralFirstVariation
      (Y ν) (hpY ν) hg (hY ν) (deformedGroup_spec hΓ ν).1 (hfY ν) hsmooth)
    (hjets : CanonicalHarmonicEichlerJets.{0})
    (hclassical : FiniteKahlerCoordinateContract.ClassicalFiniteKahlerCoordinateCurvature)
    (hnat : WeilPeterssonDeformedReferenceRealCurvatureNaturality
      R hp hg hgenus hΓ hfree hsmooth)
    (hbase : ∀ (ν : Ball Γ)
      (P₀ : Fuchsian.HalfPlaneFuchsianGroup
        ((deformedGroup (deformedGroup_spec hΓ ν).1
          (zeroCoefficient (Δ ν))).map Hyperbolic.realSLMobius))
      (F₀ : Set ℍ) (hF₀ : Fuchsian.IsHalfPlaneFundamentalRegion P₀ F₀),
      let μ₀ := nativeWeilPeterssonSourceDirection
        (Y ν) (hpY ν) hg (hY ν) (deformedGroup_spec hΓ ν).1 (hfY ν) hsmooth
        (zeroCoefficient (Δ ν)) P₀ F₀ hF₀
      ∀ u v w s : E,
        nativeWeilPeterssonLoweredContraction
            (Y ν) (hpY ν) hg (hY ν) (deformedGroup_spec hΓ ν).1 (hfY ν) hsmooth
            (basePoint (Y ν)) u v w s 0 =
          c * (∫ ζ in F₀, ∫ z : ℍ,
            SourceKernel.four (μ₀ u) (μ₀ v) (μ₀ w) (μ₀ s) ζ z ∂flatArea ∂flatArea))
    (a : TeichmullerSpace.{0,0} R) (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup ((Δ ν).map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F) (u v w s : E) :
    nativeWeilPeterssonLoweredContraction R hp hg hgenus hΓ hfree hsmooth
        a u v w s ((chart a) (β ν.val)) =
      ((12 / Real.pi ^ 5 : ℝ) : ℂ) * (∫ ζ in F, ∫ z : ℍ,
        SourceKernel.four (μ ν P F hF u) (μ ν P F hF v)
          (μ ν P F hF w) (μ ν P F hF s) ζ z ∂flatArea ∂flatArea) := by
  have hfactor : ((12 / Real.pi ^ 5 : ℝ) : ℂ) = c := by
    simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [hfactor, nativeWeilPeterssonCoordinateChart_coe]
  let hΔ := (deformedGroup_spec hΓ ν).1
  have hgroup := deformedGroup_zeroCoefficient_projective hΔ
  let P₀ : Fuchsian.HalfPlaneFuchsianGroup
      ((deformedGroup hΔ (zeroCoefficient (Δ ν))).map Hyperbolic.realSLMobius) := by
    rw [hgroup]
    exact P
  have hF₀ : Fuchsian.IsHalfPlaneFundamentalRegion P₀ F :=
    halfPlaneRegion_of_group_eq hgroup P₀ P hF
  let J := fderiv ℝ (deformedReferenceWeilPeterssonCoordinateMap R hp hg hgenus hΓ ν)
    (BC (β ν.val))
  have hcurv := nativeWeilPeterssonLoweredContraction_deformedReference
    R hp hg hgenus hΓ hfree hsmooth ν hWP hvariation hjets hclassical hnat a u v w s
  have hbaseν := hbase ν P₀ F hF₀ (J u) (J v) (J w) (J s)
  have hsource := nativeWeilPeterssonSourceFour_integral_deformedReference_center
    R hp hg hgenus hΓ hfree hsmooth ν P F hF P₀ F hF₀ u v w s
  exact hcurv.trans (hbaseν.trans (congrArg (fun z : ℂ => c * z) hsource))

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
