module

public import LowDimensionalTopology.Geometry.Teichmuller.GenusOnePeriodInverse
public import LowDimensionalTopology.Geometry.Teichmuller.GenusOneNativeHermitianSmoothCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.GenusOneNativeSmoothMetric

/-!
# Unconditional native geometry of the original marked-torus quotient

The proved original period coordinates supply the existing native constructors.
Every object below is the corresponding original construction with that proof
argument filled in; the original quotient topology, tensors and normalizations
are unchanged.

-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Bundle Set
open scoped UpperHalfPlane Manifold ContDiff ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.GenusOne

open Surfaces

/-- The existing native period chart, with its period-coordinate premise proved. -/
abbrev canonicalPeriodChart (τ₀ : ℍ) :=
  nativePeriodChart τ₀ (originalGenusOnePeriodCoordinates τ₀)

theorem canonicalPeriodChart_source (τ₀ : ℍ) :
    (canonicalPeriodChart τ₀).source = univ :=
  nativePeriodChart_source τ₀ (originalGenusOnePeriodCoordinates τ₀)

/-- The actual original normalized family has its literal period coordinate. -/
theorem canonicalPeriodChart_normalizedFamilyPoint (τ₀ σ : ℍ) :
    canonicalPeriodChart τ₀ (normalizedFamilyPoint τ₀ σ) = (σ : ℂ) :=
  nativePeriodChart_normalizedFamilyPoint τ₀ (originalGenusOnePeriodCoordinates τ₀) σ

/-- The existing native singleton atlas, on the unchanged quotient topology. -/
abbrev canonicalPeriodChartedSpace (τ₀ : ℍ) :=
  nativePeriodChartedSpace τ₀ (originalGenusOnePeriodCoordinates τ₀)

theorem canonicalPeriod_isComplexManifold (τ₀ : ℍ) :
    letI := canonicalPeriodChartedSpace τ₀
    IsManifold 𝓘(ℂ, ℂ) ω (TeichmullerSpace.{0, 0} (normalizedClosedTorus τ₀)) :=
  nativePeriod_isManifold τ₀ (originalGenusOnePeriodCoordinates τ₀)

theorem canonicalPeriod_isRealManifold (τ₀ : ℍ) :
    letI := canonicalPeriodChartedSpace τ₀
    IsManifold 𝓘(ℝ, ℂ) ω (TeichmullerSpace.{0, 0} (normalizedClosedTorus τ₀)) :=
  (canonicalPeriodChart τ₀).isManifold_singleton (canonicalPeriodChart_source τ₀)

/-- The actual differential of the same original period chart. -/
abbrev canonicalPeriodTangentCoordinateEquiv (τ₀ : ℍ)
    (q : TeichmullerSpace.{0, 0} (normalizedClosedTorus τ₀)) :=
  nativePeriodTangentCoordinateEquiv τ₀ (originalGenusOnePeriodCoordinates τ₀) q

abbrev canonicalPeriodTangentBasis (τ₀ : ℍ)
    (q : TeichmullerSpace.{0, 0} (normalizedClosedTorus τ₀)) :=
  nativePeriodTangentBasis τ₀ (originalGenusOnePeriodCoordinates τ₀) q

/-- The actual native tangent representative in the original torus tensor space. -/
abbrev canonicalPeriodBeltramiRepresentative (τ₀ τ : ℍ) :=
  nativePeriodBeltramiRepresentative τ₀ (originalGenusOnePeriodCoordinates τ₀) τ

/-- The actual marked-family derivative has the original tensor representative. -/
theorem hasDerivAt_canonicalRelativePeriodCurve_nativeDerivative (τ₀ τ : ℍ) :
    letI := canonicalPeriodChartedSpace τ₀
    HasDerivAt (nativeRelativePeriodBeltramiCurve τ₀ τ)
      (canonicalPeriodBeltramiRepresentative τ₀ τ
        (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
          (fun t : ℂ => normalizedFamilyPoint τ₀ (nearbyPeriod τ t)) 0
          ((NormedSpace.fromTangentSpace (0 : ℂ)).symm 1))) 0 :=
  hasDerivAt_nativeRelativePeriodCurve_nativeDerivative τ₀
    (originalGenusOnePeriodCoordinates τ₀) τ

/-- The existing positive Hermitian core on each original complex tangent fibre. -/
abbrev canonicalPeriodHermitianCore (τ₀ : ℍ)
    (q : TeichmullerSpace.{0, 0} (normalizedClosedTorus τ₀)) :=
  nativePeriodHermitianCore τ₀ (originalGenusOnePeriodCoordinates τ₀) q

/-- The full original torus integral equals the actual native Hermitian data. -/
theorem canonicalPeriodHermitianCore_integral (τ₀ τ : ℍ) :
    letI := canonicalPeriodChartedSpace τ₀
    ∀ v w : TangentSpace 𝓘(ℂ, ℂ)
        (normalizedFamilyPoint τ₀ (nearbyPeriod τ (0 : ℂ))),
      (canonicalPeriodHermitianCore τ₀
        (normalizedFamilyPoint τ₀ (nearbyPeriod τ (0 : ℂ)))).inner w v =
      torusAtlasBeltramiPairing τ
        (BeltramiDifferential.toTensor (canonicalPeriodBeltramiRepresentative τ₀ τ v))
        (BeltramiDifferential.toTensor (canonicalPeriodBeltramiRepresentative τ₀ τ w)) :=
  nativePeriodHermitianCore_integral τ₀ (originalGenusOnePeriodCoordinates τ₀) τ

/-- The coefficient is `1 / (4 Im(τ)^2)` in the actual native complex basis. -/
theorem canonicalPeriodHermitianCore_basis (τ₀ τ : ℍ) :
    letI := canonicalPeriodChartedSpace τ₀
    let q₀ := normalizedFamilyPoint τ₀ (nearbyPeriod τ (0 : ℂ))
    (canonicalPeriodHermitianCore τ₀ q₀).inner
      (canonicalPeriodTangentBasis τ₀ q₀ 0)
      (canonicalPeriodTangentBasis τ₀ q₀ 0) = ((1 / (4 * τ.im ^ 2) : ℝ) : ℂ) :=
  nativePeriodHermitianCore_basis τ₀ (originalGenusOnePeriodCoordinates τ₀) τ

/-- The Hermitian coefficients are smooth in the same original period frame. -/
theorem contMDiff_canonicalPeriodHermitianCore_coordinates (τ₀ : ℍ) (u v : ℂ) :
    letI := canonicalPeriodChartedSpace τ₀
    letI := canonicalPeriod_isRealManifold τ₀
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun q : TeichmullerSpace.{0, 0} (normalizedClosedTorus τ₀) =>
        (canonicalPeriodHermitianCore τ₀ q).inner
          ((canonicalPeriodTangentCoordinateEquiv τ₀ q).symm v)
          ((canonicalPeriodTangentCoordinateEquiv τ₀ q).symm u)) :=
  contMDiff_nativePeriodHermitianCore_coordinates τ₀
    (originalGenusOnePeriodCoordinates τ₀) u v

/-- The existing native real tensor, with no unproved period premise. -/
abbrev canonicalPeriodRealTensor (τ₀ : ℍ)
    (q : TeichmullerSpace.{0, 0} (normalizedClosedTorus τ₀)) :=
  nativePeriodRealTensor τ₀ (originalGenusOnePeriodCoordinates τ₀) q

/-- The existing native fundamental form, with no unproved period premise. -/
abbrev canonicalPeriodFundamentalForm (τ₀ : ℍ)
    (q : TeichmullerSpace.{0, 0} (normalizedClosedTorus τ₀)) :=
  nativePeriodFundamentalForm τ₀ (originalGenusOnePeriodCoordinates τ₀) q

/-- Both original fibre families are smooth in the actual period atlas. -/
theorem contMDiff_canonicalPeriodRealTensor_and_fundamentalForm (τ₀ : ℍ) :
    letI := canonicalPeriodChartedSpace τ₀
    letI := canonicalPeriod_isRealManifold τ₀
    ContMDiff 𝓘(ℝ, ℂ) (ModelWithCorners.prod 𝓘(ℝ, ℂ)
        𝓘(ℝ, ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) ∞
      (fun q : TeichmullerSpace.{0, 0} (normalizedClosedTorus τ₀) =>
        TotalSpace.mk' (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) q (canonicalPeriodRealTensor τ₀ q)) ∧
    ContMDiff 𝓘(ℝ, ℂ) (ModelWithCorners.prod 𝓘(ℝ, ℂ)
        𝓘(ℝ, ℂ [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun q : TeichmullerSpace.{0, 0} (normalizedClosedTorus τ₀) =>
        TotalSpace.mk' (ℂ [⋀^Fin 2]→L[ℝ] ℝ) q (canonicalPeriodFundamentalForm τ₀ q)) :=
  contMDiff_nativePeriodRealTensor_and_fundamentalForm τ₀
    (originalGenusOnePeriodCoordinates τ₀)

/-- An actual smooth Riemannian metric supplied by the existing native constructor. -/
def canonicalPeriodSmoothRealMetric (τ₀ : ℍ) :
    letI := canonicalPeriodChartedSpace τ₀
    letI := canonicalPeriod_isRealManifold τ₀
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      (fun q : TeichmullerSpace.{0, 0} (normalizedClosedTorus τ₀) =>
        TangentSpace 𝓘(ℝ, ℂ) q) :=
  (exists_nativePeriodSmoothRealMetric τ₀ (originalGenusOnePeriodCoordinates τ₀)).choose

/-- The chosen smooth metric has exactly the existing original real tensor. -/
theorem canonicalPeriodSmoothRealMetric_inner (τ₀ : ℍ) :
    letI := canonicalPeriodChartedSpace τ₀
    letI := canonicalPeriod_isRealManifold τ₀
    ∀ (q : TeichmullerSpace.{0, 0} (normalizedClosedTorus τ₀))
        (v w : TangentSpace 𝓘(ℝ, ℂ) q),
      (canonicalPeriodSmoothRealMetric τ₀).inner q v w = canonicalPeriodRealTensor τ₀ q v w :=
  (exists_nativePeriodSmoothRealMetric τ₀
    (originalGenusOnePeriodCoordinates τ₀)).choose_spec

/-- The actual real tensor is twice the Hermitian real part, and its line element
and fundamental form have the English normalization on the same tangent fibre. -/
theorem canonicalPeriodRealTensor_form_at_period (τ₀ τ : ℍ) :
    letI := canonicalPeriodChartedSpace τ₀
    let q₀ := normalizedFamilyPoint τ₀ (nearbyPeriod τ (0 : ℂ))
    let dτ : TangentSpace 𝓘(ℝ, ℂ) q₀ → ℂ := fun v =>
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (canonicalPeriodChart τ₀ q₀))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (canonicalPeriodChart τ₀) q₀ v)
    ∀ v w : TangentSpace 𝓘(ℝ, ℂ) q₀,
      canonicalPeriodRealTensor τ₀ q₀ v w =
        2 * ((canonicalPeriodHermitianCore τ₀ q₀).inner
          ((canonicalPeriodTangentCoordinateEquiv τ₀ q₀).symm (dτ w))
          ((canonicalPeriodTangentCoordinateEquiv τ₀ q₀).symm (dτ v))).re ∧
      canonicalPeriodRealTensor τ₀ q₀ v v = ‖dτ v‖ ^ 2 / (2 * τ.im ^ 2) ∧
      canonicalPeriodFundamentalForm τ₀ q₀ ![v, w] =
        parameterTensor τ (Complex.I * dτ v) (dτ w) ∧
      canonicalPeriodFundamentalForm τ₀ q₀ ![v, w] =
        fderiv ℝ parameterTwist (τ : ℂ) (dτ v) * fderiv ℝ parameterLength (τ : ℂ) (dτ w) -
        fderiv ℝ parameterTwist (τ : ℂ) (dτ w) * fderiv ℝ parameterLength (τ : ℂ) (dτ v) :=
  nativePeriodRealTensor_form_at_period τ₀ (originalGenusOnePeriodCoordinates τ₀) τ

/-- The actual real fundamental form has the positive complex wedge coefficient. -/
theorem canonicalPeriodFundamentalForm_complex_coefficient (τ₀ τ : ℍ) :
    letI := canonicalPeriodChartedSpace τ₀
    let q₀ := normalizedFamilyPoint τ₀ (nearbyPeriod τ (0 : ℂ))
    let dτ : TangentSpace 𝓘(ℝ, ℂ) q₀ → ℂ := fun v =>
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (canonicalPeriodChart τ₀ q₀))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (canonicalPeriodChart τ₀) q₀ v)
    ∀ v w : TangentSpace 𝓘(ℝ, ℂ) q₀,
      ((canonicalPeriodFundamentalForm τ₀ q₀ ![v, w] : ℝ) : ℂ) =
        Complex.I / (4 * (τ.im : ℂ) ^ 2) *
          (dτ v * conj (dτ w) - dτ w * conj (dτ v)) :=
  nativePeriodFundamentalForm_complex_coefficient τ₀
    (originalGenusOnePeriodCoordinates τ₀) τ

end LowDimensionalTopology.Geometry.Teichmuller.GenusOne
