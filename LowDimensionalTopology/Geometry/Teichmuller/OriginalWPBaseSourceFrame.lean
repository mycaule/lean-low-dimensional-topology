module

public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonBasePointIntegral
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonHarmonicVariations
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonSourceKernels

/-!
# The actual zero-coefficient source and the literal original harmonic frame

The original inverse-coordinate section gives the same base tangent as
the actual coefficient projection derivative. Its harmonic inverse is the
same ambient class, so the chosen source representative agrees almost
everywhere with the literal original harmonic coefficient.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport WeilPetersson

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})

local notation "I" => Fin (3 * g - 3)
local notation "E" => I → ℂ
local notation "TI" => 𝓘(ℂ, E)
local notation "hP" => canonicalHandleGroupPresentation g
local notation "C" => canonicalComplexChartedSpace R hg hgenus hP hΓ hfree hp hsmooth
local notation "β" => coefficientProjection R hg hgenus hP hΓ hfree hp
local notation "K" => nativeWeilPeterssonCoordinateEquiv R hp hg hgenus hΓ hfree hsmooth
local notation "L" => weightedLinearBersCoordinates R hg hgenus hP hΓ hp
local notation "q" => nativeWeilPeterssonHarmonicFrame R hp hg hgenus hΓ
local notation "ν₀" => zeroCoefficient Γ

/-- Each original coordinate source direction at the actual zero
coefficient is the literal harmonic frame coefficient almost everywhere.
The two genuine group/region data are retained; no equality of matrix-lift
subgroups or pointwise choice of an L-infinity representative is assumed. -/
theorem nativeWeilPeterssonSourceDirection_zeroCoefficient_frame_ae
    (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    (P₀ : Fuchsian.HalfPlaneFuchsianGroup
      ((deformedGroup hΓ ν₀).map Hyperbolic.realSLMobius))
    (hF₀ : Fuchsian.IsHalfPlaneFundamentalRegion P₀ F) (j : I) :
    nativeWeilPeterssonSourceDirection R hp hg hgenus hΓ hfree hsmooth
        ν₀ P₀ F hF₀ (Pi.single j 1) =ᵐ[flatArea]
      fun z : ℍ => HarmonicFirstVariation.harmonicPlane R p (q j) z := by
  let := C
  let η := NativeHarmonicBeltrami.ofQuadratic R p hp (q j)
  let v := mfderiv 𝓘(ℂ, GammaMeasurableBeltrami.Space Γ) TI β 0 η
  have hη : η = BersWeighted.ahlforsWeill ((L).symm (Pi.single j 1)) :=
    nativeWeilPeterssonHarmonicFrame_section R hp hg hgenus hΓ j
  have hmem : η ∈ NativePetersson.harmonicSubmodule R P p hp F hF := by
    rw [hη]
    exact NativePetersson.ahlforsWeill_mem_harmonicSubmodule
      R P p hp F hF ((L).symm (Pi.single j 1))
  have hK : K (basePoint R) v = Pi.single j 1 := by
    change L (canonicalBaseTangentEquiv R hg hgenus hP hΓ hfree hp hsmooth v) = _
    rw [canonicalBaseTangentEquiv_mfderiv_coefficientProjection
      R hg hgenus hP hΓ hfree hp hsmooth η,
      hη, BersWeighted.automorphicIntegralOperator_ahlforsWeill]
    exact (L).apply_symm_apply (Pi.single j 1)
  have hv : v = (K (basePoint R)).symm (Pi.single j 1) := by
    apply (K (basePoint R)).injective
    rw [hK, ContinuousLinearEquiv.apply_symm_apply]
  let BH := baseTangentHarmonicEquiv R hg hgenus hΓ hfree hp hsmooth P F hF
  have hBH : (BH ((K (basePoint R)).symm (Pi.single j 1))).val = η := by
    have h := baseTangentHarmonicEquiv_derivative R hg hgenus hΓ hfree hp hsmooth P F hF η
    change BH v = _ at h
    rw [hv] at h
    exact (congrArg Subtype.val h).trans
      ((NativePetersson.mem_harmonicSubmodule_iff R P p hp F hF η).mp hmem)
  have hzero : β (ν₀).val = basePoint R := by
    change β 0 = basePoint R
    exact coefficientProjection_zero R hg hgenus hP hΓ hfree hp
  have hamb :
      (nonzeroTangentHarmonicEquiv R hp hg hgenus hΓ hfree ν₀ P₀ F hF₀ hsmooth
        ((K (β (ν₀).val)).symm (Pi.single j 1))).val.val = η.val := by
    rw [hzero]
    exact (nonzeroTangentHarmonicEquiv_zeroCoefficient_ambient
      R hp hg hgenus hΓ hfree hsmooth P F hF P₀ hF₀
        ((K (basePoint R)).symm (Pi.single j 1))).trans (congrArg Subtype.val hBH)
  apply ae_hyperbolic_iff.mp
  change (fun z : ℍ =>
    (nonzeroTangentHarmonicEquiv R hp hg hgenus hΓ hfree ν₀ P₀ F hF₀ hsmooth
      ((K (β (ν₀).val)).symm (Pi.single j 1))).val.val z) =ᵐ[volume] _
  rw [hamb]
  simpa only [HarmonicFirstVariation.harmonicPlane_eq_coefficient] using
    NativeHarmonicBeltrami.ofQuadratic_coe_ae R p hp (q j)

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
