module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPBaseSourceFrame
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonSourceKernelAE
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPThreeGroupNormalization

/-!
# The original base harmonic frame in the complete source integrals

Almost-everywhere identification of the original tangent directions gives
exact identities of their actual kernels. The existing convergence and
three-group normalization consequently hold for the literal harmonic frame
used by the original mixed coefficient variation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter
open scoped UpperHalfPlane ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport WeilPetersson

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})

local notation "I" => Fin (3 * g - 3)
local notation "q" => nativeWeilPeterssonHarmonicFrame R hp hg hgenus hΓ
local notation "ω" => (fun (j : I) (z : ℍ) => HarmonicFirstVariation.harmonicPlane R p (q j) z)
local notation "μ" => nativeWeilPeterssonSourceDirection R hp hg hgenus hΓ hfree hsmooth

include hfree hsmooth

/-- The original zero-coefficient bilinear kernel is the actual ordered
principal-value kernel of the literal harmonic frame. -/
theorem nativeWeilPeterssonSourceBilinear_zeroCoefficient_frame
    (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    (P₀ : Fuchsian.HalfPlaneFuchsianGroup
      ((deformedGroup hΓ (zeroCoefficient Γ)).map Hyperbolic.realSLMobius))
    (hF₀ : Fuchsian.IsHalfPlaneFundamentalRegion P₀ F)
    (j k : I) (ζ z : ℍ) :
    SourceKernel.bilinear (μ (zeroCoefficient Γ) P₀ F hF₀ (Pi.single j 1))
        (μ (zeroCoefficient Γ) P₀ F hF₀ (Pi.single k 1)) ζ z =
      SourceKernel.bilinear (ω j) (ω k) ζ z := by
  exact SourceKernel.bilinear_eq_of_aeEq
    (nativeWeilPeterssonSourceDirection_zeroCoefficient_frame_ae
      R hp hg hgenus hΓ hfree hsmooth P F hF P₀ hF₀ j)
    (nativeWeilPeterssonSourceDirection_zeroCoefficient_frame_ae
      R hp hg hgenus hΓ hfree hsmooth P F hF P₀ hF₀ k) ζ z

/-- The corrected mixed kernel has the same literal original frame inputs. -/
theorem nativeWeilPeterssonSourceSesquilinear_zeroCoefficient_frame
    (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    (P₀ : Fuchsian.HalfPlaneFuchsianGroup
      ((deformedGroup hΓ (zeroCoefficient Γ)).map Hyperbolic.realSLMobius))
    (hF₀ : Fuchsian.IsHalfPlaneFundamentalRegion P₀ F)
    (j k : I) (ζ z : ℍ) :
    SourceKernel.sesquilinear (μ (zeroCoefficient Γ) P₀ F hF₀ (Pi.single j 1))
        (μ (zeroCoefficient Γ) P₀ F hF₀ (Pi.single k 1)) ζ z =
      SourceKernel.sesquilinear (ω j) (ω k) ζ z := by
  exact SourceKernel.sesquilinear_eq_of_aeEq
    (nativeWeilPeterssonSourceDirection_zeroCoefficient_frame_ae
      R hp hg hgenus hΓ hfree hsmooth P F hF P₀ hF₀ j)
    (nativeWeilPeterssonSourceDirection_zeroCoefficient_frame_ae
      R hp hg hgenus hΓ hfree hsmooth P F hF P₀ hF₀ k) ζ z

/-- The full native source kernel at the base point uses precisely the
original four harmonic coefficient functions. -/
theorem nativeWeilPeterssonSourceFour_zeroCoefficient_frame
    (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    (P₀ : Fuchsian.HalfPlaneFuchsianGroup
      ((deformedGroup hΓ (zeroCoefficient Γ)).map Hyperbolic.realSLMobius))
    (hF₀ : Fuchsian.IsHalfPlaneFundamentalRegion P₀ F)
    (j k l m : I) (ζ z : ℍ) :
    SourceKernel.four (μ (zeroCoefficient Γ) P₀ F hF₀ (Pi.single j 1))
        (μ (zeroCoefficient Γ) P₀ F hF₀ (Pi.single k 1))
        (μ (zeroCoefficient Γ) P₀ F hF₀ (Pi.single l 1))
        (μ (zeroCoefficient Γ) P₀ F hF₀ (Pi.single m 1)) ζ z =
      SourceKernel.four (ω j) (ω k) (ω l) (ω m) ζ z := by
  simp only [SourceKernel.four,
    nativeWeilPeterssonSourceBilinear_zeroCoefficient_frame
      R hp hg hgenus hΓ hfree hsmooth P F hF P₀ hF₀,
    nativeWeilPeterssonSourceSesquilinear_zeroCoefficient_frame
      R hp hg hgenus hΓ hfree hsmooth P F hF P₀ hF₀]

/-- Both original full-four integrals converge for the literal harmonic
coordinate frame on every genuine original region. -/
theorem nativeWeilPeterssonBaseFrame_four_integrable
    (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    (P₀ : Fuchsian.HalfPlaneFuchsianGroup
      ((deformedGroup hΓ (zeroCoefficient Γ)).map Hyperbolic.realSLMobius))
    (hF₀ : Fuchsian.IsHalfPlaneFundamentalRegion P₀ F) (j k l m : I) :
    (∀ ζ : ℍ, Integrable (SourceKernel.four (ω j) (ω k) (ω l) (ω m) ζ) flatArea) ∧
      IntegrableOn (fun ζ => ∫ z : ℍ,
        SourceKernel.four (ω j) (ω k) (ω l) (ω m) ζ z ∂flatArea) F flatArea := by
  have hkernel : SourceKernel.four (μ (zeroCoefficient Γ) P₀ F hF₀ (Pi.single j 1))
      (μ (zeroCoefficient Γ) P₀ F hF₀ (Pi.single k 1))
      (μ (zeroCoefficient Γ) P₀ F hF₀ (Pi.single l 1))
      (μ (zeroCoefficient Γ) P₀ F hF₀ (Pi.single m 1)) =
        SourceKernel.four (ω j) (ω k) (ω l) (ω m) := by
    funext ζ z
    exact nativeWeilPeterssonSourceFour_zeroCoefficient_frame
      R hp hg hgenus hΓ hfree hsmooth P F hF P₀ hF₀ j k l m ζ z
  simpa only [hkernel] using nativeWeilPetersson_four_integrable
    R hp hg hgenus hΓ hfree hsmooth (zeroCoefficient Γ) P₀ F hF₀
    (Pi.single j 1) (Pi.single k 1) (Pi.single l 1) (Pi.single m 1)

/-- The literal original three-group integral has the original factor
twenty-four, equal to factor twelve times the full-four integral. -/
theorem nativeWeilPeterssonBaseFrame_three_groups_integral_eq_half_four
    (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    (P₀ : Fuchsian.HalfPlaneFuchsianGroup
      ((deformedGroup hΓ (zeroCoefficient Γ)).map Hyperbolic.realSLMobius))
    (hF₀ : Fuchsian.IsHalfPlaneFundamentalRegion P₀ F)
    (j k l m : I) :
    let D : ℍ → ℍ → ℂ := fun ζ z =>
      SourceKernel.sesquilinear (ω j) (ω k) ζ z *
          conj (SourceKernel.sesquilinear (ω m) (ω l) ζ z) +
        SourceKernel.bilinear (ω j) (ω l) ζ z *
          conj (SourceKernel.bilinear (ω k) (ω m) ζ z +
            SourceKernel.bilinear (ω m) (ω k) ζ z)
    (∀ᵐ ζ : ℍ ∂flatArea.restrict F, Integrable (D ζ) flatArea) ∧
      IntegrableOn (fun ζ => ∫ z : ℍ, D ζ z ∂flatArea) F flatArea ∧
      (24 / (Real.pi : ℂ) ^ 5) * (∫ ζ in F, ∫ z : ℍ, D ζ z ∂flatArea ∂flatArea) =
        (12 / (Real.pi : ℂ) ^ 5) * (∫ ζ in F, ∫ z : ℍ,
          SourceKernel.four (ω j) (ω k) (ω l) (ω m) ζ z ∂flatArea ∂flatArea) := by
  simpa only [nativeWeilPeterssonSourceBilinear_zeroCoefficient_frame
      R hp hg hgenus hΓ hfree hsmooth P F hF P₀ hF₀,
    nativeWeilPeterssonSourceSesquilinear_zeroCoefficient_frame
      R hp hg hgenus hΓ hfree hsmooth P F hF P₀ hF₀,
    nativeWeilPeterssonSourceFour_zeroCoefficient_frame
      R hp hg hgenus hΓ hfree hsmooth P F hF P₀ hF₀] using
    nativeWeilPetersson_three_groups_integral_eq_half_four
      R hp hg hgenus hΓ hfree hsmooth (zeroCoefficient Γ) P₀ F hF₀
      (Pi.single j 1) (Pi.single k 1) (Pi.single l 1) (Pi.single m 1)

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
