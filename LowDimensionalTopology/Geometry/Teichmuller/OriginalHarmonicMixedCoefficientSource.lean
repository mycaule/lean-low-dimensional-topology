module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicMixedKernelSource
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicPhysicalMixedParameters

/-!
# The three ordered terms in the actual native coefficient integral

The actual finite mixed inner derivative and compact fundamental-region
outer derivative consume the joint almost-everywhere source identity.
The original native coefficient, harmonic frame, and deformation line are
retained throughout.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Filter MeasureTheory Topology
open scoped ComplexConjugate UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami LiZhongQC WeilPetersson HarmonicFirstVariation

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) (hΓ : IsFuchsian Γ)
    (hfree : ActsFreely Γ) (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})

local notation "I" => Fin (3 * g - 3)
local notation "E" => I → ℂ
local notation "q" => nativeWeilPeterssonHarmonicFrame R hp hg hgenus hΓ
local notation "h" => nativeWeilPeterssonLocalCoefficient
  R hp hg hgenus hΓ hfree hsmooth (basePoint R)

/-- The original coefficient has its mixed line derivative expressed by the
three ordered terms with factor 24/pi³. Inner integrability holds on the same
full-measure set used by the genuine fundamental-region outer integral. -/
theorem nativeWeilPeterssonLocalCoefficient_line_mixed_three_term_integral
    (hcomm : LowDimensionalTopology.Unproved.Quasiconformal.ConformalCauchyCommutatorDifferentiation)
    (P₀ : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P₀ F)
    (hcompact : IsCompact (closure F)) (j k : I) (v : E) :
    let Q := ∑ i, conj (v i) • q i
    let T := fun x z : ℍ => conj (harmonicPlane R p (q k) z) *
      canonicalMixedKernelThreeTerms R p Q x z
    (∀ᵐ x : ℍ ∂flatArea.restrict F, Integrable (T x) flatArea) ∧
      IntegrableOn (fun x : ℍ => harmonicPlane R p (q j) x *
        ∫ z : ℍ, T x z ∂flatArea) F flatArea ∧
      dz (fun s : ℂ => dzbar (fun u : ℂ => h j k (u • v)) s) 0 =
        (24 / (Real.pi : ℂ) ^ 3) * ∫ x in F, harmonicPlane R p (q j) x *
          (∫ z : ℍ, T x z ∂flatArea) ∂flatArea := by
  classical
  dsimp only
  let Q := ∑ i, conj (v i) • q i
  let G := fun s t : ℂ => fun x z : ℍ =>
    canonicalBiparameterKernelIntegrand R p Q (q k) s t x z
  let M := fun x z : ℍ => deriv (fun s : ℂ => deriv (fun t : ℂ => G s t x z) 0) 0
  let B := canonicalMixedKernelThreeTermIntegrand R p Q (q k)
  let T := fun x z : ℍ => conj (harmonicPlane R p (q k) z) *
    canonicalMixedKernelThreeTerms R p Q x z
  let c : ℂ := 2 / (Real.pi : ℂ) ^ 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc : c ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero 2 hpi)
  obtain ⟨_, _, _, _, _, hMouter, hMetric⟩ :=
    nativeWeilPeterssonLocalCoefficient_line_mixed_second_integral
      R hp hg hgenus hΓ hfree hsmooth P₀ F hF hcompact j k v
  obtain ⟨_, _, hMinner⟩ :=
    nativeWeilPeterssonPulledQuadratic_line_mixed_inner
      R hp hg hgenus hΓ k v (closure F) hcompact
  have hsource := canonicalBiparameterKernelIntegrand_mixed_three_terms_joint_ae R p hcomm hp Q (q k)
  have hFae : ∀ᵐ x : ℍ ∂flatArea.restrict F, x ∈ F := ae_restrict_mem hF.1.measurableSet
  have hsection : ∀ᵐ x : ℍ ∂flatArea.restrict F, M x =ᵐ[flatArea] B x :=
    ae_restrict_of_ae hsource
  have hBinner : ∀ᵐ x : ℍ ∂flatArea.restrict F, Integrable (B x) flatArea := by
    filter_upwards [hsection, hFae] with x hx hxF
    exact ((hMinner x (subset_closure hxF)).1).congr hx
  have hOuterEq : (fun x : ℍ => harmonicPlane R p (q j) x * ∫ z : ℍ, M x z ∂flatArea)
      =ᵐ[flatArea.restrict F]
        fun x : ℍ => harmonicPlane R p (q j) x * ∫ z : ℍ, B x z ∂flatArea := by
    filter_upwards [hsection] with x hx
    exact congrArg (fun w : ℂ => harmonicPlane R p (q j) x * w) (integral_congr_ae hx)
  have hBouter : IntegrableOn
      (fun x : ℍ => harmonicPlane R p (q j) x * ∫ z : ℍ, B x z ∂flatArea) F flatArea :=
    hMouter.congr hOuterEq
  have hBT (x z : ℍ) : B x z = c * T x z := by
    dsimp only [B, c, T, canonicalMixedKernelThreeTermIntegrand]
    ring
  have hScaled (x : ℍ) :
      harmonicPlane R p (q j) x * (∫ z : ℍ, B x z ∂flatArea) =
        c * (harmonicPlane R p (q j) x * ∫ z : ℍ, T x z ∂flatArea) := by
    rw [show B x = fun z => c * T x z from funext (hBT x), integral_const_mul]
    ring
  have hTinner : ∀ᵐ x : ℍ ∂flatArea.restrict F, Integrable (T x) flatArea := by
    filter_upwards [hBinner] with x hx
    apply (hx.const_mul c⁻¹).congr
    exact Eventually.of_forall fun z => by
      change c⁻¹ * B x z = T x z
      rw [hBT x z]
      field_simp [hc]
  have hTouter : IntegrableOn
      (fun x : ℍ => harmonicPlane R p (q j) x * ∫ z : ℍ, T x z ∂flatArea) F flatArea := by
    apply (hBouter.const_mul c⁻¹).congr
    exact Eventually.of_forall fun x => by
      change c⁻¹ * (harmonicPlane R p (q j) x * ∫ z : ℍ, B x z ∂flatArea) =
        harmonicPlane R p (q j) x * ∫ z : ℍ, T x z ∂flatArea
      rw [hScaled x]
      field_simp [hc]
  refine ⟨hTinner, hTouter, ?_⟩
  calc
    dz (fun s : ℂ => dzbar (fun u : ℂ => h j k (u • v)) s) 0 =
        (12 / (Real.pi : ℂ)) * ∫ x in F, harmonicPlane R p (q j) x *
          (∫ z : ℍ, M x z ∂flatArea) ∂flatArea := hMetric
    _ = (12 / (Real.pi : ℂ)) * ∫ x in F, harmonicPlane R p (q j) x *
          (∫ z : ℍ, B x z ∂flatArea) ∂flatArea := by rw [integral_congr_ae hOuterEq]
    _ = (24 / (Real.pi : ℂ) ^ 3) * ∫ x in F, harmonicPlane R p (q j) x *
          (∫ z : ℍ, T x z ∂flatArea) ∂flatArea := by
      rw [integral_congr_ae (Eventually.of_forall hScaled), integral_const_mul]
      dsimp only [c]
      field_simp [hpi]
      ring

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
