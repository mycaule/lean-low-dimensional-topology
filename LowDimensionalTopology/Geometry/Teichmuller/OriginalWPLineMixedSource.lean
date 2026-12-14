module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicMixedCoefficientConjugate
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicMixedThreeTermPairing
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPBaseSourceSameHalfValues
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPThreeGroupNormalization

/-!
# The actual mixed coefficient on an original harmonic line

The ordinary first term and the two completed principal-value pairings
have separate integrable densities on the original coefficient cylinder.
Their exact grouped values identify the original mixed coefficient with
the full native source kernel, including its squared-pi insertion factor.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter Topology
open scoped UpperHalfPlane ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport WeilPetersson
open HarmonicFirstVariation LiZhongQC

private instance lineMixedSourceFlat_sigmaFinite : SigmaFinite flatArea := by
  apply SigmaFinite.of_map flatArea UpperHalfPlane.measurableEmbedding_coe.measurable.aemeasurable
  rw [map_flat_coe]
  infer_instance

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : IsFuchsian Γ) (hfree : ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})

local notation "I" => Fin (3 * g - 3)
local notation "E" => I → ℂ
local notation "q" => nativeWeilPeterssonHarmonicFrame R hp hg hgenus hΓ
local notation "h" => nativeWeilPeterssonLocalCoefficient
  R hp hg hgenus hΓ hfree hsmooth (basePoint R)
local notation "μ" => nativeWeilPeterssonSourceDirection R hp hg hgenus hΓ hfree hsmooth

/-- The actual scalar line mixed Hessian equals the original full source
integral. The ordinary first term, ordered second principal values, and
independent third principal values enter through their separate L1 proofs;
the conformal commutator input remains explicit. -/
theorem nativeWeilPeterssonLocalCoefficient_line_mixed_source_integral
    (hWP : Unproved.Teichmuller.WeilPeterssonLocalCoefficientSmoothness
      R hp hg hgenus hΓ hfree hsmooth)
    (hcomm : LowDimensionalTopology.Unproved.Quasiconformal.ConformalCauchyCommutatorDifferentiation)
    (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    (hcompact : IsCompact (closure F))
    (P₀ : Fuchsian.HalfPlaneFuchsianGroup
      ((deformedGroup hΓ (zeroCoefficient Γ)).map Hyperbolic.realSLMobius))
    (hF₀ : Fuchsian.IsHalfPlaneFundamentalRegion P₀ F) (j k : I) (w : E) :
    dz (fun s : ℂ => dzbar (fun u : ℂ => h j k (u • w)) s) 0 =
      (12 / (Real.pi : ℂ) ^ 5) * ∫ ζ in F, ∫ z : ℍ,
        SourceKernel.four (μ (zeroCoefficient Γ) P₀ F hF₀ (Pi.single j 1))
          (μ (zeroCoefficient Γ) P₀ F hF₀ (Pi.single k 1))
          (μ (zeroCoefficient Γ) P₀ F hF₀ w) (μ (zeroCoefficient Γ) P₀ F hF₀ w)
          ζ z ∂flatArea ∂flatArea := by
  classical
  let Q : HolomorphicQuadraticDifferential R.toRiemannAtlas := ∑ i : I, conj (w i) • q i
  let cj := NativeHarmonicBeltrami.coefficient R p (q j)
  let ck := NativeHarmonicBeltrami.coefficient R p (q k)
  let cQ := NativeHarmonicBeltrami.coefficient R p Q
  let ν : Measure (ℍ × ℍ) := (flatArea.restrict F).prod flatArea
  let B₁ : ℍ × ℍ → ℂ := fun a => conj (harmonicPlane R p (q k) a.1) *
    (harmonicPlane R p (q j) a.2 * conj (canonicalMixedFirstKernelTerm R p Q a.1 a.2))
  let B₂ := canonicalMixedSecondCompletedPairingDensity R p Q (q j) (q k)
  let B₃ := canonicalMixedThirdCompletedPairingDensity R p Q (q j) (q k)
  let G₁ : ℍ × ℍ → ℂ := fun a => SourceKernel.sesquilinear cj ck a.1 a.2 *
    conj (SourceKernel.sesquilinear cQ cQ a.1 a.2)
  let G₂ : ℍ × ℍ → ℂ := fun a => SourceKernel.bilinear cj cQ a.1 a.2 *
    conj (SourceKernel.bilinear ck cQ a.1 a.2)
  let G₃ : ℍ × ℍ → ℂ := fun a => SourceKernel.bilinear cj cQ a.1 a.2 *
    conj (SourceKernel.bilinear cQ ck a.1 a.2)
  let G : ℍ × ℍ → ℂ := fun a => (G₁ a + G₂ a) + G₃ a
  let I₁ : ℂ := ∫ ξ in F, ∫ η : ℍ, B₁ (ξ, η) ∂flatArea ∂flatArea
  let I₂ : ℂ := ∫ ξ in F, ∫ η : ℍ, B₂ (ξ, η) ∂flatArea ∂flatArea
  let I₃ : ℂ := ∫ ξ in F, ∫ η : ℍ, B₃ (ξ, η) ∂flatArea ∂flatArea
  let J₁ : ℂ := ∫ ζ in F, ∫ z : ℍ, G₁ (ζ, z) ∂flatArea ∂flatArea
  let J₂ : ℂ := ∫ ζ in F, ∫ z : ℍ, G₂ (ζ, z) ∂flatArea ∂flatArea
  let J₃ : ℂ := ∫ ζ in F, ∫ z : ℍ, G₃ (ζ, z) ∂flatArea ∂flatArea
  have hFirst := canonicalMixedFirstKernelTerm_original_pairing_grouped
    R p hp P F hF (q j) (q k) Q
  have hSecond := nativeWeilPeterssonBaseFrame_second_pairing_integral
    R hp hg hgenus hΓ hfree hsmooth P F hF P₀ hF₀ hcomm j k w
  have hThird := nativeWeilPeterssonBaseFrame_third_pairing_integral
    R hp hg hgenus hΓ hfree hsmooth P F hF P₀ hF₀ j k w
  have hB₁ : Integrable B₁ ν := hFirst.2.1
  have hB₂ : Integrable B₂ ν := hSecond.1
  have hB₃ : Integrable B₃ ν := hThird.1
  have hG₁ : Integrable G₁ ν := hFirst.2.2.2.1
  have hG₂ : Integrable G₂ ν := hSecond.2.1
  have hG₃ : Integrable G₃ ν := hThird.2.1
  have hG : Integrable G ν := (hG₁.add hG₂).add hG₃
  have hSplit := canonicalMixedKernelThreeTerms_original_conjugate_pairing_integral_add
    R p Q (q j) (q k) F hB₁ hB₂ hB₃
  have hSplitValue :
      (∫ ξ in F, ∫ η : ℍ, conj (harmonicPlane R p (q k) ξ) *
        harmonicPlane R p (q j) η * conj (canonicalMixedKernelThreeTerms R p Q ξ η)
          ∂flatArea ∂flatArea) = (I₁ + I₂) + I₃ := hSplit.2
  have hMetric : dz (fun s : ℂ => dzbar (fun u : ℂ => h j k (u • w)) s) 0 =
      (24 / (Real.pi : ℂ) ^ 3) * ∫ ξ in F, conj (harmonicPlane R p (q k) ξ) *
        (∫ η : ℍ, harmonicPlane R p (q j) η *
          conj (canonicalMixedKernelThreeTerms R p Q ξ η) ∂flatArea) ∂flatArea :=
    (nativeWeilPeterssonLocalCoefficient_line_mixed_conjugate_integral
      R hp hg hgenus hΓ hfree hsmooth hWP hcomm P F hF hcompact j k w).2.2
  have hPull :
      (∫ ξ in F, conj (harmonicPlane R p (q k) ξ) *
        (∫ η : ℍ, harmonicPlane R p (q j) η *
          conj (canonicalMixedKernelThreeTerms R p Q ξ η) ∂flatArea) ∂flatArea) =
      ∫ ξ in F, ∫ η : ℍ, conj (harmonicPlane R p (q k) ξ) *
        harmonicPlane R p (q j) η * conj (canonicalMixedKernelThreeTerms R p Q ξ η)
          ∂flatArea ∂flatArea := by
    apply integral_congr_ae
    exact Eventually.of_forall fun ξ => by
      change conj (harmonicPlane R p (q k) ξ) *
          (∫ η : ℍ, harmonicPlane R p (q j) η *
            conj (canonicalMixedKernelThreeTerms R p Q ξ η) ∂flatArea) =
        ∫ η : ℍ, conj (harmonicPlane R p (q k) ξ) * harmonicPlane R p (q j) η *
          conj (canonicalMixedKernelThreeTerms R p Q ξ η) ∂flatArea
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun η => by ring
  have hMetricSum : dz (fun s : ℂ => dzbar (fun u : ℂ => h j k (u • w)) s) 0 =
      (24 / (Real.pi : ℂ) ^ 3) * ((I₁ + I₂) + I₃) := by
    rw [hMetric, hPull, hSplitValue]
  have hFirstPull : I₁ = ∫ ξ in F, conj (harmonicPlane R p (q k) ξ) *
      (∫ η : ℍ, harmonicPlane R p (q j) η *
        conj (canonicalMixedFirstKernelTerm R p Q ξ η) ∂flatArea) ∂flatArea := by
    apply integral_congr_ae
    exact Eventually.of_forall fun ξ => by
      change (∫ η : ℍ, conj (harmonicPlane R p (q k) ξ) *
          (harmonicPlane R p (q j) η * conj (canonicalMixedFirstKernelTerm R p Q ξ η))
            ∂flatArea) =
        conj (harmonicPlane R p (q k) ξ) * ∫ η : ℍ, harmonicPlane R p (q j) η *
          conj (canonicalMixedFirstKernelTerm R p Q ξ η) ∂flatArea
      exact integral_const_mul _ _
  have hFirstPi : (Real.pi : ℂ) ^ 2 * I₁ = J₁ := by
    rw [hFirstPull]
    exact hFirst.2.2.2.2
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hFirstValue : I₁ = ((Real.pi : ℂ) ^ 2)⁻¹ * J₁ := by
    rw [← hFirstPi]
    field_simp [hπ]
  have hSecondValue : I₂ = ((Real.pi : ℂ) ^ 2)⁻¹ * J₂ := hSecond.2.2
  have hThirdValue : I₃ = ((Real.pi : ℂ) ^ 2)⁻¹ * J₃ := hThird.2.2
  have hGroupedSum : (∫ ζ in F, ∫ z : ℍ, G (ζ, z) ∂flatArea ∂flatArea) =
      (J₁ + J₂) + J₃ := by
    calc
      _ = ∫ a : ℍ × ℍ, G a ∂ν := (integral_prod G hG).symm
      _ = (∫ a : ℍ × ℍ, G₁ a + G₂ a ∂ν) + ∫ a : ℍ × ℍ, G₃ a ∂ν :=
        integral_add (hG₁.add hG₂) hG₃
      _ = ((∫ a : ℍ × ℍ, G₁ a ∂ν) + ∫ a : ℍ × ℍ, G₂ a ∂ν) +
          ∫ a : ℍ × ℍ, G₃ a ∂ν :=
        congrArg (fun z : ℂ => z + ∫ a : ℍ × ℍ, G₃ a ∂ν) (integral_add hG₁ hG₂)
      _ = _ := congrArg₂ (fun a b : ℂ => a + b)
        (congrArg₂ (fun a b : ℂ => a + b) (integral_prod G₁ hG₁) (integral_prod G₂ hG₂))
        (integral_prod G₃ hG₃)
  have hMetricGrouped : dz (fun s : ℂ => dzbar (fun u : ℂ => h j k (u • w)) s) 0 =
      (24 / (Real.pi : ℂ) ^ 5) * ∫ ζ in F, ∫ z : ℍ, G (ζ, z) ∂flatArea ∂flatArea := by
    rw [hMetricSum, hFirstValue, hSecondValue, hThirdValue, hGroupedSum]
    field_simp [hπ]
  have hj := nativeWeilPeterssonSourceDirection_zeroCoefficient_frame_ae
    R hp hg hgenus hΓ hfree hsmooth P F hF P₀ hF₀ j
  have hk := nativeWeilPeterssonSourceDirection_zeroCoefficient_frame_ae
    R hp hg hgenus hΓ hfree hsmooth P F hF P₀ hF₀ k
  have hw := nativeWeilPeterssonSourceDirection_zeroCoefficient_line_ae
    R hp hg hgenus hΓ hfree hsmooth P F hF P₀ hF₀ w
  simp only [harmonicPlane_eq_coefficient] at hj hk hw
  let D : ℍ → ℍ → ℂ := fun ζ z =>
    SourceKernel.sesquilinear (μ (zeroCoefficient Γ) P₀ F hF₀ (Pi.single j 1))
        (μ (zeroCoefficient Γ) P₀ F hF₀ (Pi.single k 1)) ζ z *
      conj (SourceKernel.sesquilinear (μ (zeroCoefficient Γ) P₀ F hF₀ w)
        (μ (zeroCoefficient Γ) P₀ F hF₀ w) ζ z) +
    SourceKernel.bilinear (μ (zeroCoefficient Γ) P₀ F hF₀ (Pi.single j 1))
        (μ (zeroCoefficient Γ) P₀ F hF₀ w) ζ z *
      conj (SourceKernel.bilinear (μ (zeroCoefficient Γ) P₀ F hF₀ (Pi.single k 1))
          (μ (zeroCoefficient Γ) P₀ F hF₀ w) ζ z +
        SourceKernel.bilinear (μ (zeroCoefficient Γ) P₀ F hF₀ w)
          (μ (zeroCoefficient Γ) P₀ F hF₀ (Pi.single k 1)) ζ z)
  have hD (ζ z : ℍ) : D ζ z = G (ζ, z) := by
    dsimp only [D, G, G₁, G₂, G₃, cj, ck, cQ]
    rw [SourceKernel.sesquilinear_eq_of_aeEq hj hk,
      SourceKernel.sesquilinear_eq_of_aeEq hw hw,
      SourceKernel.bilinear_eq_of_aeEq hj hw,
      SourceKernel.bilinear_eq_of_aeEq hk hw,
      SourceKernel.bilinear_eq_of_aeEq hw hk]
    simp only [map_add]
    ring
  have hDIntegral : (∫ ζ in F, ∫ z : ℍ, D ζ z ∂flatArea ∂flatArea) =
      ∫ ζ in F, ∫ z : ℍ, G (ζ, z) ∂flatArea ∂flatArea :=
    integral_congr_ae (Eventually.of_forall fun ζ =>
      integral_congr_ae (Eventually.of_forall fun z => hD ζ z))
  have hNormalized :
      (24 / (Real.pi : ℂ) ^ 5) * (∫ ζ in F, ∫ z : ℍ, D ζ z ∂flatArea ∂flatArea) =
      (12 / (Real.pi : ℂ) ^ 5) * ∫ ζ in F, ∫ z : ℍ,
        SourceKernel.four (μ (zeroCoefficient Γ) P₀ F hF₀ (Pi.single j 1))
          (μ (zeroCoefficient Γ) P₀ F hF₀ (Pi.single k 1))
          (μ (zeroCoefficient Γ) P₀ F hF₀ w) (μ (zeroCoefficient Γ) P₀ F hF₀ w)
          ζ z ∂flatArea ∂flatArea :=
    (nativeWeilPetersson_three_groups_integral_eq_half_four
      R hp hg hgenus hΓ hfree hsmooth (zeroCoefficient Γ) P₀ F hF₀
      (Pi.single j 1) (Pi.single k 1) w w).2.2
  rw [hDIntegral] at hNormalized
  exact hMetricGrouped.trans hNormalized

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
