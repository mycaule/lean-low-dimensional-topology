module

public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonKernelSquareIntegrals
public import LowDimensionalTopology.Geometry.Teichmuller.DeformedReferenceHarmonicAmbient
public import LowDimensionalTopology.Geometry.Fuchsian.FundamentalDomain.HalfPlaneMeasure
public import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# The same full source integral on two genuine fundamental regions

The ordinary mixed kernel and the genuine principal-value bilinear kernel
have their actual deck covariance. Squared heights turn their full source
row into a hyperbolically invariant density, so the existing fundamental-domain
integral theorem transfers the same integral between two genuine regions.
The original native square-integral bounds supply convergence on both regions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter Topology
open scoped UpperHalfPlane ComplexConjugate ENNReal Manifold ContDiff Pointwise

namespace LowDimensionalTopology.Geometry.Teichmuller.WeilPetersson.SourceKernel

open GammaMeasurableBeltrami LiZhongQC

private theorem source_region_height_cancel (f : ℍ → ℂ) (z : ℍ) :
    (hyperbolicDensity z).toReal • ((z.im : ℂ) ^ 2 * f z) = f z := by
  simp only [hyperbolicDensity, ENNReal.coe_toReal, NNReal.coe_pow,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_mk, Complex.real_smul]
  push_cast
  field_simp [z.im_ne_zero]

private theorem source_region_flat_integral_to_height (f : ℍ → ℂ) :
    (∫ z : ℍ, f z ∂flatArea) = ∫ z : ℍ, (z.im : ℂ) ^ 2 * f z ∂volume := by
  change _ = ∫ z : ℍ, (z.im : ℂ) ^ 2 * f z ∂(flatArea.withDensity hyperbolicDensity)
  rw [integral_withDensity_eq_integral_toReal_smul measurable_hyperbolicDensity
    (Eventually.of_forall fun z => by simp [hyperbolicDensity])]
  exact integral_congr_ae (Eventually.of_forall fun z => (source_region_height_cancel f z).symm)

private def source_region_flat_jacobian (γ : Deck) (z : ℍ) : ℂ :=
  ((denominator γ z * conj (denominator γ z)) ^ 2)⁻¹

private theorem source_region_height_square (γ : Deck) (z : ℍ) :
    ((γ • z : ℍ).im : ℂ) ^ 2 = (z.im : ℂ) ^ 2 * source_region_flat_jacobian γ z := by
  have him : (γ • z : ℍ).im = z.im / Complex.normSq (denominator γ z) := by
    simp [MulAction.compHom_smul_def, UpperHalfPlane.im_smul_eq_div_normSq,
      Matrix.SpecialLinearGroup.det_mapGL, UpperHalfPlane.denom, denominator]
  have hcomplex : ((γ • z : ℍ).im : ℂ) =
      (z.im : ℂ) / (denominator γ z * conj (denominator γ z)) := by
    rw [Complex.mul_conj]
    exact_mod_cast him
  rw [hcomplex]
  change ((z.im : ℂ) / (denominator γ z * conj (denominator γ z))) ^ 2 =
    (z.im : ℂ) ^ 2 / (denominator γ z * conj (denominator γ z)) ^ 2
  exact div_pow _ _ 2

private theorem source_region_flat_integral_comp (γ : Deck) (f : ℍ → ℂ) :
    (∫ z : ℍ, f z ∂flatArea) =
      ∫ z : ℍ, f (γ • z) * source_region_flat_jacobian γ z ∂flatArea := by
  calc
    _ = ∫ z : ℍ, (z.im : ℂ) ^ 2 * f z ∂volume := source_region_flat_integral_to_height f
    _ = ∫ z : ℍ, ((γ • z : ℍ).im : ℂ) ^ 2 * f (γ • z) ∂volume :=
      ((measurePreserving_deck γ).integral_comp
        (Homeomorph.smul γ).measurableEmbedding (fun z : ℍ => (z.im : ℂ) ^ 2 * f z)).symm
    _ = ∫ z : ℍ, (z.im : ℂ) ^ 2 *
        (f (γ • z) * source_region_flat_jacobian γ z) ∂volume := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        change ((γ • z : ℍ).im : ℂ) ^ 2 * f (γ • z) =
          (z.im : ℂ) ^ 2 * (f (γ • z) * source_region_flat_jacobian γ z)
        rw [source_region_height_square]
        ring
    _ = _ := (source_region_flat_integral_to_height _).symm

private theorem source_region_setIntegral_to_height
    (f : ℍ → ℂ) (F : Set ℍ) (hF : MeasurableSet F) :
    (∫ z in F, f z ∂flatArea) = ∫ z in F, (z.im : ℂ) ^ 2 * f z ∂volume := by
  change _ = ∫ z in F, (z.im : ℂ) ^ 2 * f z ∂(flatArea.withDensity hyperbolicDensity)
  rw [MeasureTheory.restrict_withDensity hF hyperbolicDensity,
    integral_withDensity_eq_integral_toReal_smul measurable_hyperbolicDensity
      (Eventually.of_forall fun z => by simp [hyperbolicDensity])]
  exact integral_congr_ae (Eventually.of_forall fun z => (source_region_height_cancel f z).symm)

private theorem source_region_coefficient_deck {Γ : Subgroup Deck}
    (b : Space Γ) (γ : Deck) (hγ : γ ∈ Γ) :
    ∀ᵐ η : ℍ ∂flatArea,
      b.val (γ • η : ℍ) = b.val η * conj (denominator γ η) ^ 2 / denominator γ η ^ 2 := by
  have h := (mem_compatibleSubmodule_iff b.val).1 b.property γ hγ
  filter_upwards [ae_hyperbolic_iff.mp h] with η hη
  have hd := denominator_ne_zero γ η
  have hdc : conj (denominator γ η) ≠ 0 := by
    intro he
    apply hd
    simpa only [Complex.conj_conj, map_zero] using congrArg conj he
  unfold phase at hη
  simp only [map_pow] at hη
  field_simp [hd, hdc] at hη ⊢
  linear_combination -hη

private theorem source_region_sesquilinear_deck {Γ : Subgroup Deck}
    (b c : Space Γ) (γ : Deck) (hγ : γ ∈ Γ) (ζ z : ℍ) :
    sesquilinear (fun η => b.val η) (fun ξ => c.val ξ) (γ • ζ) (γ • z) =
      denominator γ ζ ^ 2 * conj (denominator γ z) ^ 2 *
        sesquilinear (fun η => b.val η) (fun ξ => c.val ξ) ζ z := by
  unfold sesquilinear
  rw [source_region_flat_integral_comp γ
    (fun ξ : ℍ => ∫ η : ℍ,
      sesquilinearIntegrand (fun η => b.val η) (fun ξ => c.val ξ)
        (γ • ζ) (γ • z) ξ η ∂flatArea),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [source_region_coefficient_deck c γ hγ] with ξ hξ
  rw [source_region_flat_integral_comp γ
    (fun η : ℍ => sesquilinearIntegrand (fun η => b.val η) (fun ξ => c.val ξ)
      (γ • ζ) (γ • z) (γ • ξ) η),
    ← integral_mul_const, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [source_region_coefficient_deck b γ hγ] with η hη
  simp only [sesquilinearIntegrand]
  rw [cauchySquare_cross_smul, cauchySquare_cross_smul, cauchySquare_lower_smul,
    hη, hξ]
  have hdc (x : ℍ) : conj (denominator γ x) ≠ 0 := by
    intro hx
    apply denominator_ne_zero γ x
    simpa only [Complex.conj_conj, map_zero] using congrArg conj hx
  simp only [source_region_flat_jacobian, map_mul, map_div₀, map_pow, Complex.conj_conj]
  field_simp [denominator_ne_zero γ ξ, denominator_ne_zero γ η, hdc ξ, hdc η]

end LowDimensionalTopology.Geometry.Teichmuller.WeilPetersson.SourceKernel

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport WeilPetersson

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})

local notation "E" => Fin (3 * g - 3) → ℂ
local notation "hP" => canonicalHandleGroupPresentation g
local notation "C" => canonicalComplexChartedSpace R hg hgenus hP hΓ hfree hp hsmooth
local notation "β" => coefficientProjection R hg hgenus hP hΓ hfree hp
local notation "K" => nativeWeilPeterssonCoordinateEquiv R hp hg hgenus hΓ hfree hsmooth
local notation "TH" => nonzeroTangentHarmonicEquiv R hp hg hgenus hΓ hfree
local notation "μ" => nativeWeilPeterssonSourceDirection R hp hg hgenus hΓ hfree hsmooth

private theorem source_region_ambient_eq
    (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map Hyperbolic.realSLMobius))
    (F F' : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    (hF' : Fuchsian.IsHalfPlaneFundamentalRegion P F') (u : E) :
    (TH ν P F hF hsmooth ((K (β ν.val)).symm u)).val.val =
      (TH ν P F' hF' hsmooth ((K (β ν.val)).symm u)).val.val := by
  let := C
  let v := (K (β ν.val)).symm u
  let φ := (inverseBersDerivativeEquiv R hp hg hgenus hΓ ν).symm
    (canonicalBersTangentEquiv R hg hgenus hP hΓ hfree hp hsmooth (β ν.val) v)
  have h (G : Set ℍ) (hG : Fuchsian.IsHalfPlaneFundamentalRegion P G) :
      (TH ν P G hG hsmooth v).val = BersWeighted.ahlforsWeill φ := by
    exact (congrArg Subtype.val (nonzeroTangentHarmonicEquiv_apply
      R hp hg hgenus hΓ hfree hsmooth ν P G hG v)).trans
        (NativePetersson.harmonicDerivativeEquiv_symm_val_eq_ahlforsWeill
          (deformedNativeSurface R hgenus hΓ hp ν) P
          (deformedTargetCover R hgenus hΓ hp ν)
          (deformedNativeSurface_uniformization R hgenus hΓ hp ν) G hG
          (deformedGroup_spec hΓ ν).1 φ)
  exact (congrArg Subtype.val (h F hF)).trans (congrArg Subtype.val (h F' hF')).symm

private theorem source_region_four_deck
    (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    (u v w s : E) (γ : Deck) (hγ : γ ∈ deformedGroup hΓ ν) (ζ z : ℍ) :
    SourceKernel.four (μ ν P F hF u) (μ ν P F hF v)
        (μ ν P F hF w) (μ ν P F hF s) (γ • ζ) (γ • z) =
      (denominator γ ζ * conj (denominator γ ζ)) ^ 2 *
        (denominator γ z * conj (denominator γ z)) ^ 2 *
        SourceKernel.four (μ ν P F hF u) (μ ν P F hF v)
          (μ ν P F hF w) (μ ν P F hF s) ζ z := by
  let := C
  have hB (a b : E) : SourceKernel.sesquilinear (μ ν P F hF a) (μ ν P F hF b)
      (γ • ζ) (γ • z) = denominator γ ζ ^ 2 * conj (denominator γ z) ^ 2 *
        SourceKernel.sesquilinear (μ ν P F hF a) (μ ν P F hF b) ζ z :=
    SourceKernel.source_region_sesquilinear_deck
      (TH ν P F hF hsmooth ((K (β ν.val)).symm a)).val
      (TH ν P F hF hsmooth ((K (β ν.val)).symm b)).val γ hγ ζ z
  unfold SourceKernel.four
  rw [nativeWeilPetersson_bilinear_deck R hp hg hgenus hΓ hfree hsmooth ν P F hF u w γ hγ ζ z,
    nativeWeilPetersson_bilinear_deck R hp hg hgenus hΓ hfree hsmooth ν P F hF w u γ hγ ζ z,
    nativeWeilPetersson_bilinear_deck R hp hg hgenus hΓ hfree hsmooth ν P F hF v s γ hγ ζ z,
    nativeWeilPetersson_bilinear_deck R hp hg hgenus hΓ hfree hsmooth ν P F hF s v γ hγ ζ z,
    hB u v, hB s w]
  simp only [map_mul, map_add, map_pow, Complex.conj_conj]
  ring

private theorem source_region_row_density_deck
    (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    (u v w s : E) (γ : Deck) (hγ : γ ∈ deformedGroup hΓ ν) (ζ : ℍ) :
    ((γ • ζ : ℍ).im : ℂ) ^ 2 * (∫ z : ℍ,
        SourceKernel.four (μ ν P F hF u) (μ ν P F hF v)
          (μ ν P F hF w) (μ ν P F hF s) (γ • ζ) z ∂flatArea) =
      (ζ.im : ℂ) ^ 2 * (∫ z : ℍ,
        SourceKernel.four (μ ν P F hF u) (μ ν P F hF v)
          (μ ν P F hF w) (μ ν P F hF s) ζ z ∂flatArea) := by
  rw [SourceKernel.source_region_flat_integral_comp γ
    (fun z => SourceKernel.four (μ ν P F hF u) (μ ν P F hF v)
      (μ ν P F hF w) (μ ν P F hF s) (γ • ζ) z),
    SourceKernel.source_region_height_square, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    dsimp only
    rw [source_region_four_deck R hp hg hgenus hΓ hfree hsmooth ν P F hF u v w s γ hγ ζ z]
    have hdc (x : ℍ) : conj (denominator γ x) ≠ 0 := by
      intro hx
      apply denominator_ne_zero γ x
      simpa only [Complex.conj_conj, map_zero] using congrArg conj hx
    dsimp only [SourceKernel.source_region_flat_jacobian]
    field_simp [denominator_ne_zero γ ζ, denominator_ne_zero γ z, hdc ζ, hdc z]

/-- The unchanged full native source integral is independent of the genuine
fundamental region. Each kernel uses its own original region-dependent
harmonic equivalence; their ambient classes agree by the actual inverse
Bers section, and both original integrals have the native square bounds. -/
theorem nativeWeilPeterssonSourceFour_integral_eq_of_regions
    (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map Hyperbolic.realSLMobius))
    (F F' : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    (hF' : Fuchsian.IsHalfPlaneFundamentalRegion P F') (u v w s : E) :
    (∫ ζ in F, ∫ z : ℍ,
      SourceKernel.four (μ ν P F hF u) (μ ν P F hF v)
        (μ ν P F hF w) (μ ν P F hF s) ζ z ∂flatArea ∂flatArea) =
      ∫ ζ in F', ∫ z : ℍ,
        SourceKernel.four (μ ν P F' hF' u) (μ ν P F' hF' v)
          (μ ν P F' hF' w) (μ ν P F' hF' s) ζ z ∂flatArea ∂flatArea := by
  let := C
  let G := (deformedGroup hΓ ν).map Hyperbolic.realSLMobius
  let := P.nativeAction
  let : Countable G := Mobius.discreteMobius_countable G P.discrete
  have hmp (a : G) : MeasurePreserving (fun ζ : ℍ => a • ζ) volume volume :=
    Hyperbolic.nativeIsometry_measurePreserving (P.nativeHom a)
  let : MeasurableConstSMul G ℍ := ⟨fun a => (hmp a).measurable⟩
  let : SMulInvariantMeasure G ℍ (volume : Measure ℍ) :=
    ⟨fun a S hS => (hmp a).measure_preimage hS.nullMeasurableSet⟩
  let row : ℍ → ℂ := fun ζ => ∫ z : ℍ,
    SourceKernel.four (μ ν P F hF u) (μ ν P F hF v)
      (μ ν P F hF w) (μ ν P F hF s) ζ z ∂flatArea
  let density : ℍ → ℂ := fun ζ => (ζ.im : ℂ) ^ 2 * row ζ
  have hinv (a : G) (ζ : ℍ) : density (a • ζ) = density ζ := by
    obtain ⟨A, hA, hAa⟩ := Subgroup.mem_map.mp a.property
    rw [P.nativeAction_realSL a A hAa ζ]
    exact source_region_row_density_deck R hp hg hgenus hΓ hfree hsmooth
      ν P F hF u v w s A hA ζ
  have he := (hF.measureFundamentalDomain P).setIntegral_eq
    (hF'.measureFundamentalDomain P) (f := density) hinv
  change (∫ ζ in F, (ζ.im : ℂ) ^ 2 * row ζ ∂volume) =
    ∫ ζ in F', (ζ.im : ℂ) ^ 2 * row ζ ∂volume at he
  rw [← SourceKernel.source_region_setIntegral_to_height row F hF.1.measurableSet,
    ← SourceKernel.source_region_setIntegral_to_height row F' hF'.1.measurableSet] at he
  have hμ (a : E) : μ ν P F hF a = μ ν P F' hF' a := by
    funext z
    exact congrArg (fun b : Ambient => b z)
      (source_region_ambient_eq R hp hg hgenus hΓ hfree hsmooth ν P F F' hF hF' a)
  simpa only [row, hμ] using he

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
