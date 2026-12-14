module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPBaseSourceDirection
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonInvariantC2OrderedProduct
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonInvariantC3FirstRegionProduct
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonSourceKernelAE

/-!
# The actual base frame and scalar line in the ordered cut products
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter Topology
open scoped UpperHalfPlane ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.WeilPetersson.SourceKernel

open LiZhongQC GammaMeasurableBeltrami

private theorem base_ordered_upperExtension_ae {μ ν : ℍ → ℂ}
    (h : μ =ᵐ[flatArea] ν) : upperExtension μ =ᵐ[volume] upperExtension ν := by
  apply ae_of_ae_restrict_of_ae_restrict_compl upperHalf
  · rw [← map_flat_coe, UpperHalfPlane.measurableEmbedding_coe.ae_map_iff]
    filter_upwards [h] with η hη
    simp only [upperExtension, hη]
  · apply ae_restrict_of_forall_mem isOpen_upperHalf.measurableSet.compl
    intro η hη
    simp only [upperExtension, show ¬0 < η.im from hη, dite_false]

private theorem base_ordered_innerInput_ae {μ ν : ℍ → ℂ}
    (h : μ =ᵐ[flatArea] ν) (z : ℍ) : innerInput μ z =ᵐ[volume] innerInput ν z := by
  apply base_ordered_upperExtension_ae
  filter_upwards [h] with η hη
  simp only [hη]

/-- The ordinary finite invariant pairing depends only on the two actual
Euclidean almost-everywhere coefficient classes. -/
theorem invariantBilinear_eq_of_aeEq {μ μ' ν ν' : ℍ → ℂ}
    (hμ : μ =ᵐ[flatArea] μ') (hν : ν =ᵐ[flatArea] ν') (e : ℝ) (ζ z : ℍ) :
    invariantBilinear μ ν e ζ z = invariantBilinear μ' ν' e ζ z := by
  have hinner (η : ℍ) :
      (∫ ρ : ℂ in {ρ : ℂ | e * ‖ρ - conj (η : ℂ)‖ < ‖ρ - (η : ℂ)‖},
        innerInput ν z ρ / (ρ - η) ^ 2) =
      ∫ ρ : ℂ in {ρ : ℂ | e * ‖ρ - conj (η : ℂ)‖ < ‖ρ - (η : ℂ)‖},
        innerInput ν' z ρ / (ρ - η) ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (base_ordered_innerInput_ae hν z)] with ρ hρ
    rw [hρ]
  unfold invariantBilinear
  congr 1
  apply integral_congr_ae
  filter_upwards [hμ] with η hη
  rw [hη, hinner η]

end LowDimensionalTopology.Geometry.Teichmuller.WeilPetersson.SourceKernel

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
local notation "q" => nativeWeilPeterssonHarmonicFrame R hp hg hgenus hΓ
local notation "μ" => nativeWeilPeterssonSourceDirection R hp hg hgenus hΓ hfree hsmooth

include hfree hsmooth

/-- The second and third products of the literal base frame and the
original scalar harmonic line retain the inner upper cut and outer lower
cut on the same given region. The third product has its lower roles Q,k. -/
theorem nativeWeilPeterssonBaseFrame_sameHalf_upper_first_ordered_tendsto
    (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    (P₀ : Fuchsian.HalfPlaneFuchsianGroup
      ((deformedGroup hΓ (zeroCoefficient Γ)).map Hyperbolic.realSLMobius))
    (hF₀ : Fuchsian.IsHalfPlaneFundamentalRegion P₀ F) (j k : I) (w : E) (third : Bool) :
    let Q := ∑ i : I, conj (w i) • q i
    let cj := NativeHarmonicBeltrami.coefficient R p (q j)
    let ck := NativeHarmonicBeltrami.coefficient R p (q k)
    let cQ := NativeHarmonicBeltrami.coefficient R p Q
    let A : ℍ × ℍ → ℂ := fun a => SourceKernel.bilinear cj cQ a.1 a.2
    let B : ℍ × ℍ → ℂ := fun a =>
      if third then SourceKernel.bilinear cQ ck a.1 a.2 else SourceKernel.bilinear ck cQ a.1 a.2
    let Ac : ℝ → ℍ × ℍ → ℂ := fun t a => SourceKernel.invariantBilinear cj cQ t a.1 a.2
    let Bc : ℝ → ℍ × ℍ → ℂ := fun e a =>
      if third then SourceKernel.invariantBilinear cQ ck e a.1 a.2
      else SourceKernel.invariantBilinear ck cQ e a.1 a.2
    let cylinderMeasure := (flatArea.restrict F).prod flatArea
    (∀ (e t : ℝ), 0 < e → e < 1 / 16 → 0 < t → t < 1 / 16 →
      Integrable (fun a : ℍ × ℍ => Ac t a * conj (Bc e a)) cylinderMeasure) ∧
    (∀ e : ℝ, 0 < e → e < 1 / 16 →
      Integrable (fun a : ℍ × ℍ => A a * conj (Bc e a)) cylinderMeasure ∧
      Tendsto (fun t : ℝ => ∫ a : ℍ × ℍ, Ac t a * conj (Bc e a) ∂cylinderMeasure)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ a : ℍ × ℍ, A a * conj (Bc e a) ∂cylinderMeasure))) ∧
    Tendsto (fun e : ℝ => ∫ a : ℍ × ℍ, A a * conj (Bc e a) ∂cylinderMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ a : ℍ × ℍ, A a * conj (B a) ∂cylinderMeasure)) ∧
    (Filter.limUnder (𝓝[>] (0 : ℝ)) fun e : ℝ =>
      Filter.limUnder (𝓝[>] (0 : ℝ)) fun t : ℝ =>
        ∫ a : ℍ × ℍ, Ac t a * conj (Bc e a) ∂cylinderMeasure) =
      ∫ a : ℍ × ℍ, A a * conj (B a) ∂cylinderMeasure := by
  classical
  have hj := nativeWeilPeterssonSourceDirection_zeroCoefficient_frame_ae
    R hp hg hgenus hΓ hfree hsmooth P F hF P₀ hF₀ j
  have hk := nativeWeilPeterssonSourceDirection_zeroCoefficient_frame_ae
    R hp hg hgenus hΓ hfree hsmooth P F hF P₀ hF₀ k
  have hw := nativeWeilPeterssonSourceDirection_zeroCoefficient_line_ae
    R hp hg hgenus hΓ hfree hsmooth P F hF P₀ hF₀ w
  simp only [HarmonicFirstVariation.harmonicPlane_eq_coefficient] at hj hk hw
  have hA := SourceKernel.bilinear_eq_of_aeEq hj hw
  have hB₂ := SourceKernel.bilinear_eq_of_aeEq hk hw
  have hB₃ := SourceKernel.bilinear_eq_of_aeEq hw hk
  have hAc := SourceKernel.invariantBilinear_eq_of_aeEq hj hw
  have hBc₂ := SourceKernel.invariantBilinear_eq_of_aeEq hk hw
  have hBc₃ := SourceKernel.invariantBilinear_eq_of_aeEq hw hk
  cases third with
  | false =>
      have h := nativeWeilPetersson_second_upper_first_invariant_ordered_tendsto
        R hp hg hgenus hΓ hfree hsmooth (zeroCoefficient Γ) P₀ F hF₀
        (Pi.single j 1) (Pi.single k 1) w w
      simpa only [hA, hB₂, hAc, hBc₂, Bool.false_eq_true, ↓reduceIte] using h
  | true =>
      have h := nativeWeilPetersson_second_upper_first_invariant_ordered_tendsto
        R hp hg hgenus hΓ hfree hsmooth (zeroCoefficient Γ) P₀ F hF₀ (Pi.single j 1) w w (Pi.single k 1)
      simpa only [hA, hB₃, hAc, hBc₃, ↓reduceIte] using h

/-- The literal original raw second or third integral, at the actual base
frame and scalar line, has its fixed inner-then-outer cut limit with the
two ordinary kernel-insertion factors fully accounted for. This does not
assert integrability of a completed original principal-value density. -/
theorem nativeWeilPeterssonBaseFrame_raw_sameHalf_ordered_integral
    (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    (P₀ : Fuchsian.HalfPlaneFuchsianGroup
      ((deformedGroup hΓ (zeroCoefficient Γ)).map Hyperbolic.realSLMobius))
    (hF₀ : Fuchsian.IsHalfPlaneFundamentalRegion P₀ F) (j k : I) (w : E) (third : Bool) :
    let Q := ∑ i : I, conj (w i) • q i
    let cj := NativeHarmonicBeltrami.coefficient R p (q j)
    let ck := NativeHarmonicBeltrami.coefficient R p (q k)
    let cQ := NativeHarmonicBeltrami.coefficient R p Q
    let completed : ℍ × ℍ → ℂ := fun a => SourceKernel.bilinear cj cQ a.1 a.2 *
      conj (if third then SourceKernel.bilinear cQ ck a.1 a.2 else SourceKernel.bilinear ck cQ a.1 a.2)
    let Iraw : ℝ → ℝ → ℂ := fun e t =>
      ∫ a : (ℍ × ℍ) × (ℍ × ℍ) in {a | a.1.2 ∈ F},
        SourceKernel.harmonicInvariantRawBFour R p t e (q j) (q k) Q Q third a
          ∂((flatArea.prod flatArea).prod (flatArea.prod flatArea))
    Tendsto (fun e : ℝ => Filter.limUnder (𝓝[>] (0 : ℝ)) fun t : ℝ => Iraw e t)
        (𝓝[>] (0 : ℝ))
        (𝓝 (((Real.pi : ℂ) ^ 2)⁻¹ * ∫ a : ℍ × ℍ, completed a ∂((flatArea.restrict F).prod flatArea))) ∧
      (Filter.limUnder (𝓝[>] (0 : ℝ)) fun e : ℝ =>
        Filter.limUnder (𝓝[>] (0 : ℝ)) fun t : ℝ => Iraw e t) =
      ((Real.pi : ℂ) ^ 2)⁻¹ * ∫ a : ℍ × ℍ, completed a ∂((flatArea.restrict F).prod flatArea) := by
  classical
  let Q := ∑ i : I, conj (w i) • q i
  let cj := NativeHarmonicBeltrami.coefficient R p (q j)
  let ck := NativeHarmonicBeltrami.coefficient R p (q k)
  let cQ := NativeHarmonicBeltrami.coefficient R p Q
  let A : ℍ × ℍ → ℂ := fun a => SourceKernel.bilinear cj cQ a.1 a.2
  let B : ℍ × ℍ → ℂ := fun a =>
    if third then SourceKernel.bilinear cQ ck a.1 a.2 else SourceKernel.bilinear ck cQ a.1 a.2
  let Ac : ℝ → ℍ × ℍ → ℂ := fun t a => SourceKernel.invariantBilinear cj cQ t a.1 a.2
  let Bc : ℝ → ℍ × ℍ → ℂ := fun e a =>
    if third then SourceKernel.invariantBilinear cQ ck e a.1 a.2
    else SourceKernel.invariantBilinear ck cQ e a.1 a.2
  let cylinderMeasure := (flatArea.restrict F).prod flatArea
  let Iraw : ℝ → ℝ → ℂ := fun e t =>
    ∫ a : (ℍ × ℍ) × (ℍ × ℍ) in {a | a.1.2 ∈ F},
      SourceKernel.harmonicInvariantRawBFour R p t e (q j) (q k) Q Q third a
        ∂((flatArea.prod flatArea).prod (flatArea.prod flatArea))
  let c : ℂ := ((Real.pi : ℂ) ^ 2)⁻¹
  have h := nativeWeilPeterssonBaseFrame_sameHalf_upper_first_ordered_tendsto
    R hp hg hgenus hΓ hfree hsmooth P F hF P₀ hF₀ j k w third
  have hπ : (Real.pi : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast Real.pi_ne_zero)
  have hnorm (e t : ℝ) (he : 0 < e) (ht : 0 < t) :
      (Real.pi : ℂ) ^ 2 * Iraw e t =
        ∫ ζ in F, ∫ z : ℍ, Ac t (ζ, z) * conj (Bc e (ζ, z)) ∂flatArea ∂flatArea := by
    cases third with
    | false =>
        simpa only [Iraw, Ac, Bc, cj, ck, cQ, Bool.false_eq_true, ↓reduceIte] using
          (SourceKernel.harmonicInvariantRawBFour_integral_eq_cut_product
            R p hp P F hF t e ht he (q j) (q k) Q Q false).2
    | true =>
        simpa only [Iraw, Ac, Bc, cj, ck, cQ, ↓reduceIte] using
          (SourceKernel.harmonicInvariantRawBThird_second_region_integral_eq_cut_product
            R p hp P F hF t e ht he (q j) (q k) Q Q).2
  have hfinite (e t : ℝ) (he : 0 < e) (he16 : e < 1 / 16)
      (ht : 0 < t) (ht16 : t < 1 / 16) :
      Iraw e t = c * ∫ a : ℍ × ℍ, Ac t a * conj (Bc e a) ∂cylinderMeasure := by
    have hprod : Integrable (fun a : ℍ × ℍ => Ac t a * conj (Bc e a)) cylinderMeasure :=
      h.1 e t he he16 ht ht16
    calc
      _ = c * ((Real.pi : ℂ) ^ 2 * Iraw e t) := (inv_mul_cancel_left₀ hπ _).symm
      _ = _ := by rw [hnorm e t he ht, ← integral_prod _ hprod]
  have hinner (e : ℝ) (he : 0 < e) (he16 : e < 1 / 16) :
      Tendsto (fun t : ℝ => Iraw e t) (𝓝[>] (0 : ℝ))
        (𝓝 (c * ∫ a : ℍ × ℍ, A a * conj (Bc e a) ∂cylinderMeasure)) := by
    have ht : Tendsto
        (fun t : ℝ => c * ∫ a : ℍ × ℍ, Ac t a * conj (Bc e a) ∂cylinderMeasure)
        (𝓝[>] (0 : ℝ)) (𝓝 (c * ∫ a : ℍ × ℍ, A a * conj (Bc e a) ∂cylinderMeasure)) :=
      tendsto_const_nhds.mul (h.2.1 e he he16).2
    apply ht.congr'
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16)] with t ht
    exact (hfinite e t he he16 ht.1 ht.2).symm
  have houter : Tendsto
      (fun e : ℝ => c * ∫ a : ℍ × ℍ, A a * conj (Bc e a) ∂cylinderMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 (c * ∫ a : ℍ × ℍ, A a * conj (B a) ∂cylinderMeasure)) :=
    tendsto_const_nhds.mul h.2.2.1
  have heq : (fun e : ℝ => Filter.limUnder (𝓝[>] (0 : ℝ)) fun t : ℝ => Iraw e t) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun e : ℝ => c * ∫ a : ℍ × ℍ, A a * conj (Bc e a) ∂cylinderMeasure) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16)] with e he
    exact (hinner e he.1 he.2).limUnder_eq
  have ht := houter.congr' heq.symm
  exact ⟨ht, ht.limUnder_eq⟩

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
