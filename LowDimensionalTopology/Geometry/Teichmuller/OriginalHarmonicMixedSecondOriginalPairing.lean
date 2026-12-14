module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicMixedSecondInvariantL2
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicMixedKernelSource

/-!
# The actual second mixed outer error on the original region

The scalar square estimate is paired with the original harmonic test
coefficient and cross kernel. Its difference density is integrable on the
original fundamental-region cylinder and its original ordered integral
tends to zero. No integrability of the separate completed summand is
inferred from integrability of the three-term sum.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set Metric MeasureTheory Filter Topology
open scoped UpperHalfPlane ComplexConjugate ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation

open Surfaces LiZhongQC GammaMeasurableBeltrami WeilPetersson
open WeilPetersson.SourceKernel (cauchySquare)

private instance mixedOriginalPairingFlat_sigmaFinite : SigmaFinite flatArea := by
  apply SigmaFinite.of_map flatArea UpperHalfPlane.measurableEmbedding_coe.measurable.aemeasurable
  rw [map_flat_coe]
  infer_instance

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} (p : ℍ → X)
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)

include hp in
private theorem mixed_actual_second_invariant_jointly_measurable
    (φ : HolomorphicQuadraticDifferential R.toRiemannAtlas) (e : ℝ) :
    let J₂ := fun (η : ℍ) => SourceKernel.upperExtension (fun ρ : ℍ => harmonicPlane R p φ ρ *
      conj (hilbertHSmooth (canonicalPassiveWeightedKernelInput R p φ ρ 0) η))
    Measurable (fun v : ℍ × ℍ => -(1 / (Real.pi : ℂ)) *
      ∫ ρ : ℂ in SourceKernel.actualInvariantExterior v.1 e, J₂ v.2 ρ / (ρ - v.1) ^ 2) := by
  let J₂ := fun (η : ℍ) => SourceKernel.upperExtension (fun ρ : ℍ => harmonicPlane R p φ ρ *
    conj (hilbertHSmooth (canonicalPassiveWeightedKernelInput R p φ ρ 0) η))
  let D : Set ((ℍ × ℍ) × ℂ) :=
    {v | e * ‖v.2 - conj (v.1.1 : ℂ)‖ < ‖v.2 - (v.1.1 : ℂ)‖}
  let U : (ℍ × ℍ) × ℂ → ℂ := D.indicator
    (fun v => J₂ v.1.2 v.2 / (v.2 - v.1.1) ^ 2)
  have hJm := actual_reflected_inner_input_jointly_measurable R p hp φ
  have hJ : Measurable (fun v : (ℍ × ℍ) × ℂ => J₂ v.1.2 v.2) :=
    hJm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hD : MeasurableSet D :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have hUm : Measurable U := (hJ.div (by fun_prop)).indicator hD
  have hInt : Measurable (fun v : ℍ × ℍ => ∫ ρ : ℂ, U (v, ρ)) :=
    hUm.stronglyMeasurable.integral_prod_right'.measurable
  have heq (v : ℍ × ℍ) : (∫ ρ : ℂ, U (v, ρ)) =
      ∫ ρ : ℂ in SourceKernel.actualInvariantExterior v.1 e, J₂ v.2 ρ / (ρ - v.1) ^ 2 := by
    rw [← integral_indicator (show MeasurableSet (SourceKernel.actualInvariantExterior v.1 e)
      from measurableSet_lt (by fun_prop) (by fun_prop))]
    rfl
  simpa only [heq] using
    ((measurable_const : Measurable (fun _ : ℍ × ℍ => -(1 / (Real.pi : ℂ)))).fun_mul hInt)

include hp in
private theorem mixed_actual_second_outer_jointly_measurable
    (hcomm : LowDimensionalTopology.Unproved.Quasiconformal.ConformalCauchyCommutatorDifferentiation)
    (φ : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    let J₂ := fun (η : ℍ) => SourceKernel.upperExtension (fun ρ : ℍ => harmonicPlane R p φ ρ *
      conj (hilbertHSmooth (canonicalPassiveWeightedKernelInput R p φ ρ 0) η))
    Measurable (fun v : ℍ × ℍ => hilbertHSmooth (J₂ v.2) v.1) := by
  have hJ := actual_reflected_inner_input_jointly_measurable R p hp φ
  exact measurable_radial_hilbert_parameter
    (hJ.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    (UpperHalfPlane.measurable_coe.comp measurable_fst)
    (fun v => (canonicalBiparameterKernel_mixed_ordered_principal_values_of_commutator
      R p hcomm hp φ v.2).2.2.1 v.1)

private theorem mixed_original_pairing_anchor_swap (ξ η : ℍ) :
    cauchySquare ξ (conj (η : ℂ)) = cauchySquare (conj (η : ℂ)) ξ := by
  unfold cauchySquare
  congr 1
  ring

include hp in
/-- The conjugated second mixed term has an integrable error density on
the original outer fundamental region. Its L1 mass is bounded by a constant
times the invariant exclusion parameter, retaining its original coefficient,
cross kernel, pi-squared factor and fixed inner reflected radial value. -/
theorem canonicalMixedSecondInput_original_conjugate_pairing_error_l1_bound
    (hcomm : LowDimensionalTopology.Unproved.Quasiconformal.ConformalCauchyCommutatorDifferentiation)
    (φ qj qk : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F) :
    let J₂ := fun (η : ℍ) => SourceKernel.upperExtension (fun ρ : ℍ => harmonicPlane R p φ ρ *
      conj (hilbertHSmooth (canonicalPassiveWeightedKernelInput R p φ ρ 0) η))
    let error : ℝ → ℍ × ℍ → ℂ := fun e v =>
      (-(1 / (Real.pi : ℂ)) *
        ∫ ρ : ℂ in SourceKernel.actualInvariantExterior v.1 e, J₂ v.2 ρ / (ρ - v.1) ^ 2) -
      hilbertHSmooth (J₂ v.2) v.1
    let density : ℝ → ℍ × ℍ → ℂ := fun e v =>
      conj (harmonicPlane R p qk v.1) * harmonicPlane R p qj v.2 *
        conj ((Real.pi : ℂ) ^ 2 * cauchySquare v.1 (conj (v.2 : ℂ)) * error e v)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : ℝ, 0 < e → e < 1 / 16 →
      Integrable (density e) ((flatArea.restrict F).prod flatArea) ∧
        (∫ v : ℍ × ℍ, ‖density e v‖ ∂((flatArea.restrict F).prod flatArea)) ≤ C * e := by
  let J₂ := fun (η : ℍ) => SourceKernel.upperExtension (fun ρ : ℍ => harmonicPlane R p φ ρ *
    conj (hilbertHSmooth (canonicalPassiveWeightedKernelInput R p φ ρ 0) η))
  let error : ℝ → ℍ × ℍ → ℂ := fun e v =>
    (-(1 / (Real.pi : ℂ)) *
      ∫ ρ : ℂ in SourceKernel.actualInvariantExterior v.1 e, J₂ v.2 ρ / (ρ - v.1) ^ 2) -
    hilbertHSmooth (J₂ v.2) v.1
  let density : ℝ → ℍ × ℍ → ℂ := fun e v =>
    conj (harmonicPlane R p qk v.1) * harmonicPlane R p qj v.2 *
      conj ((Real.pi : ℂ) ^ 2 * cauchySquare v.1 (conj (v.2 : ℂ)) * error e v)
  let g : ℍ → ℍ → ℂ := fun ξ η =>
    harmonicPlane R p qj η * conj (cauchySquare ξ (conj (η : ℂ)))
  have hμm (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
      Measurable (fun ξ : ℍ => harmonicPlane R p q ξ) := by
    simpa only [harmonicPlane_eq_coefficient] using
      (NativeHarmonicBeltrami.coefficient_continuous R p hp q).measurable
  have hμjm := hμm qj
  have hμkm := hμm qk
  have hK : Measurable (fun v : ℍ × ℍ => cauchySquare v.1 (conj (v.2 : ℂ))) := by
    change Measurable (fun v : ℍ × ℍ => (1 : ℂ) / ((v.1 : ℂ) - conj (v.2 : ℂ)) ^ 2)
    exact measurable_const.div
      (((UpperHalfPlane.measurable_coe.comp measurable_fst).fun_sub
        (Complex.continuous_conj.measurable.comp
          (UpperHalfPlane.measurable_coe.comp measurable_snd))).pow_const 2)
  obtain ⟨Mj, hMj, hMjb⟩ := QuadraticBergman.uniformizedQuadratic_weightedBound R p hp qj
  obtain ⟨Mk, hMk, hMkb⟩ := QuadraticBergman.uniformizedQuadratic_weightedBound R p hp qk
  have hμj (η : ℍ) : ‖harmonicPlane R p qj η‖ ≤ Mj := by
    rw [harmonicPlane_eq_coefficient, NativeHarmonicBeltrami.norm_coefficient]
    exact hMjb (η : ℂ) η.im_pos
  have hμk (ξ : ℍ) : ‖harmonicPlane R p qk ξ‖ ≤ Mk := by
    rw [harmonicPlane_eq_coefficient, NativeHarmonicBeltrami.norm_coefficient]
    exact hMkb (ξ : ℂ) ξ.im_pos
  obtain ⟨C₀, hC₀, herror⟩ := canonicalMixedSecondInput_invariant_error_square_bound R p hp hcomm φ
  let D : ℝ := Mj ^ 2 * Real.pi / 4
  let B : ℝ := Real.pi ^ 2 * Mk * ((D + C₀) / 2)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hg (ξ : ℍ) : MemLp (g ξ) 2 flatArea ∧
      (∫ η : ℍ, ‖g ξ η‖ ^ 2 ∂flatArea) ≤ D * (ξ.im ^ 2)⁻¹ := by
    have ha := SourceKernel.squareAnchor_memLp_two ξ
    have hai := (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).1 ha
    have hgm : Measurable (g ξ) :=
      hμjm.fun_mul (Complex.continuous_conj.measurable.comp
        (hK.comp (measurable_const.prodMk measurable_id)))
    have hpoint (η : ℍ) : ‖g ξ η‖ ^ 2 ≤ Mj ^ 2 *
        ‖cauchySquare (conj (η : ℂ)) ξ‖ ^ 2 := by
      simp only [g, norm_mul, Complex.norm_conj, mul_pow, mixed_original_pairing_anchor_swap]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hμj η) 2) (sq_nonneg _)
    have hgi : Integrable (fun η : ℍ => ‖g ξ η‖ ^ 2) flatArea := by
      apply (hai.const_mul (Mj ^ 2)).mono' (hgm.norm.pow_const 2).aestronglyMeasurable
      exact Eventually.of_forall fun η => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hpoint η
    refine ⟨(memLp_two_iff_integrable_sq_norm hgm.aestronglyMeasurable).2 hgi, ?_⟩
    calc
      _ ≤ ∫ η : ℍ, Mj ^ 2 * ‖cauchySquare (conj (η : ℂ)) ξ‖ ^ 2 ∂flatArea :=
        integral_mono_ae hgi (hai.const_mul _) (Eventually.of_forall hpoint)
      _ = Mj ^ 2 * ∫ η : ℍ, ‖cauchySquare (conj (η : ℂ)) ξ‖ ^ 2 ∂flatArea := integral_const_mul _ _
      _ ≤ Mj ^ 2 * (Real.pi / (4 * ξ.im ^ 2)) :=
        mul_le_mul_of_nonneg_left (SourceKernel.squareAnchor_integral_le ξ) (sq_nonneg _)
      _ = _ := by dsimp only [D]; ring
  have hdm (e : ℝ) : Measurable (density e) := by
    have he : Measurable (error e) := (mixed_actual_second_invariant_jointly_measurable R p hp φ e).sub
      (mixed_actual_second_outer_jointly_measurable R p hp hcomm φ)
    have hk : Measurable (fun v : ℍ × ℍ =>
        (Real.pi : ℂ) ^ 2 * cauchySquare v.1 (conj (v.2 : ℂ))) := measurable_const.fun_mul hK
    exact ((Complex.continuous_conj.measurable.comp (hμkm.comp measurable_fst)).fun_mul
      (hμjm.comp measurable_snd)).fun_mul
        (Complex.continuous_conj.measurable.comp (hk.fun_mul he))
  have hrow (e : ℝ) (he : 0 < e) (he16 : e < 1 / 16) (ξ : ℍ) :
      Integrable (fun η : ℍ => density e (ξ, η)) flatArea ∧
        (∫ η : ℍ, ‖density e (ξ, η)‖ ∂flatArea) ≤ B * e * (ξ.im ^ 2)⁻¹ := by
    obtain ⟨hel, hesq⟩ := herror ξ e he he16
    have heq (η : ℍ) : density e (ξ, η) =
        ((Real.pi : ℂ) ^ 2 * conj (harmonicPlane R p qk ξ)) *
          (g ξ η * conj (error e (ξ, η))) := by
      dsimp only [density, g]
      simp only [map_mul, map_pow, Complex.conj_ofReal]
      ring
    have hprod := (hg ξ).1.integrable_mul hel.star
    have hdi : Integrable (fun η : ℍ => density e (ξ, η)) flatArea :=
      (hprod.const_mul _).congr (Eventually.of_forall fun η => (heq η).symm)
    have hpi : Integrable (fun η : ℍ => ‖g ξ η‖ * ‖error e (ξ, η)‖) flatArea :=
      (MeasureTheory.MemLp.norm (hg ξ).1).integrable_mul (MeasureTheory.MemLp.norm hel)
    have hgsqi := (memLp_two_iff_integrable_sq_norm (hg ξ).1.aestronglyMeasurable).1 (hg ξ).1
    have hesqi := (memLp_two_iff_integrable_sq_norm hel.aestronglyMeasurable).1 hel
    have hYoung (η : ℍ) : ‖g ξ η‖ * ‖error e (ξ, η)‖ ≤
        e / 2 * ‖g ξ η‖ ^ 2 + (1 / (2 * e)) * ‖error e (ξ, η)‖ ^ 2 := by
      calc
        _ ≤ (e ^ 2 * ‖g ξ η‖ ^ 2 + ‖error e (ξ, η)‖ ^ 2) / (2 * e) := by
          apply (le_div_iff₀ (by positivity : 0 < 2 * e)).2
          nlinarith [sq_nonneg (e * ‖g ξ η‖ - ‖error e (ξ, η)‖)]
        _ = _ := by field_simp [he.ne']
    have hmass : (∫ η : ℍ, ‖g ξ η‖ * ‖error e (ξ, η)‖ ∂flatArea) ≤
        ((D + C₀) / 2) * e * (ξ.im ^ 2)⁻¹ := by
      calc
        _ ≤ ∫ η : ℍ, e / 2 * ‖g ξ η‖ ^ 2 +
            (1 / (2 * e)) * ‖error e (ξ, η)‖ ^ 2 ∂flatArea :=
          integral_mono_ae hpi ((hgsqi.const_mul _).add (hesqi.const_mul _))
            (Eventually.of_forall hYoung)
        _ = e / 2 * (∫ η : ℍ, ‖g ξ η‖ ^ 2 ∂flatArea) +
            (1 / (2 * e)) * (∫ η : ℍ, ‖error e (ξ, η)‖ ^ 2 ∂flatArea) := by
          rw [integral_add (hgsqi.const_mul _) (hesqi.const_mul _),
            integral_const_mul, integral_const_mul]
        _ ≤ e / 2 * (D * (ξ.im ^ 2)⁻¹) +
            (1 / (2 * e)) * (C₀ * e ^ 2 * (ξ.im ^ 2)⁻¹) :=
          add_le_add (mul_le_mul_of_nonneg_left (hg ξ).2 (by positivity))
            (mul_le_mul_of_nonneg_left hesq (by positivity))
        _ = _ := by field_simp [he.ne']
    refine ⟨hdi, ?_⟩
    calc
      _ = (Real.pi ^ 2 * ‖harmonicPlane R p qk ξ‖) *
          ∫ η : ℍ, ‖g ξ η‖ * ‖error e (ξ, η)‖ ∂flatArea := by
        simp_rw [heq, norm_mul, norm_pow, Complex.norm_conj,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        exact integral_const_mul _ _
      _ ≤ (Real.pi ^ 2 * Mk) * (((D + C₀) / 2) * e * (ξ.im ^ 2)⁻¹) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hμk ξ) (sq_nonneg _)) hmass
          (integral_nonneg fun η => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = _ := by dsimp only [B]; ring
  have hh := SourceKernel.square_inverseHeight_integrable R hp P F hF
  let H : ℝ := ∫ ξ : ℍ in F, (ξ.im ^ 2)⁻¹ ∂flatArea
  have hH : 0 ≤ H := integral_nonneg fun ξ => by positivity
  refine ⟨B * H, mul_nonneg hB hH, ?_⟩
  intro e he he16
  have hmassm : StronglyMeasurable
      (fun ξ : ℍ => ∫ η : ℍ, ‖density e (ξ, η)‖ ∂flatArea) :=
    (hdm e).norm.stronglyMeasurable.integral_prod_right'
  have hm : Integrable (fun ξ : ℍ => ∫ η : ℍ, ‖density e (ξ, η)‖ ∂flatArea)
      (flatArea.restrict F) := by
    apply (hh.const_mul (B * e)).mono' hmassm.aestronglyMeasurable
    exact Eventually.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (integral_nonneg fun η => norm_nonneg _)]
      exact (hrow e he he16 ξ).2
  have hj : Integrable (density e) ((flatArea.restrict F).prod flatArea) :=
    (integrable_prod_iff (hdm e).aestronglyMeasurable).2
      ⟨Eventually.of_forall fun ξ => (hrow e he he16 ξ).1, hm⟩
  refine ⟨hj, ?_⟩
  calc
    _ = ∫ ξ : ℍ in F, ∫ η : ℍ, ‖density e (ξ, η)‖ ∂flatArea ∂flatArea :=
      integral_prod _ hj.norm
    _ ≤ ∫ ξ : ℍ in F, (B * e) * (ξ.im ^ 2)⁻¹ ∂flatArea :=
      integral_mono_ae hm (hh.const_mul _)
        (Eventually.of_forall fun ξ => (hrow e he he16 ξ).2)
    _ = (B * e) * H := integral_const_mul _ _
    _ = _ := by ring

include hp in
/-- The integral of the actual conjugated second mixed error tends to zero
on the original fundamental-region cylinder. Its original ordered spatial
integral has the same linear bound as the L1 mass of the difference. -/
theorem canonicalMixedSecondInput_original_conjugate_pairing_error_tendsto
    (hcomm : LowDimensionalTopology.Unproved.Quasiconformal.ConformalCauchyCommutatorDifferentiation)
    (φ qj qk : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F) :
    let J₂ := fun (η : ℍ) => SourceKernel.upperExtension (fun ρ : ℍ => harmonicPlane R p φ ρ *
      conj (hilbertHSmooth (canonicalPassiveWeightedKernelInput R p φ ρ 0) η))
    let error : ℝ → ℍ × ℍ → ℂ := fun e v =>
      (-(1 / (Real.pi : ℂ)) *
        ∫ ρ : ℂ in SourceKernel.actualInvariantExterior v.1 e, J₂ v.2 ρ / (ρ - v.1) ^ 2) -
      hilbertHSmooth (J₂ v.2) v.1
    let density : ℝ → ℍ × ℍ → ℂ := fun e v =>
      conj (harmonicPlane R p qk v.1) * harmonicPlane R p qj v.2 *
        conj ((Real.pi : ℂ) ^ 2 * cauchySquare v.1 (conj (v.2 : ℂ)) * error e v)
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ e : ℝ, 0 < e → e < 1 / 16 →
        Integrable (density e) ((flatArea.restrict F).prod flatArea) ∧
          ‖∫ ξ : ℍ in F, ∫ η : ℍ, density e (ξ, η) ∂flatArea ∂flatArea‖ ≤ C * e) ∧
      Tendsto (fun e : ℝ => ∫ ξ : ℍ in F,
        ∫ η : ℍ, density e (ξ, η) ∂flatArea ∂flatArea)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
  let J₂ := fun (η : ℍ) => SourceKernel.upperExtension (fun ρ : ℍ => harmonicPlane R p φ ρ *
    conj (hilbertHSmooth (canonicalPassiveWeightedKernelInput R p φ ρ 0) η))
  let error : ℝ → ℍ × ℍ → ℂ := fun e v =>
    (-(1 / (Real.pi : ℂ)) *
      ∫ ρ : ℂ in SourceKernel.actualInvariantExterior v.1 e, J₂ v.2 ρ / (ρ - v.1) ^ 2) -
    hilbertHSmooth (J₂ v.2) v.1
  let density : ℝ → ℍ × ℍ → ℂ := fun e v =>
    conj (harmonicPlane R p qk v.1) * harmonicPlane R p qj v.2 *
      conj ((Real.pi : ℂ) ^ 2 * cauchySquare v.1 (conj (v.2 : ℂ)) * error e v)
  obtain ⟨C, hC, hL1⟩ :=
    canonicalMixedSecondInput_original_conjugate_pairing_error_l1_bound R p hp hcomm φ qj qk P F hF
  have htotal (e : ℝ) (he : 0 < e) (he16 : e < 1 / 16) :
      Integrable (density e) ((flatArea.restrict F).prod flatArea) ∧
        ‖∫ ξ : ℍ in F, ∫ η : ℍ, density e (ξ, η) ∂flatArea ∂flatArea‖ ≤ C * e := by
    obtain ⟨hint, hmass⟩ := hL1 e he he16
    refine ⟨hint, ?_⟩
    calc
      _ = ‖∫ v : ℍ × ℍ, density e v ∂((flatArea.restrict F).prod flatArea)‖ :=
        congrArg norm (integral_prod _ hint).symm
      _ ≤ ∫ v : ℍ × ℍ, ‖density e v‖ ∂((flatArea.restrict F).prod flatArea) :=
        norm_integral_le_integral_norm _
      _ ≤ C * e := hmass
  refine ⟨C, hC, htotal, ?_⟩
  apply tendsto_zero_iff_norm_tendsto_zero.2
  apply squeeze_zero' (Eventually.of_forall fun e => norm_nonneg _)
    (show ∀ᶠ e in 𝓝[>] (0 : ℝ),
      ‖∫ ξ : ℍ in F, ∫ η : ℍ, density e (ξ, η) ∂flatArea ∂flatArea‖ ≤ C * e from by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16)] with e he
      exact (htotal e he.1 he.2).2)
  have hId : Tendsto (fun e : ℝ => e) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [mul_zero] using hId.const_mul C

end LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation
