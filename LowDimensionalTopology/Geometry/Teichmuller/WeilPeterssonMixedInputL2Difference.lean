module

public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonKernelSquareBounds
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonNativeRadialComparison

/-!
# Local square bounds for the actual second mixed input

The original scalar input depends on an upper anchor and an upper Hilbert
evaluation point. Local Cauchy-kernel differences are controlled before
the existing planar Hilbert isometry is applied. All square integrals remain
ordinary scalar integrals in the evaluation point.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter Topology
open scoped UpperHalfPlane ComplexConjugate ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller.WeilPetersson.SourceKernel

open Surfaces LiZhongQC GammaMeasurableBeltrami

private theorem mixed_planeHilbert_square_eq (f : ℂ → ℂ) (hf : MemLp f 2 volume) :
    (∫ η : ℂ, ‖hilbertH f η‖ ^ 2) = ∫ η : ℂ, ‖f η‖ ^ 2 := by
  have htwo : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  have heq (g : ℂ → ℂ) (hg : MemLp g 2 volume) :
      (∫ η : ℂ, ‖g η‖ ^ 2) = ((eLpNorm g 2 volume) ^ (2 : ℝ)).toReal := by
    simpa only [Real.rpow_two, htwo] using
      (integral_norm_rpow_eq_toReal_pow (p := 2) (by norm_num) hg.aestronglyMeasurable)
  rw [heq _ (hilbertH_memLp_two hf).1, heq _ hf, (hilbertH_memLp_two hf).2]

private theorem mixed_upperHilbert_square_le (f : ℂ → ℂ) (hf : MemLp f 2 volume) :
    MemLp (fun η : ℍ => hilbertH f η) 2 flatArea ∧
      (∫ η : ℍ, ‖hilbertH f η‖ ^ 2 ∂flatArea) ≤ ∫ η : ℂ, ‖f η‖ ^ 2 := by
  have hmp : MeasurePreserving UpperHalfPlane.coe flatArea
      ((volume : Measure ℂ).restrict upperHalf) :=
    ⟨UpperHalfPlane.measurableEmbedding_coe.measurable, map_flat_coe⟩
  have hH := (hilbertH_memLp_two hf).1
  have hflat := (MemLp.mono_measure Measure.restrict_le_self hH).comp_measurePreserving hmp
  have hHsq : Integrable (fun η : ℂ => ‖hilbertH f η‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hH.aestronglyMeasurable).1 hH
  refine ⟨hflat, ?_⟩
  calc
    _ = ∫ η : ℂ in upperHalf, ‖hilbertH f η‖ ^ 2 := by
      rw [← map_flat_coe]
      exact (UpperHalfPlane.measurableEmbedding_coe.integral_map (μ := flatArea)
        (fun η : ℂ => ‖hilbertH f η‖ ^ 2)).symm
    _ ≤ ∫ η : ℂ, ‖hilbertH f η‖ ^ 2 :=
      integral_mono_measure Measure.restrict_le_self
        (Eventually.of_forall fun η => sq_nonneg _) hHsq
    _ = _ := mixed_planeHilbert_square_eq f hf

private theorem mixed_anchor_conj (σ a : ℍ) :
    conj (cauchySquare (conj (σ : ℂ)) a) = cauchySquare σ (conj (a : ℂ)) := by
  simp only [cauchySquare, map_div₀, map_one, map_pow, map_sub, Complex.conj_conj]

private theorem mixed_anchor_swap_conj (a σ : ℍ) :
    cauchySquare σ (conj (a : ℂ)) = conj (cauchySquare a (conj (σ : ℂ))) := by
  simp only [cauchySquare, map_div₀, map_one, map_pow, map_sub, Complex.conj_conj]
  congr 1
  ring

private theorem mixed_two_square_bound (a b : ℂ) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  nlinarith [norm_add_le a b, norm_nonneg (a + b), norm_nonneg a, norm_nonneg b,
    sq_nonneg (‖a‖ - ‖b‖)]

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} (p : ℍ → X)
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)

include hp in
/-- Rows of the literal second mixed input are in L2 in the original
inner evaluation point. Moving its upper anchor by at most one quarter of
its height changes that same scalar row by a square-integrable difference,
with one surface-dependent constant times the squared distance divided by
the fourth power of the anchor height. No hard truncation limit is used. -/
theorem mixedSecondInput_row_memLp_and_local_square_bound
    (φ : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    let μ := NativeHarmonicBeltrami.coefficient R p φ
    let H : ℍ → ℍ → ℂ := fun ρ η => hilbertHSmooth (innerInput μ ρ) η
    let J : ℍ → ℍ → ℂ := fun ρ η => μ ρ * conj (H ρ η)
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ ρ : ℍ, MemLp (J ρ) 2 flatArea ∧
        (∫ η : ℍ, ‖J ρ η‖ ^ 2 ∂flatArea) ≤ C * (ρ.im ^ 2)⁻¹) ∧
      ∀ (ξ ρ : ℍ), ‖(ρ : ℂ) - ξ‖ ≤ ξ.im / 4 →
        (∫ η : ℍ, ‖J ρ η - J ξ η‖ ^ 2 ∂flatArea) ≤
          C * (ξ.im ^ 4)⁻¹ * ‖(ρ : ℂ) - ξ‖ ^ 2 := by
  let μ := NativeHarmonicBeltrami.coefficient R p φ
  let b : Ambient := (NativeHarmonicBeltrami.ofQuadratic R p hp φ).val
  let f : ℍ → ℂ → ℂ := fun a => innerInput (fun σ => b σ) a
  let G : ℍ → ℍ → ℂ := fun a σ => cauchySquare σ (conj (a : ℂ))
  let A : ℍ → ℝ := fun a => ∫ σ : ℍ, ‖G a σ‖ ^ 2 ∂flatArea
  let H : ℍ → ℍ → ℂ := fun a η => hilbertHSmooth (innerInput μ a) η
  let J : ℍ → ℍ → ℂ := fun a η => μ a * conj (H a η)
  have hG (a : ℍ) : MemLp (G a) 2 flatArea :=
    MeasureTheory.MemLp.ae_eq
      (Eventually.of_forall fun σ => mixed_anchor_conj σ a)
      (squareAnchor_memLp_two a).star
  have hA (a : ℍ) : 0 ≤ A a := integral_nonneg fun σ => sq_nonneg _
  have hAb (a : ℍ) : A a ≤ Real.pi / (4 * a.im ^ 2) := by
    simpa only [A, G, ← mixed_anchor_conj, Complex.norm_conj] using squareAnchor_integral_le a
  have hf (a : ℍ) : MemLp (f a) 2 volume := innerInput_memLp_two b a
  have hHae (a : ℍ) : H a =ᵐ[flatArea] fun η : ℍ => hilbertH (f a) η := by
    have hc := hilbertHSmooth_congr_ae (actual_input_ae R p hp φ a)
    have he := innerInput_ofQuadratic_hilbertHSmooth_eq_hilbertH_ae R hp φ a
    change ∀ᵐ η : ℂ ∂((volume : Measure ℂ).restrict upperHalf),
      hilbertHSmooth (f a) η = hilbertH (f a) η at he
    rw [← map_flat_coe, UpperHalfPlane.measurableEmbedding_coe.ae_map_iff] at he
    exact he.mono fun η hη => (congrFun hc (η : ℂ)).symm.trans hη
  have hH (a : ℍ) : MemLp (H a) 2 flatArea :=
    (memLp_congr_ae (hHae a)).mpr (mixed_upperHilbert_square_le (f a) (hf a)).1
  have hfsq (a : ℍ) : (∫ σ : ℂ, ‖f a σ‖ ^ 2) ≤ ‖b‖ ^ 2 * A a := by
    change (∫ σ : ℂ, ‖upperExtension (fun w : ℍ => b w * G a w) σ‖ ^ 2) ≤ _
    rw [square_upperExtension_integral]
    exact (squareAmbient_mul_memLp_two b (G a) (hG a)).2
  have hHsq (a : ℍ) : (∫ η : ℍ, ‖H a η‖ ^ 2 ∂flatArea) ≤ ‖b‖ ^ 2 * A a := by
    calc
      _ = ∫ η : ℍ, ‖hilbertH (f a) η‖ ^ 2 ∂flatArea :=
        integral_congr_ae ((hHae a).mono fun η hη => congrArg (fun x : ℂ => ‖x‖ ^ 2) hη)
      _ ≤ ∫ σ : ℂ, ‖f a σ‖ ^ 2 := (mixed_upperHilbert_square_le (f a) (hf a)).2
      _ ≤ _ := hfsq a
  obtain ⟨M, hM, hMb⟩ := QuadraticBergman.uniformizedQuadratic_weightedBound R p hp φ
  have hμ (a : ℍ) : ‖μ a‖ ≤ M := by
    change ‖NativeHarmonicBeltrami.coefficient R p φ a‖ ≤ M
    rw [NativeHarmonicBeltrami.norm_coefficient]
    exact hMb (a : ℂ) a.im_pos
  let C : ℝ := 1024 * Real.pi * M ^ 2 * ‖b‖ ^ 2
  have hJrowSq (a : ℍ) :
      (∫ η : ℍ, ‖J a η‖ ^ 2 ∂flatArea) ≤ C * (a.im ^ 2)⁻¹ := by
    calc
      _ = ‖μ a‖ ^ 2 * ∫ η : ℍ, ‖H a η‖ ^ 2 ∂flatArea := by
        simp only [J, norm_mul, Complex.norm_conj, mul_pow]
        exact integral_const_mul _ _
      _ ≤ M ^ 2 * (‖b‖ ^ 2 * A a) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hμ a) 2) (hHsq a)
          (integral_nonneg fun η => sq_nonneg _) (sq_nonneg M)
      _ ≤ M ^ 2 * (‖b‖ ^ 2 * (Real.pi / (4 * a.im ^ 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hAb a) (sq_nonneg _)) (sq_nonneg M)
      _ = (Real.pi / 4) * M ^ 2 * ‖b‖ ^ 2 * (a.im ^ 2)⁻¹ := by ring
      _ ≤ C * (a.im ^ 2)⁻¹ := by
        dsimp only [C]
        gcongr
        nlinarith [Real.pi_pos]
  refine ⟨C, by dsimp only [C]; positivity,
    fun a => ⟨(hH a).star.const_mul (μ a), hJrowSq a⟩, ?_⟩
  intro ξ ρ hρ
  let d : ℝ := ‖(ρ : ℂ) - ξ‖
  let L : ℝ := (16 / ξ.im) * d
  let U : ℝ := (32 * M / ξ.im) * d
  have hL : 0 ≤ L := by dsimp only [L, d]; positivity
  have hU : 0 ≤ U := by dsimp only [U, d]; positivity
  have hμdiff : ‖μ ρ - μ ξ‖ ≤ U :=
    actualCoefficient_local_lipschitz R p hp φ M hM hMb ξ ρ hρ
  let g : ℍ → ℂ := fun σ => G ρ σ - G ξ σ
  have hg : MemLp g 2 flatArea := (hG ρ).sub (hG ξ)
  have hgb (σ : ℍ) : ‖g σ‖ ≤ L * ‖G ξ σ‖ := by
    have hnorm : ‖g σ‖ =
        ‖cauchySquare ρ (conj (σ : ℂ)) - cauchySquare ξ (conj (σ : ℂ))‖ := by
      dsimp only [g, G]
      rw [mixed_anchor_swap_conj ρ σ, mixed_anchor_swap_conj ξ σ,
        ← map_sub, Complex.norm_conj]
    have hbase : ‖G ξ σ‖ = ‖cauchySquare ξ (conj (σ : ℂ))‖ := by
      dsimp only [G]
      rw [mixed_anchor_swap_conj ξ σ, Complex.norm_conj]
    calc
      _ = _ := hnorm
      _ ≤ ((16 / ξ.im) * ‖cauchySquare ξ (conj (σ : ℂ))‖) * d :=
        actual_anchor_local_lipschitz ξ σ ρ hρ
      _ = _ := by rw [hbase]; dsimp only [L]; ring
  have hgsq : (∫ σ : ℍ, ‖g σ‖ ^ 2 ∂flatArea) ≤ L ^ 2 * A ξ := by
    have hgi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
    have hAi := (memLp_two_iff_integrable_sq_norm (hG ξ).aestronglyMeasurable).1 (hG ξ)
    calc
      _ ≤ ∫ σ : ℍ, L ^ 2 * ‖G ξ σ‖ ^ 2 ∂flatArea := by
        apply integral_mono_ae hgi (hAi.const_mul (L ^ 2))
        exact Eventually.of_forall fun σ => by
          simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hgb σ) 2
      _ = _ := integral_const_mul _ _
  have hfdiff : f ρ - f ξ = upperExtension (fun σ : ℍ => b σ * g σ) := by
    funext σ
    by_cases hσ : 0 < σ.im <;>
      simp only [f, innerInput, upperExtension, hσ, dite_true, dite_false, Pi.sub_apply]
    · dsimp only [g, G]
      ring
    · simp only [sub_self]
  have hfdiffsq : (∫ σ : ℂ, ‖(f ρ - f ξ) σ‖ ^ 2) ≤ ‖b‖ ^ 2 * (L ^ 2 * A ξ) := by
    rw [hfdiff, square_upperExtension_integral]
    exact (squareAmbient_mul_memLp_two b g hg).2.trans
      (mul_le_mul_of_nonneg_left hgsq (sq_nonneg _))
  have hmp : MeasurePreserving UpperHalfPlane.coe flatArea
      ((volume : Measure ℂ).restrict upperHalf) :=
    ⟨UpperHalfPlane.measurableEmbedding_coe.measurable, map_flat_coe⟩
  have hsub := hmp.quasiMeasurePreserving.ae
    (ae_restrict_of_ae (hilbertH_sub_ae (hf ρ) (hf ξ)))
  have hHdiffae : (fun η : ℍ => H ρ η - H ξ η) =ᵐ[flatArea]
      fun η : ℍ => hilbertH (f ρ - f ξ) η := by
    filter_upwards [hHae ρ, hHae ξ, hsub] with η hρη hξη hη
    simpa only [Pi.sub_apply, hρη, hξη] using hη
  have hHdiffsq : (∫ η : ℍ, ‖H ρ η - H ξ η‖ ^ 2 ∂flatArea) ≤
      ‖b‖ ^ 2 * (L ^ 2 * A ξ) := by
    calc
      _ = ∫ η : ℍ, ‖hilbertH (f ρ - f ξ) η‖ ^ 2 ∂flatArea :=
        integral_congr_ae (hHdiffae.mono fun η hη => congrArg (fun x : ℂ => ‖x‖ ^ 2) hη)
      _ ≤ ∫ σ : ℂ, ‖(f ρ - f ξ) σ‖ ^ 2 :=
        (mixed_upperHilbert_square_le _ ((hf ρ).sub (hf ξ))).2
      _ ≤ _ := hfdiffsq
  have hJdiff : MemLp (fun η : ℍ => J ρ η - J ξ η) 2 flatArea :=
    ((hH ρ).star.const_mul (μ ρ)).sub ((hH ξ).star.const_mul (μ ξ))
  have hpoint (η : ℍ) : ‖J ρ η - J ξ η‖ ^ 2 ≤
      2 * M ^ 2 * ‖H ρ η - H ξ η‖ ^ 2 + 2 * U ^ 2 * ‖H ξ η‖ ^ 2 := by
    have heq : J ρ η - J ξ η =
        μ ρ * conj (H ρ η - H ξ η) + (μ ρ - μ ξ) * conj (H ξ η) := by
      dsimp only [J]
      simp only [map_sub]
      ring
    rw [heq]
    calc
      _ ≤ 2 * ‖μ ρ * conj (H ρ η - H ξ η)‖ ^ 2 +
          2 * ‖(μ ρ - μ ξ) * conj (H ξ η)‖ ^ 2 := mixed_two_square_bound _ _
      _ ≤ _ := by
        simp only [norm_mul, Complex.norm_conj, mul_pow]
        have hm := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hμ ρ) 2)
          (sq_nonneg ‖H ρ η - H ξ η‖)
        have hd := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hμdiff 2)
          (sq_nonneg ‖H ξ η‖)
        nlinarith only [hm, hd]
  have hdsq := (memLp_two_iff_integrable_sq_norm hJdiff.aestronglyMeasurable).1 hJdiff
  have hHi : Integrable (fun η : ℍ => ‖H ρ η - H ξ η‖ ^ 2) flatArea := by
    simpa only [Pi.sub_apply] using (memLp_two_iff_integrable_sq_norm
      ((hH ρ).sub (hH ξ)).aestronglyMeasurable).1 ((hH ρ).sub (hH ξ))
  have hHξi := (memLp_two_iff_integrable_sq_norm (hH ξ).aestronglyMeasurable).1 (hH ξ)
  calc
    _ ≤ ∫ η : ℍ, 2 * M ^ 2 * ‖H ρ η - H ξ η‖ ^ 2 +
        2 * U ^ 2 * ‖H ξ η‖ ^ 2 ∂flatArea :=
      integral_mono_ae hdsq
        ((hHi.const_mul (2 * M ^ 2)).add (hHξi.const_mul (2 * U ^ 2)))
        (Eventually.of_forall hpoint)
    _ = 2 * M ^ 2 * (∫ η : ℍ, ‖H ρ η - H ξ η‖ ^ 2 ∂flatArea) +
        2 * U ^ 2 * (∫ η : ℍ, ‖H ξ η‖ ^ 2 ∂flatArea) := by
      rw [integral_add (hHi.const_mul (2 * M ^ 2)) (hHξi.const_mul (2 * U ^ 2)),
        integral_const_mul, integral_const_mul]
    _ ≤ 2 * M ^ 2 * (‖b‖ ^ 2 * (L ^ 2 * A ξ)) +
        2 * U ^ 2 * (‖b‖ ^ 2 * A ξ) :=
      add_le_add (mul_le_mul_of_nonneg_left hHdiffsq (by positivity))
        (mul_le_mul_of_nonneg_left (hHsq ξ) (by positivity))
    _ = (2560 * M ^ 2 * ‖b‖ ^ 2 * d ^ 2 / ξ.im ^ 2) * A ξ := by
      dsimp only [L, U]
      ring
    _ ≤ (2560 * M ^ 2 * ‖b‖ ^ 2 * d ^ 2 / ξ.im ^ 2) * (Real.pi / (4 * ξ.im ^ 2)) :=
      mul_le_mul_of_nonneg_left (hAb ξ) (by positivity)
    _ = 640 * Real.pi * M ^ 2 * ‖b‖ ^ 2 * (ξ.im ^ 4)⁻¹ * d ^ 2 := by
      field_simp [ξ.im_pos.ne']
      ring
    _ ≤ _ := by
      dsimp only [C, d]
      gcongr
      norm_num

end LowDimensionalTopology.Geometry.Teichmuller.WeilPetersson.SourceKernel
