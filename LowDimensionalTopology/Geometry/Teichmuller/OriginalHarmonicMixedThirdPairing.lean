module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicMixedThirdControl
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonInvariantRawB
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The completed independent-Hilbert third pairing

The actual product and its two independent finite exclusions have an
integrable bound from the square of the ordinary cross-kernel pair. The
first cutoff is removed at fixed second cutoff, then the second is removed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set Filter MeasureTheory Topology
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation

open Surfaces GammaMeasurableBeltrami LiZhongQC WeilPetersson
open WeilPetersson.SourceKernel

private instance thirdPairFlat_sigmaFinite : SigmaFinite flatArea := by
  apply SigmaFinite.of_map flatArea UpperHalfPlane.measurableEmbedding_coe.measurable.aemeasurable
  rw [map_flat_coe]
  infer_instance

private theorem third_pair_measurable {A : Type*} [MeasurableSpace A]
    (b f g : A → ℂ) (hb : Measurable b) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => (Real.pi : ℂ) ^ 2 * b a * f a * conj (g a)) :=
  ((measurable_const.fun_mul hb).fun_mul hf).fun_mul
    (Complex.continuous_conj.measurable.comp hg)

private theorem third_pair_norm_le {b x y : ℂ} {B C D A : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (_hD : 0 ≤ D) (hA : 0 ≤ A)
    (hb : ‖b‖ ≤ B) (hx : ‖x‖ ≤ C * A) (hy : ‖y‖ ≤ D * A) :
    ‖(Real.pi : ℂ) ^ 2 * b * x * conj y‖ ≤
      (Real.pi ^ 2 * B * C * D) * A ^ 2 := by
  rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_conj]
  calc
    _ ≤ Real.pi ^ 2 * B * (C * A) * (D * A) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hb (sq_nonneg _)) hx
        (norm_nonneg _) (mul_nonneg (sq_nonneg _) hB)) hy (norm_nonneg _)
          (mul_nonneg (mul_nonneg (sq_nonneg _) hB) (mul_nonneg hC hA))
    _ = _ := by ring

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) (p : ℍ → X)

/-- The completed third-term pairing on the original coefficient cylinder. -/
def canonicalMixedThirdCompletedPairingDensity
    (φ qj qk : HolomorphicQuadraticDifferential R.toRiemannAtlas) (v : ℍ × ℍ) : ℂ :=
  (Real.pi : ℂ) ^ 2 *
    (conj (harmonicPlane R p qk v.1) * harmonicPlane R p qj v.2) *
    canonicalMixedThirdHilbert R p φ v.1 v.2 *
      conj (canonicalMixedThirdHilbert R p φ v.2 v.1)

/-- The same pairing after completing the first independent Hilbert value. -/
def canonicalMixedThirdOuterPairingDensity
    (φ qj qk : HolomorphicQuadraticDifferential R.toRiemannAtlas) (e : ℝ)
    (v : ℍ × ℍ) : ℂ :=
  (Real.pi : ℂ) ^ 2 *
    (conj (harmonicPlane R p qk v.1) * harmonicPlane R p qj v.2) *
    canonicalMixedThirdHilbert R p φ v.1 v.2 *
      conj (canonicalMixedThirdFiniteHilbert R p φ e v.2 v.1)

/-- The third-term pairing with its two independently excluded Hilbert values. -/
def canonicalMixedThirdFinitePairingDensity
    (φ qj qk : HolomorphicQuadraticDifferential R.toRiemannAtlas) (e t : ℝ)
    (v : ℍ × ℍ) : ℂ :=
  (Real.pi : ℂ) ^ 2 *
    (conj (harmonicPlane R p qk v.1) * harmonicPlane R p qj v.2) *
    canonicalMixedThirdFiniteHilbert R p φ t v.1 v.2 *
      conj (canonicalMixedThirdFiniteHilbert R p φ e v.2 v.1)

private theorem third_pairing_coefficient_measurable {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (qj qk : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    Measurable (fun v : ℍ × ℍ =>
      conj (harmonicPlane R p qk v.1) * harmonicPlane R p qj v.2) := by
  have hm (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
      Measurable (fun z : ℍ => harmonicPlane R p q z) := by
    simpa only [harmonicPlane_eq_coefficient] using
      (NativeHarmonicBeltrami.coefficient_continuous R p hp q).measurable
  exact (Complex.continuous_conj.measurable.comp ((hm qk).comp measurable_fst)).fun_mul
    ((hm qj).comp measurable_snd)

private theorem third_finite_value_tendsto
    (H : ℍ → ℍ → ℂ) (T : ℝ → ℍ → ℍ → ℂ) (C : ℝ)
    (herror : ∀ e : ℝ, 0 < e → e < 1 / 16 → ∀ z ξ : ℍ,
      ‖T e z ξ - H z ξ‖ ≤ C * e * absoluteCrossPair z ξ) (z ξ : ℍ) :
    Tendsto (fun e : ℝ => T e z ξ)
      (𝓝[>] 0) (𝓝 (H z ξ)) := by
  have hz : Tendsto (fun e : ℝ => C * e * absoluteCrossPair z ξ)
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun e : ℝ => C * e * absoluteCrossPair z ξ) := by fun_prop
    simpa only [mul_zero, zero_mul] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16),
    hz.eventually (gt_mem_nhds hε)] with e he hsmall
  rw [dist_eq_norm]
  exact (herror e he.1 he.2 z ξ).trans_lt hsmall

private def thirdCompletedValue (b : ℍ × ℍ → ℂ) (H : ℍ → ℍ → ℂ) (v : ℍ × ℍ) : ℂ :=
  (Real.pi : ℂ) ^ 2 * b v * H v.1 v.2 * conj (H v.2 v.1)

private def thirdOuterValue (b : ℍ × ℍ → ℂ) (H : ℍ → ℍ → ℂ)
    (T : ℝ → ℍ → ℍ → ℂ) (e : ℝ) (v : ℍ × ℍ) : ℂ :=
  (Real.pi : ℂ) ^ 2 * b v * H v.1 v.2 * conj (T e v.2 v.1)

private def thirdFiniteValue (b : ℍ × ℍ → ℂ) (T : ℝ → ℍ → ℍ → ℂ)
    (e t : ℝ) (v : ℍ × ℍ) : ℂ :=
  (Real.pi : ℂ) ^ 2 * b v * T t v.1 v.2 * conj (T e v.2 v.1)

private theorem third_pairing_ordered_scalar
    (F : Set ℍ) (b : ℍ × ℍ → ℂ) (H : ℍ → ℍ → ℂ) (T : ℝ → ℍ → ℍ → ℂ)
    (B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hbm : Measurable b) (hHm : Measurable (fun v : ℍ × ℍ => H v.1 v.2))
    (hTm : ∀ e : ℝ, Measurable (fun v : ℍ × ℍ => T e v.1 v.2))
    (hb : ∀ v : ℍ × ℍ, ‖b v‖ ≤ B)
    (hactual : ∀ z ξ : ℍ, ‖H z ξ‖ ≤ C * absoluteCrossPair z ξ)
    (hfinite : ∀ e : ℝ, 0 < e → ∀ z ξ : ℍ, ‖T e z ξ‖ ≤ C / e ^ 2 * absoluteCrossPair z ξ)
    (herror : ∀ e : ℝ, 0 < e → e < 1 / 16 → ∀ z ξ : ℍ,
      ‖T e z ξ - H z ξ‖ ≤ C * e * absoluteCrossPair z ξ)
    (hW2 : Integrable (fun v : ℍ × ℍ => absoluteCrossPair v.1 v.2 ^ 2)
      ((flatArea.restrict F).prod flatArea)) :
    Integrable (thirdCompletedValue b H) ((flatArea.restrict F).prod flatArea) ∧
      (∀ e : ℝ, 0 < e →
        Integrable (thirdOuterValue b H T e) ((flatArea.restrict F).prod flatArea) ∧
        (∀ t : ℝ, 0 < t → Integrable (thirdFiniteValue b T e t) ((flatArea.restrict F).prod flatArea)) ∧
        Tendsto (fun t : ℝ => ∫ v : ℍ × ℍ, thirdFiniteValue b T e t v
          ∂((flatArea.restrict F).prod flatArea)) (𝓝[>] 0)
          (𝓝 (∫ v : ℍ × ℍ, thirdOuterValue b H T e v ∂((flatArea.restrict F).prod flatArea)))) ∧
      Tendsto (fun e : ℝ => ∫ v : ℍ × ℍ, thirdOuterValue b H T e v
        ∂((flatArea.restrict F).prod flatArea)) (𝓝[>] 0)
        (𝓝 (∫ v : ℍ × ℍ, thirdCompletedValue b H v ∂((flatArea.restrict F).prod flatArea))) := by
  let m : Measure (ℍ × ℍ) := (flatArea.restrict F).prod flatArea
  let W : ℍ × ℍ → ℝ := fun v => absoluteCrossPair v.1 v.2
  have hW (v : ℍ × ℍ) : 0 ≤ W v := absoluteCrossPair_nonneg _ _
  have hcompleted : Measurable (thirdCompletedValue b H) :=
    third_pair_measurable b _ _ hbm hHm (hHm.comp measurable_swap)
  have houter (e : ℝ) : Measurable (thirdOuterValue b H T e) :=
    third_pair_measurable b _ _ hbm hHm ((hTm e).comp measurable_swap)
  have hcut (e t : ℝ) : Measurable (thirdFiniteValue b T e t) :=
    third_pair_measurable b _ _ hbm (hTm t) ((hTm e).comp measurable_swap)
  have hswap (v : ℍ × ℍ) : absoluteCrossPair v.2 v.1 = W v := absoluteCrossPair_symm _ _
  have hactual' (v : ℍ × ℍ) : ‖H v.2 v.1‖ ≤ C * W v := by
    simpa only [hswap v] using hactual v.2 v.1
  have hfinite' (e : ℝ) (he : 0 < e) (v : ℍ × ℍ) :
      ‖T e v.2 v.1‖ ≤ C / e ^ 2 * W v := by
    simpa only [hswap v] using hfinite e he v.2 v.1
  have hnear (e : ℝ) (he : 0 < e) (he16 : e < 1 / 16) (z ξ : ℍ) :
      ‖T e z ξ‖ ≤ 2 * C * absoluteCrossPair z ξ := by
    calc
      _ ≤ ‖T e z ξ - H z ξ‖ +
          ‖H z ξ‖ := norm_le_norm_sub_add _ _
      _ ≤ C * e * absoluteCrossPair z ξ + C * absoluteCrossPair z ξ :=
        add_le_add (herror e he he16 z ξ) (hactual z ξ)
      _ ≤ C * absoluteCrossPair z ξ + C * absoluteCrossPair z ξ :=
        add_le_add (mul_le_mul_of_nonneg_right
          (by
            have he1 : e ≤ 1 := he16.le.trans (by norm_num)
            simpa only [mul_one] using mul_le_mul_of_nonneg_left he1 hC)
          (absoluteCrossPair_nonneg z ξ)) le_rfl
      _ = _ := by ring
  have hCompletedBound (v : ℍ × ℍ) :
      ‖thirdCompletedValue b H v‖ ≤
        (Real.pi ^ 2 * B * C * C) * W v ^ 2 :=
    third_pair_norm_le hB hC hC (hW v) (hb v) (hactual v.1 v.2) (hactual' v)
  have hOuterBound (e : ℝ) (he : 0 < e) (v : ℍ × ℍ) :
      ‖thirdOuterValue b H T e v‖ ≤
        (Real.pi ^ 2 * B * C * (C / e ^ 2)) * W v ^ 2 :=
    third_pair_norm_le hB hC (div_nonneg hC (sq_nonneg e)) (hW v)
      (hb v) (hactual v.1 v.2) (hfinite' e he v)
  have hFiniteBound (e t : ℝ) (he : 0 < e) (ht : 0 < t) (v : ℍ × ℍ) :
      ‖thirdFiniteValue b T e t v‖ ≤
        (Real.pi ^ 2 * B * (C / t ^ 2) * (C / e ^ 2)) * W v ^ 2 :=
    third_pair_norm_le hB (div_nonneg hC (sq_nonneg t)) (div_nonneg hC (sq_nonneg e))
      (hW v) (hb v) (hfinite t ht v.1 v.2) (hfinite' e he v)
  have hCompletedL1 : Integrable (thirdCompletedValue b H) m :=
    (hW2.const_mul _).mono' hcompleted.aestronglyMeasurable (Eventually.of_forall hCompletedBound)
  have hOuterL1 (e : ℝ) (he : 0 < e) :
      Integrable (thirdOuterValue b H T e) m :=
    (hW2.const_mul _).mono' (houter e).aestronglyMeasurable (Eventually.of_forall (hOuterBound e he))
  have hFiniteL1 (e t : ℝ) (he : 0 < e) (ht : 0 < t) :
      Integrable (thirdFiniteValue b T e t) m :=
    (hW2.const_mul _).mono' (hcut e t).aestronglyMeasurable
      (Eventually.of_forall (hFiniteBound e t he ht))
  refine ⟨hCompletedL1, ?_, ?_⟩
  · intro e he
    refine ⟨hOuterL1 e he, fun t ht => hFiniteL1 e t he ht, ?_⟩
    apply tendsto_integral_filter_of_dominated_convergence
      (fun v => (Real.pi ^ 2 * B * (2 * C) * (C / e ^ 2)) * W v ^ 2)
      (Eventually.of_forall fun t => (hcut e t).aestronglyMeasurable)
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16)] with t ht
      exact Eventually.of_forall fun v => third_pair_norm_le hB (by positivity)
        (div_nonneg hC (sq_nonneg e)) (hW v) (hb v)
          (hnear t ht.1 ht.2 v.1 v.2) (hfinite' e he v)
    · exact hW2.const_mul _
    · exact Eventually.of_forall fun v => by
        simpa only [thirdFiniteValue, thirdOuterValue] using
          (tendsto_const_nhds.mul (third_finite_value_tendsto H T C herror v.1 v.2)).mul
            tendsto_const_nhds
  · apply tendsto_integral_filter_of_dominated_convergence
      (fun v => (Real.pi ^ 2 * B * C * (2 * C)) * W v ^ 2)
      (Eventually.of_forall fun e => (houter e).aestronglyMeasurable)
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16)] with e he
      exact Eventually.of_forall fun v => by
        have hs := hnear e he.1 he.2 v.2 v.1
        rw [hswap v] at hs
        exact third_pair_norm_le hB hC (by positivity) (hW v) (hb v) (hactual v.1 v.2) hs
    · exact hW2.const_mul _
    · exact Eventually.of_forall fun v => by
        simpa only [thirdOuterValue, thirdCompletedValue, Function.comp_def] using
          tendsto_const_nhds.mul
            ((Complex.continuous_conj.tendsto
              (H v.2 v.1)).comp
                (third_finite_value_tendsto H T C herror v.2 v.1))


/-- The actual independent-Hilbert product is genuinely integrable on the
original region cylinder. At fixed positive outer cutoff its inner-cut
integral tends to the once-completed pairing; the outer cutoff then tends
to the original completed product. No joint-cutoff limit is asserted. -/
theorem canonicalMixedThirdPairing_ordered_integral {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (φ qj qk : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F) :
    Integrable (canonicalMixedThirdCompletedPairingDensity R p φ qj qk)
        ((flatArea.restrict F).prod flatArea) ∧
      (∀ e : ℝ, 0 < e →
        Integrable (canonicalMixedThirdOuterPairingDensity R p φ qj qk e)
          ((flatArea.restrict F).prod flatArea) ∧
        (∀ t : ℝ, 0 < t →
          Integrable (canonicalMixedThirdFinitePairingDensity R p φ qj qk e t)
            ((flatArea.restrict F).prod flatArea)) ∧
        Tendsto (fun t : ℝ => ∫ v : ℍ × ℍ,
          canonicalMixedThirdFinitePairingDensity R p φ qj qk e t v
            ∂((flatArea.restrict F).prod flatArea)) (𝓝[>] 0)
          (𝓝 (∫ v : ℍ × ℍ, canonicalMixedThirdOuterPairingDensity R p φ qj qk e v
            ∂((flatArea.restrict F).prod flatArea)))) ∧
      Tendsto (fun e : ℝ => ∫ v : ℍ × ℍ,
        canonicalMixedThirdOuterPairingDensity R p φ qj qk e v
          ∂((flatArea.restrict F).prod flatArea)) (𝓝[>] 0)
        (𝓝 (∫ v : ℍ × ℍ, canonicalMixedThirdCompletedPairingDensity R p φ qj qk v
          ∂((flatArea.restrict F).prod flatArea))) := by
  have hW2 : Integrable (fun v : ℍ × ℍ => absoluteCrossPair v.1 v.2 ^ 2)
      ((flatArea.restrict F).prod flatArea) := by
    have h := absoluteCrossPair_region_memLp_two R hp P F hF
    exact (memLp_two_iff_integrable_sq h.aestronglyMeasurable).1 h
  obtain ⟨C, hC, hactual, hfinite, herror⟩ :=
    canonicalMixedThirdHilbert_cross_pair_control R p hp φ
  obtain ⟨Mj, hMj, hbj⟩ := QuadraticBergman.uniformizedQuadratic_weightedBound R p hp qj
  obtain ⟨Mk, hMk, hbk⟩ := QuadraticBergman.uniformizedQuadratic_weightedBound R p hp qk
  let B := Mk * Mj
  have hB : 0 ≤ B := mul_nonneg hMk hMj
  let b : ℍ × ℍ → ℂ := fun v => conj (harmonicPlane R p qk v.1) * harmonicPlane R p qj v.2
  have hb (v : ℍ × ℍ) : ‖b v‖ ≤ B := by
    have hj : ‖harmonicPlane R p qj v.2‖ ≤ Mj := by
      rw [harmonicPlane_eq_coefficient, NativeHarmonicBeltrami.norm_coefficient]
      exact hbj (v.2 : ℂ) v.2.im_pos
    have hk : ‖harmonicPlane R p qk v.1‖ ≤ Mk := by
      rw [harmonicPlane_eq_coefficient, NativeHarmonicBeltrami.norm_coefficient]
      exact hbk (v.1 : ℂ) v.1.im_pos
    change ‖conj (harmonicPlane R p qk v.1) * harmonicPlane R p qj v.2‖ ≤ Mk * Mj
    rw [norm_mul, norm_conj]
    exact mul_le_mul hk hj (norm_nonneg _) hMk
  have hbm : Measurable b := third_pairing_coefficient_measurable R p hp qj qk
  have hHm := canonicalMixedThirdHilbert_measurable R p hp φ
  have hTm (e : ℝ) := canonicalMixedThirdFiniteHilbert_measurable R p hp φ e
  have h := third_pairing_ordered_scalar F b (canonicalMixedThirdHilbert R p φ)
    (canonicalMixedThirdFiniteHilbert R p φ) B C hB hC hbm hHm hTm hb
    hactual hfinite herror hW2
  have hCompletedEq : thirdCompletedValue b (canonicalMixedThirdHilbert R p φ) =
      canonicalMixedThirdCompletedPairingDensity R p φ qj qk := by
    funext v
    rfl
  have hOuterEq (e : ℝ) : thirdOuterValue b (canonicalMixedThirdHilbert R p φ)
      (canonicalMixedThirdFiniteHilbert R p φ) e =
        canonicalMixedThirdOuterPairingDensity R p φ qj qk e := by
    funext v
    rfl
  have hFiniteEq (e t : ℝ) : thirdFiniteValue b (canonicalMixedThirdFiniteHilbert R p φ) e t =
      canonicalMixedThirdFinitePairingDensity R p φ qj qk e t := by
    funext v
    rfl
  simpa only [hCompletedEq, hOuterEq, hFiniteEq] using h

end LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation
