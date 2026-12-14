/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.SensePreservingLocalWinding
public import LowDimensionalTopology.External.LiZhongQC.Lemmas.LowGenusQC
public import Mathlib.Analysis.Complex.Convex

/-! A loop which travels from the lower imaginary axis to the upper axis
through the strict left half-plane, and returns through the strict right
half-plane, has negative winding. The joining time is arbitrary; the two
source rays need not be opposite. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Complex
open scoped Real

namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis
open LiZhongQC

private def fanLoopClock (c t : ℝ) : ℝ :=
  if t ≤ c then t / (2 * c) else 1 / 2 + (t - c) / (2 * (1 - c))

private theorem fanLoopClock_continuous {c : ℝ} (hc : 0 < c) : Continuous (fanLoopClock c) := by
  apply Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
  intro t ht
  change t = c at ht
  subst t
  field_simp [hc.ne']
  ring

private theorem fanLoopClock_zero {c : ℝ} (hc : 0 < c) : fanLoopClock c 0 = 0 := by
  simp only [fanLoopClock, ite_eq_left hc.le, zero_div]

private theorem fanLoopClock_mid {c : ℝ} (hc : 0 < c) : fanLoopClock c c = 1 / 2 := by
  rw [fanLoopClock, ite_eq_left le_rfl]
  field_simp

private theorem fanLoopClock_one {c : ℝ} (hc : c < 1) : fanLoopClock c 1 = 1 := by
  rw [fanLoopClock, ite_eq_right (not_le_of_gt hc)]
  field_simp [(sub_pos.mpr hc).ne']
  ring

private def fanNegativeLoop (c t : ℝ) : ℂ :=
  -Complex.I * Complex.exp ((-(2 * Real.pi * fanLoopClock c t) : ℝ) * Complex.I)

private theorem fanNegativeLoop_continuous {c : ℝ} (hc : 0 < c) :
    Continuous (fanNegativeLoop c) := by
  have hclock := fanLoopClock_continuous hc
  unfold fanNegativeLoop
  fun_prop

private theorem fanNegativeLoop_zero {c : ℝ} (hc : 0 < c) : fanNegativeLoop c 0 = -Complex.I := by
  simp only [fanNegativeLoop, fanLoopClock_zero hc, mul_zero, neg_zero, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, mul_one]

private theorem fanNegativeLoop_mid {c : ℝ} (hc : 0 < c) : fanNegativeLoop c c = Complex.I := by
  rw [fanNegativeLoop, fanLoopClock_mid hc]
  have he : ((-(2 * Real.pi * (1 / 2)) : ℝ) : ℂ) * Complex.I = -((Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [he, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

private theorem fanNegativeLoop_one {c : ℝ} (hc : c < 1) : fanNegativeLoop c 1 = -Complex.I := by
  rw [fanNegativeLoop, fanLoopClock_one hc]
  have he : ((-(2 * Real.pi * 1) : ℝ) : ℂ) * Complex.I = -(2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [he, Complex.exp_neg, Complex.exp_two_pi_mul_I]
  simp

private theorem fanNegativeLoop_re (c t : ℝ) :
    (fanNegativeLoop c t).re = -Real.sin (2 * Real.pi * fanLoopClock c t) := by
  simp [fanNegativeLoop, Complex.mul_re, Complex.mul_im, Complex.exp_im]

private theorem fanNegativeLoop_left {c t : ℝ} (hc : 0 < c) (ht : t ∈ Ioo (0 : ℝ) c) :
    (fanNegativeLoop c t).re < 0 := by
  rw [fanNegativeLoop_re]
  apply neg_neg_of_pos
  apply Real.sin_pos_of_pos_of_lt_pi
  · rw [fanLoopClock, ite_eq_left ht.2.le]
    exact mul_pos (mul_pos zero_lt_two Real.pi_pos)
      (div_pos ht.1 (mul_pos zero_lt_two hc))
  · rw [fanLoopClock, ite_eq_left ht.2.le]
    have hd : t / (2 * c) < 1 / 2 := (div_lt_iff₀ (by positivity : 0 < 2 * c)).mpr (by linarith [ht.2])
    nlinarith [Real.pi_pos]

private theorem fanNegativeLoop_right {c t : ℝ} (hc : c < 1) (ht : t ∈ Ioo c (1 : ℝ)) :
    0 < (fanNegativeLoop c t).re := by
  rw [fanNegativeLoop_re]
  let u := 2 * Real.pi * fanLoopClock c t - Real.pi
  have hu : 0 < u ∧ u < Real.pi := by
    have hp : 0 < 2 * (1 - c) := by linarith
    have hdiv0 : 0 < (t - c) / (2 * (1 - c)) := div_pos (by linarith [ht.1]) hp
    have hdiv1 : (t - c) / (2 * (1 - c)) < 1 / 2 :=
      (div_lt_iff₀ hp).mpr (by linarith [ht.2])
    dsimp only [u]
    rw [fanLoopClock, ite_eq_right (not_le_of_gt ht.1)]
    constructor <;> nlinarith [Real.pi_pos]
  have he : 2 * Real.pi * fanLoopClock c t = u + Real.pi := by dsimp [u]; ring
  rw [he, Real.sin_add_pi, neg_neg]
  exact Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2

private theorem affine_ne_zero_of_linear_neg
    (l : ℂ →ₗ[ℝ] ℝ) {u v : ℂ} (hu : l u < 0) (hv : l v < 0)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (1 - s) • u + s • v ≠ 0 := by
  intro hz
  have hl := congrArg l hz
  simp only [map_add, map_smul, smul_eq_mul, map_zero] at hl
  have hn := (convex_Iio (0 : ℝ)).lineMap_mem hu hv hs
  rw [AffineMap.lineMap_apply_module] at hn
  exact hn.ne hl

private theorem affine_ne_zero_of_linear_pos
    (l : ℂ →ₗ[ℝ] ℝ) {u v : ℂ} (hu : 0 < l u) (hv : 0 < l v)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (1 - s) • u + s • v ≠ 0 :=
  affine_ne_zero_of_linear_neg (-l) (by simpa using hu) (by simpa using hv) hs

/-- The exact negative log change for a loop with the two displayed
strict half-plane arcs. The dividing clock is any number between zero and one. -/
theorem log_change_eq_neg_of_two_halfPlane_arcs
    (γ : ℝ → ℂ) (hγ : ContinuousOn γ (Icc 0 1)) (hper : γ 1 = γ 0)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hdown : (γ 0).im < 0) (hup : 0 < (γ c).im)
    (hleft : ∀ t ∈ Ioo (0 : ℝ) c, (γ t).re < 0)
    (hright : ∀ t ∈ Ioo c (1 : ℝ), 0 < (γ t).re)
    (L : ℝ → ℂ) (hL : ContinuousOn L (Icc 0 1))
    (hLe : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L t) = γ t) :
    L 1 - L 0 = -(2 * Real.pi * Complex.I) := by
  let R := fanNegativeLoop c
  let H : ℝ → ℝ → ℂ := fun s t => (1 - s) • γ t + s • R t
  have hRc : Continuous R := fanNegativeLoop_continuous hc0
  have hγc : ContinuousOn (fun p : ℝ × ℝ => γ p.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    hγ.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  have hHc : ContinuousOn (Function.uncurry H) (Icc 0 1 ×ˢ Icc 0 1) :=
    ((continuous_const.sub continuous_fst).continuousOn.smul hγc).add
      (continuous_fst.continuousOn.smul (hRc.comp continuous_snd).continuousOn)
  have hR0 : R 0 = -Complex.I := fanNegativeLoop_zero hc0
  have hRc' : R c = Complex.I := fanNegativeLoop_mid hc0
  have hR1 : R 1 = -Complex.I := fanNegativeLoop_one hc1
  have hHper : ∀ s ∈ Icc (0 : ℝ) 1, H s 1 = H s 0 := by
    intro s _
    simp only [H, hper, hR0, hR1]
  have hHne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, H s t ≠ 0 := by
    intro s hs t ht
    rcases eq_or_lt_of_le ht.1 with he | ht0
    · subst t
      exact affine_ne_zero_of_linear_neg Complex.imLm hdown (by rw [hR0]; norm_num) hs
    · rcases lt_trichotomy t c with htc | htc | hct
      · exact affine_ne_zero_of_linear_neg Complex.reLm (hleft t ⟨ht0, htc⟩)
          (fanNegativeLoop_left hc0 ⟨ht0, htc⟩) hs
      · subst t
        exact affine_ne_zero_of_linear_pos Complex.imLm hup (by rw [hRc']; norm_num) hs
      · rcases eq_or_lt_of_le ht.2 with he | ht1
        · subst t
          exact affine_ne_zero_of_linear_neg Complex.imLm (by rw [hper]; exact hdown)
            (by rw [hR1]; norm_num) hs
        · exact affine_ne_zero_of_linear_pos Complex.reLm (hright t ⟨hct, ht1⟩)
            (fanNegativeLoop_right hc1 ⟨hct, ht1⟩) hs
  let M : ℝ → ℂ := fun t =>
    ((-Real.pi / 2 - 2 * Real.pi * fanLoopClock c t : ℝ) : ℂ) * Complex.I
  have hM : ContinuousOn M (Icc 0 1) := by
    have hclock := fanLoopClock_continuous hc0
    exact (by dsimp [M]; fun_prop : Continuous M).continuousOn
  have hMe (t : ℝ) : Complex.exp (M t) = R t := by
    have he : M t = (-Real.pi / 2 : ℂ) * Complex.I +
        ((-(2 * Real.pi * fanLoopClock c t) : ℝ) : ℂ) * Complex.I := by
      dsimp only [M]
      push_cast
      ring
    rw [he, Complex.exp_add, Complex.exp_neg_pi_div_two_mul_I]
    rfl
  have hchange := lift_change_eq_of_homotopy hHc hHper hHne hL hM
    (by intro t ht; simpa only [H, sub_zero, one_smul, zero_smul, add_zero, sub_self] using hLe t ht)
    (by intro t _; simpa only [H, sub_self, zero_smul, one_smul, zero_add, sub_zero] using hMe t)
  rw [hchange]
  dsimp only [M]
  rw [fanLoopClock_one hc1, fanLoopClock_zero hc0]
  push_cast
  ring

end LowDimensionalTopology.Geometry.Auxiliary.Analysis
