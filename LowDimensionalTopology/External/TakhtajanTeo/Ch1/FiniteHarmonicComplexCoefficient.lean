/-
Adapted from the coefficient bounds used by s8g_D4 in
xiaodaonaoyangyang-prog/takhtajan_teo_wp, TakhtajanTeo/Ch1/S8Gamma85.lean,
and the literal complexified coefficient of S7Cor79.s7g_c79_sig,
commit 8f343944cb72613d5e5b76e23e6717ee06079637. Apache-2.0.
Only finite sums, their genuine Beltrami bounds, and the actual normalized
solution are assembled here. No K3, D4, or integral estimate is assumed.
-/
module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.HalfPlaneVariation

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter Metric
open scoped ComplexConjugate BigOperators

namespace TakhtajanTeo
open LiZhongQC

/-- The literal independent upper/lower complexification of a finite
harmonic frame, using the same coefficients as the source kernel family. -/
def finiteHarmonicComplexCoefficient {d : ℕ} (a : Fin d → ℂ → ℂ)
    (Q : (Fin d → ℂ) × (Fin d → ℂ)) (u : ℂ) : ℂ :=
  (if 0 < u.im then ∑ i, Q.1 i * a i u else 0) +
    (if u.im < 0 then ∑ i, Q.2 i * conj (a i (conj u)) else 0)

/-- Affine parameter lines are literally affine coefficient lines. -/
theorem finiteHarmonicComplexCoefficient_affine {d : ℕ} (a : Fin d → ℂ → ℂ)
    (Q e : (Fin d → ℂ) × (Fin d → ℂ)) (t : ℂ) :
    finiteHarmonicComplexCoefficient a (Q + t • e) =
      fun u => finiteHarmonicComplexCoefficient a Q u + t * finiteHarmonicComplexCoefficient a e u := by
  funext u
  by_cases hu : 0 < u.im
  · have hl : ¬ u.im < 0 := not_lt.mpr hu.le
    simp [finiteHarmonicComplexCoefficient, hu, hl, add_mul, mul_assoc,
      Finset.sum_add_distrib, Finset.mul_sum]
  · by_cases hl : u.im < 0
    · simp [finiteHarmonicComplexCoefficient, hu, hl, add_mul, mul_assoc,
        Finset.sum_add_distrib, Finset.mul_sum]
    · simp [finiteHarmonicComplexCoefficient, hu, hl]

/-- The finite complexification is bounded by the parameter norm times
the sum of the actual frame bounds; disjoint half-plane supports are retained. -/
theorem finiteHarmonicComplexCoefficient_norm_le {d : ℕ} (a : Fin d → ℂ → ℂ)
    (C : Fin d → ℝ) (hC0 : ∀ i, 0 ≤ C i)
    (hC : ∀ i u, u ∈ upperHalf → ‖a i u‖ ≤ C i)
    (Q : (Fin d → ℂ) × (Fin d → ℂ)) (u : ℂ) :
    ‖finiteHarmonicComplexCoefficient a Q u‖ ≤ ‖Q‖ * ∑ i, C i := by
  have hsum : ∀ (v : Fin d → ℂ), (∀ i, ‖v i‖ ≤ C i) →
      ∀ P : Fin d → ℂ, ‖P‖ ≤ ‖Q‖ → ‖∑ i, P i * v i‖ ≤ ‖Q‖ * ∑ i, C i := by
    intro v hv P hP
    calc
      _ ≤ ∑ i, ‖P i * v i‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖Q‖ * C i := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul]
        exact mul_le_mul ((norm_le_pi_norm P i).trans hP) (hv i)
          (norm_nonneg _) (norm_nonneg _)
      _ = _ := (Finset.mul_sum _ _ _).symm
  unfold finiteHarmonicComplexCoefficient
  by_cases hu : 0 < u.im
  · have hl : ¬ u.im < 0 := not_lt.mpr hu.le
    rw [ite_eq_left hu, ite_eq_right hl, add_zero]
    exact hsum (fun i => a i u) (fun i => hC i u hu) Q.1 (norm_fst_le Q)
  · rw [ite_eq_right hu, zero_add]
    by_cases hl : u.im < 0
    · rw [ite_eq_left hl]
      have hcu : conj u ∈ upperHalf := by
        change 0 < (conj u).im
        rw [Complex.conj_im]
        exact neg_pos.mpr hl
      exact hsum (fun i => conj (a i (conj u)))
        (fun i => by rw [Complex.norm_conj]; exact hC i _ hcu) Q.2 (norm_snd_le Q)
    · rw [ite_eq_right hl, norm_zero]
      exact mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ => hC0 i)

/-- The literal finite complexification is a genuine measurable Beltrami
coefficient with its proved uniform bound. -/
theorem finiteHarmonicComplexCoefficient_isBeltramiCoeff {d : ℕ}
    (a φ : Fin d → ℂ → ℂ) (ha : ∀ i, IsHarmonicU (a i) (φ i))
    (C : Fin d → ℝ) (hC0 : ∀ i, 0 ≤ C i)
    (hC : ∀ i u, u ∈ upperHalf → ‖a i u‖ ≤ C i)
    (Q : (Fin d → ℂ) × (Fin d → ℂ)) :
    IsBeltramiCoeff (finiteHarmonicComplexCoefficient a Q) univ (‖Q‖ * ∑ i, C i) := by
  have hmU : MeasurableSet upperHalf := measurableSet_lt measurable_const Complex.measurable_im
  have hmL : MeasurableSet {u : ℂ | u.im < 0} :=
    measurableSet_lt Complex.measurable_im measurable_const
  have hcj : MapsTo conj {u : ℂ | u.im < 0} upperHalf := by
    intro u hu
    change 0 < (conj u).im
    rw [Complex.conj_im]
    exact neg_pos.mpr hu
  have hU : ContinuousOn (fun u => ∑ i, Q.1 i * a i u) upperHalf :=
    continuousOn_finsetSum Finset.univ fun i _ =>
      continuousOn_const.mul (harmonicU_continuousOn (ha i))
  have hL : ContinuousOn (fun u => ∑ i, Q.2 i * conj (a i (conj u)))
      {u : ℂ | u.im < 0} :=
    continuousOn_finsetSum Finset.univ fun i _ =>
      continuousOn_const.mul (Complex.continuous_conj.comp_continuousOn
        ((harmonicU_continuousOn (ha i)).comp Complex.continuous_conj.continuousOn hcj))
  have hsplit : finiteHarmonicComplexCoefficient a Q = fun u =>
      upperHalf.indicator (fun v => ∑ i, Q.1 i * a i v) u +
        {v : ℂ | v.im < 0}.indicator (fun v => ∑ i, Q.2 i * conj (a i (conj v))) u := rfl
  constructor
  · rw [Measure.restrict_univ, hsplit]
    exact ((aestronglyMeasurable_indicator_iff hmU).2 (hU.aestronglyMeasurable hmU)).add
      ((aestronglyMeasurable_indicator_iff hmL).2 (hL.aestronglyMeasurable hmL))
  · exact Eventually.of_forall (finiteHarmonicComplexCoefficient_norm_le a C hC0 hC Q)

/-- On one actual finite parameter ball, the source's unchanged
normalizedSolution is a normalized solution of the displayed coefficient. -/
theorem finiteHarmonicComplexCoefficient_normalizedSolution {d : ℕ}
    (a φ : Fin d → ℂ → ℂ) (ha : ∀ i, IsHarmonicU (a i) (φ i)) :
    ∃ r : ℝ, 0 < r ∧ ∀ Q : (Fin d → ℂ) × (Fin d → ℂ), ‖Q‖ < r →
      IsNormalizedSolution (normalizedSolution (finiteHarmonicComplexCoefficient a Q))
        (finiteHarmonicComplexCoefficient a Q) := by
  choose C hC0 hC using fun i => harmonicU_bounded (ha i)
  have hsum0 : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC0 i
  refine ⟨1 / ((∑ i, C i) + 1), by positivity, ?_⟩
  intro Q hQ
  have hsmall : ‖Q‖ * ∑ i, C i < 1 := by
    calc
      _ ≤ ‖Q‖ * ((∑ i, C i) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < 1 := (lt_div_iff₀ (by positivity)).mp hQ
  exact QCV.qcv_ns_spec (mul_nonneg (norm_nonneg _) hsum0) hsmall
    (finiteHarmonicComplexCoefficient_isBeltramiCoeff a φ ha C hC0 hC Q)

end TakhtajanTeo
