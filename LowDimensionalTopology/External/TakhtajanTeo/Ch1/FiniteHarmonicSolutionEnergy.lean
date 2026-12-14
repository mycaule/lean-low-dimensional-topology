/-
Finite-frame instantiation of wr_ns_qc (Part C, credited to 下属5) from
xiaodaonaoyangyang-prog/takhtajan_teo_wp, TakhtajanTeo/Ch1/WRegFoundation.lean,
commit 8f343944cb72613d5e5b76e23e6717ee06079637 (Apache-2.0).
The local energy estimate calls the existing LiZhongQC abW_energy theorem
and the proved compact image bound for the same actual normalizedSolution.
No C1, global harmonic L2, or tail estimate is assumed.
-/
module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.FiniteHarmonicSolutionContinuity

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter Metric Topology
open scoped ENNReal NNReal ComplexConjugate BigOperators

namespace TakhtajanTeo
open LiZhongQC

/-- One genuine coefficient bound and one QC constant control the actual
finite normalized family on the entire explicit closed parameter ball. -/
theorem finiteHarmonicComplexCoefficient_solution_uniformQC {d : ℕ}
    (a φ : Fin d → ℂ → ℂ) (ha : ∀ i, IsHarmonicU (a i) (φ i))
    (C : Fin d → ℝ) (hC0 : ∀ i, 0 ≤ C i)
    (hC : ∀ i u, u ∈ upperHalf → ‖a i u‖ ≤ C i) :
    let k : ℝ := (∑ i, C i) / ((∑ i, C i) + 1)
    0 ≤ k ∧ k < 1 ∧
      ∀ Q ∈ closedBall (0 : (Fin d → ℂ) × (Fin d → ℂ)) (1 / ((∑ i, C i) + 1)),
        IsBeltramiCoeff (finiteHarmonicComplexCoefficient a Q) univ k ∧
        IsKQCNormalizedPlane (normalizedSolution (finiteHarmonicComplexCoefficient a Q))
          ((1 + k) / (1 - k)) := by
  let k : ℝ := (∑ i, C i) / ((∑ i, C i) + 1)
  have hM : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC0 i
  have hk0 : 0 ≤ k := by dsimp [k]; positivity
  have hk1 : k < 1 := by
    dsimp [k]
    exact (div_lt_one (by positivity)).2 (by linarith)
  refine ⟨hk0, hk1, ?_⟩
  intro Q hQ
  have hb := finiteHarmonicComplexCoefficient_isBeltramiCoeff a φ ha C hC0 hC Q
  have hB : IsBeltramiCoeff (finiteHarmonicComplexCoefficient a Q) univ k := by
    refine ⟨hb.1, hb.2.mono fun u hu => hu.trans ?_⟩
    calc
      ‖Q‖ * ∑ i, C i ≤ (1 / ((∑ i, C i) + 1)) * ∑ i, C i :=
        mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hQ) hM
      _ = k := by dsimp [k]; ring
  refine ⟨hB, ?_⟩
  obtain ⟨f, hf, hfK, -⟩ := thm13_7_normalized_existence hk0 hk1 hB
  rw [QCV.qcv_ns_eq hk0 hk1 hB hf]
  exact ⟨hfK, hf.2.1, hf.2.2.1, hf.2.2.2.1⟩

/-- The actual spatial derivatives have a uniform local L2 energy bound on
each compact spatial set and each smaller closed parameter ball. No smoothness
of the spatial derivative is required. -/
theorem finiteHarmonicComplexCoefficient_solution_energy_bound {d : ℕ}
    (a φ : Fin d → ℂ → ℂ) (ha : ∀ i, IsHarmonicU (a i) (φ i)) :
    ∃ r : ℝ, 0 < r ∧ ∀ S : Set ℂ, IsCompact S → ∀ ρ : ℝ, ρ < r →
      ∃ B : ℝ≥0∞, B < ∞ ∧
        ∀ Q ∈ closedBall (0 : (Fin d → ℂ) × (Fin d → ℂ)) ρ,
          ∫⁻ z in S, ‖dz (normalizedSolution (finiteHarmonicComplexCoefficient a Q)) z‖ₑ ^
            (2 : ℝ) ≤ B := by
  choose C hC0 hC using fun i => harmonicU_bounded (ha i)
  have hM : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC0 i
  obtain ⟨-, -, hQC⟩ := finiteHarmonicComplexCoefficient_solution_uniformQC a φ ha C hC0 hC
  let k : ℝ := (∑ i, C i) / ((∑ i, C i) + 1)
  let K : ℝ := (1 + k) / (1 - k)
  have hc := finiteHarmonicComplexCoefficient_solution_continuousOn a φ ha C hC0 hC
  refine ⟨1 / ((∑ i, C i) + 1), by positivity, ?_⟩
  intro S hS ρ hρ
  have hcompact := (isCompact_closedBall (0 : (Fin d → ℂ) × (Fin d → ℂ)) ρ).prod hS
  obtain ⟨M, hbound⟩ := hcompact.exists_bound_of_continuousOn
    (hc.mono (prod_mono (closedBall_subset_ball hρ) (subset_univ S)))
  refine ⟨ENNReal.ofReal K * volume (closedBall (0 : ℂ) M),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top, ?_⟩
  intro Q hQ
  have hQR := closedBall_subset_closedBall hρ.le hQ
  refine (abW_energy (hQC Q hQR).2.1 hS.isClosed.measurableSet (subset_univ S)).trans ?_
  apply mul_le_mul_right
  apply measure_mono
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_closedBall, dist_zero_right]
  exact hbound (Q, z) ⟨hQ, hz⟩

end TakhtajanTeo
