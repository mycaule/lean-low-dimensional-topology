/-
Finite-frame instantiation of QCV.qcv_plane_hasFDerivAt and its recentering
proof QCV.qcv_plane_two_param_general, from
xiaodaonaoyangyang-prog/takhtajan_teo_wp, TakhtajanTeo/Ch1/QCVariationPlane.lean,
commit 8f343944cb72613d5e5b76e23e6717ee06079637 (Apache-2.0).
The joint analyticity proof consumes the original bha_analyticOnNhd.
All conclusions concern fixed spatial evaluations of the same actual
normalizedSolution. No spatial-derivative or integrated-density regularity
is assumed or concluded.
-/
module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.FiniteHarmonicComplexCoefficient
public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.BanachHolomorphicAnalytic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter Metric
open scoped ComplexConjugate BigOperators ContDiff

namespace TakhtajanTeo
open LiZhongQC

/-- The actual finite complexification has the source first variation in
every parameter direction, at every coefficient satisfying its proved bound. -/
theorem finiteHarmonicComplexCoefficient_solution_hasFDerivAt {d : ℕ}
    (a φ : Fin d → ℂ → ℂ) (ha : ∀ i, IsHarmonicU (a i) (φ i))
    (C : Fin d → ℝ) (hC0 : ∀ i, 0 ≤ C i)
    (hC : ∀ i u, u ∈ upperHalf → ‖a i u‖ ≤ C i)
    (Q₀ : (Fin d → ℂ) × (Fin d → ℂ)) (hQ : ‖Q₀‖ * ∑ i, C i < 1) (z : ℂ) :
    ∃ L : ((Fin d → ℂ) × (Fin d → ℂ)) →L[ℂ] ℂ,
      HasFDerivAt (fun Q => normalizedSolution (finiteHarmonicComplexCoefficient a Q) z) L Q₀ ∧
      ∀ v, L v = ahVar (ahT_dot (finiteHarmonicComplexCoefficient a v)
        (finiteHarmonicComplexCoefficient a Q₀)
        (normalizedSolution (finiteHarmonicComplexCoefficient a Q₀)))
        (normalizedSolution (finiteHarmonicComplexCoefficient a Q₀) z) := by
  have hM : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC0 i
  have hk : 0 ≤ ‖Q₀‖ * ∑ i, C i := mul_nonneg (norm_nonneg _) hM
  have hg := finiteHarmonicComplexCoefficient_isBeltramiCoeff a φ ha C hC0 hC Q₀
  have hT : ∀ v : (Fin d → ℂ) × (Fin d → ℂ),
      IsBeltramiCoeff (finiteHarmonicComplexCoefficient a v) univ ((∑ i, C i) * ‖v‖) := by
    intro v
    simpa only [mul_comm] using
      finiteHarmonicComplexCoefficient_isBeltramiCoeff a φ ha C hC0 hC v
  have hTlin : ∀ (c : ℂ) (v₁ v₂ : (Fin d → ℂ) × (Fin d → ℂ)),
      finiteHarmonicComplexCoefficient a (c • v₁ + v₂) =ᵐ[volume]
        fun u => c * finiteHarmonicComplexCoefficient a v₁ u +
          finiteHarmonicComplexCoefficient a v₂ u := by
    intro c v₁ v₂
    refine Eventually.of_forall fun u => ?_
    rw [add_comm (c • v₁) v₂, finiteHarmonicComplexCoefficient_affine]
    exact add_comm _ _
  obtain ⟨L, hLv, hL⟩ := QCV.qcv_plane_hasFDerivAt hk hQ hg
    (QCV.qcv_ns_spec hk hQ hg) (finiteHarmonicComplexCoefficient a) hM hT hTlin z
  refine ⟨L, ?_, hLv⟩
  have hadd : ∀ v : (Fin d → ℂ) × (Fin d → ℂ),
      (fun u => finiteHarmonicComplexCoefficient a Q₀ u +
        finiteHarmonicComplexCoefficient a v u) =
      finiteHarmonicComplexCoefficient a (Q₀ + v) := by
    intro v
    symm
    simpa only [one_smul, one_mul] using
      finiteHarmonicComplexCoefficient_affine a Q₀ v 1
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simpa only [zero_add, hadd, add_zero] using
    (hasFDerivAt_iff_isLittleO_nhds_zero.1 hL)

/-- Joint analyticity in all finite parameters, on the explicit ball
already controlled by the genuine frame bounds. The spatial point is arbitrary. -/
theorem finiteHarmonicComplexCoefficient_solution_analyticOnNhd {d : ℕ}
    (a φ : Fin d → ℂ → ℂ) (ha : ∀ i, IsHarmonicU (a i) (φ i))
    (C : Fin d → ℝ) (hC0 : ∀ i, 0 ≤ C i)
    (hC : ∀ i u, u ∈ upperHalf → ‖a i u‖ ≤ C i) (z : ℂ) :
    AnalyticOnNhd ℂ
      (fun Q => normalizedSolution (finiteHarmonicComplexCoefficient a Q) z)
      (ball 0 (1 / ((∑ i, C i) + 1))) := by
  apply bha_analyticOnNhd isOpen_ball
  intro Q hQ
  have hQ' : ‖Q‖ < 1 / ((∑ i, C i) + 1) := mem_ball_zero_iff.mp hQ
  have hM : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC0 i
  have hsmall : ‖Q‖ * ∑ i, C i < 1 := by
    calc
      _ ≤ ‖Q‖ * ((∑ i, C i) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < 1 := (lt_div_iff₀ (by positivity)).mp hQ'
  obtain ⟨L, hL, -⟩ :=
    finiteHarmonicComplexCoefficient_solution_hasFDerivAt a φ ha C hC0 hC Q hsmall z
  exact hL.differentiableAt.differentiableWithinAt

/-- Harmonicity supplies the bounds: one positive finite parameter ball
works for every spatial evaluation, with joint complex analyticity and real C∞.
This does not assert regularity of the spatial derivatives or the WP integral. -/
theorem finiteHarmonicComplexCoefficient_solution_regular {d : ℕ}
    (a φ : Fin d → ℂ → ℂ) (ha : ∀ i, IsHarmonicU (a i) (φ i)) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ,
      AnalyticOnNhd ℂ
        (fun Q => normalizedSolution (finiteHarmonicComplexCoefficient a Q) z) (ball 0 r) ∧
      ContDiffOn ℝ ∞
        (fun Q => normalizedSolution (finiteHarmonicComplexCoefficient a Q) z) (ball 0 r) := by
  choose C hC0 hC using fun i => harmonicU_bounded (ha i)
  have hM : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC0 i
  refine ⟨1 / ((∑ i, C i) + 1), by positivity, ?_⟩
  intro z
  have hc := finiteHarmonicComplexCoefficient_solution_analyticOnNhd a φ ha C hC0 hC z
  have hr : AnalyticOnNhd ℝ
      (fun Q => normalizedSolution (finiteHarmonicComplexCoefficient a Q) z)
      (ball 0 (1 / ((∑ i, C i) + 1))) := hc.restrictScalars
  exact ⟨hc, hr.contDiffOn_of_completeSpace⟩

end TakhtajanTeo
