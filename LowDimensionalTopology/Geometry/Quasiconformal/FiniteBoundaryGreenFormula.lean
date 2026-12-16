module

public import LowDimensionalTopology.Geometry.Quasiconformal.FiniteBoundaryCauchyIdentity

/-!
# Both Green identities for the original finite Jordan boundary

Compact localization agrees with the original C1 function near its entire
closed domain. The compact identity consequently transfers with the same
function, real derivatives, boundary pieces, and planar measure. Complex
conjugation supplies the second sign.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Topology Complex
open scoped ComplexConjugate

namespace LowDimensionalTopology.Geometry.Quasiconformal

/-- Localization transfers the compact C1 identity and both actual derivative
integrability statements to the original function near the bounded domain. -/
theorem finiteBoundary_green_dzbar {D : Set ℂ} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {m : ℕ} {γ : Fin m → PiecewiseC1JordanLoop}
    (hb : IsPositiveFiniteJordanBoundary D γ) {U : Set ℂ}
    (hU : IsOpen U) (hDU : closure D ⊆ U) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ 1 f U) :
    IntegrableOn (LiZhongQC.dzbar f) D (volume : Measure ℂ) ∧
      IntegrableOn (LiZhongQC.dz f) D (volume : Measure ℂ) ∧
      (2 * Complex.I) * (∫ z in D, LiZhongQC.dzbar f z) =
        ∑ j : Fin m, jordanLoopIntegralDz (γ j) f := by
  obtain ⟨F, hF, hcF, hFf⟩ :=
    exists_compact_contDiff_eq_near hDb.isCompact_closure hU hDU hf
  have hder (z : ℂ) (hz : z ∈ D) :
      LiZhongQC.dzbar F z = LiZhongQC.dzbar f z ∧
        LiZhongQC.dz F z = LiZhongQC.dz f z := by
    have heq := (hFf z (subset_closure hz)).fderiv_eq (𝕜 := ℝ)
    simp only [LiZhongQC.dzbar, LiZhongQC.dz, heq, and_self]
  obtain ⟨hcbar, hcz⟩ := finiteBoundary_wirtinger_compactSupport hcF
  have hbar : IntegrableOn (LiZhongQC.dzbar f) D (volume : Measure ℂ) :=
    ((LiZhongQC.continuous_dzbar hF).integrable_of_hasCompactSupport hcbar).integrableOn.congr_fun
      (fun z hz => (hder z hz).1) hD.measurableSet
  have hz : IntegrableOn (LiZhongQC.dz f) D (volume : Measure ℂ) :=
    ((LiZhongQC.continuous_dz hF).integrable_of_hasCompactSupport hcz).integrableOn.congr_fun
      (fun z hz => (hder z hz).2) hD.measurableSet
  refine ⟨hbar, hz, ?_⟩
  have h := finiteBoundary_compact_green_dzbar hD hb hF hcF
  have harea : (∫ z in D, LiZhongQC.dzbar F z) = ∫ z in D, LiZhongQC.dzbar f z :=
    setIntegral_congr_fun hD.measurableSet (fun z hz => (hder z hz).1)
  rw [harea] at h
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro j _
  unfold jordanLoopIntegralDz
  apply Finset.sum_congr rfl
  intro i _
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [jordanLoopDzIntegrand]
  rw [(hFf _ (frontier_subset_closure (finiteBoundary_extend_mem_frontier hb j t))).self_of_nhds]

/-- Conjugation exchanges the literal `dz` and `d(conj z)` boundary integrals. -/
theorem jordanLoopIntegralDz_conj (γ : PiecewiseC1JordanLoop) (f : ℂ → ℂ) :
    conj (jordanLoopIntegralDz γ (fun z => conj (f z))) = jordanLoopIntegralDbar γ f := by
  simp only [jordanLoopIntegralDz, jordanLoopIntegralDbar, map_sum,
    ← intervalIntegral.intervalIntegral_conj]
  apply Finset.sum_congr rfl
  intro i _
  apply intervalIntegral.integral_congr
  intro t _
  simp only [jordanLoopDzIntegrand, jordanLoopDbarIntegrand, map_mul, Complex.conj_conj]

/-- The exact registered finite-boundary Green proposition, including every
boundary integrability obligation and both signed identities. -/
theorem finiteBoundaryGreenFormula :
    ∀ (D : Set ℂ), IsOpen D → Bornology.IsBounded D →
      ∀ (m : ℕ) (γ : Fin m → PiecewiseC1JordanLoop),
        IsPositiveFiniteJordanBoundary D γ →
        ∀ (U : Set ℂ), IsOpen U → closure D ⊆ U →
          ∀ (f : ℂ → ℂ), ContDiffOn ℝ 1 f U →
            (∀ (j : Fin m) (i : Fin (γ j).pieceCount),
              IntervalIntegrable (jordanLoopDzIntegrand (γ j) f i) volume
                  ((γ j).partition i.castSucc) ((γ j).partition i.succ) ∧
                IntervalIntegrable (jordanLoopDbarIntegrand (γ j) f i) volume
                  ((γ j).partition i.castSucc) ((γ j).partition i.succ)) ∧
            IntegrableOn (LiZhongQC.dzbar f) D (volume : Measure ℂ) ∧
            IntegrableOn (LiZhongQC.dz f) D (volume : Measure ℂ) ∧
            (2 * Complex.I) * (∫ z in D, LiZhongQC.dzbar f z) =
              (∑ j : Fin m, jordanLoopIntegralDz (γ j) f) ∧
            (-2 * Complex.I) * (∫ z in D, LiZhongQC.dz f z) =
              (∑ j : Fin m, jordanLoopIntegralDbar (γ j) f) := by
  intro D hD hDb m γ hb U hU hDU f hf
  obtain ⟨hbar, hz, hfirst⟩ := finiteBoundary_green_dzbar hD hDb hb hU hDU hf
  refine ⟨fun j i => finiteBoundary_integrands_integrable hb hDU hf.continuousOn j i,
    hbar, hz, hfirst, ?_⟩
  have hcg : ContDiffOn ℝ 1 (fun z => conj (f z)) U :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn hf
  have h := (finiteBoundary_green_dzbar hD hDb hb hU hDU hcg).2.2
  have hder (z : ℂ) (hz : z ∈ D) :
      LiZhongQC.dzbar (fun w => conj (f w)) z = conj (LiZhongQC.dz f z) := by
    exact ((LiZhongQC.eq6_3
      ((hf.contDiffAt (hU.mem_nhds (hDU (subset_closure hz)))).differentiableAt
        one_ne_zero)).1).symm
  rw [setIntegral_congr_fun hD.measurableSet hder, integral_conj] at h
  have hconj := congrArg (starRingEnd ℂ) h
  simpa only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_conj, map_sum,
    jordanLoopIntegralDz_conj, mul_neg, neg_mul] using hconj

end LowDimensionalTopology.Geometry.Quasiconformal
