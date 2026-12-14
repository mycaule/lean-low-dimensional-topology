module

public import LowDimensionalTopology.Geometry.Quasiconformal.FiniteBoundaryCauchyFubini
public import LowDimensionalTopology.Geometry.Quasiconformal.FiniteBoundaryLocalization
public import LowDimensionalTopology.Geometry.Quasiconformal.FiniteBoundaryTrace

/-!
# Compact C1 Green identity for the prescribed finite boundary

Cauchy–Pompeiu represents the function by its actual Wirtinger derivative.
Fubini on each actual curve piece yields the prescribed winding integrals.
Their almost-everywhere indicator identity gives the domain integral.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Topology Complex

namespace LowDimensionalTopology.Geometry.Quasiconformal

open LowDimensionalTopology.Unproved.Quasiconformal

/-- The compact Cauchy–Pompeiu formula with the boundary-variable sign. -/
theorem compact_cauchy_representation {f : ℂ → ℂ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (w : ℂ) :
    f w = (1 / (Real.pi : ℂ)) * ∫ z : ℂ, LiZhongQC.dzbar f z / (w - z) := by
  rw [← LiZhongQC.cauchyT_dzbar_eq hf hc w, LiZhongQC.cauchyT]
  have heq : (fun z : ℂ => LiZhongQC.dzbar f z / (w - z)) =
      fun z => -(LiZhongQC.dzbar f z / (z - w)) := by
    funext z
    rw [← neg_sub z w, div_neg]
  rw [heq, integral_neg]
  ring

theorem jordanLoop_cauchy_density_integrable (γ : PiecewiseC1JordanLoop)
    {ψ : ℂ → ℂ} (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) :
    Integrable (fun z : ℂ => ψ z *
      jordanLoopIntegralDz γ (fun w => 1 / (w - z))) := by
  have hi (i : Fin γ.pieceCount) :=
    integrable_curve_cauchy_integral (jordanLoop_piece_lt γ i).le hψ hcψ
      γ.path.continuous_extend (jordanLoop_piece_deriv_continuous γ i)
  simpa only [jordanLoopIntegralDz, jordanLoopDzIntegrand, Finset.mul_sum] using
    integrable_finsetSum Finset.univ (fun i _ => hi i)

/-- The actual loop integral is the Cauchy-kernel pairing with the original
compact C1 function's Wirtinger derivative. -/
theorem jordanLoop_compact_cauchy (γ : PiecewiseC1JordanLoop) {f : ℂ → ℂ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    jordanLoopIntegralDz γ f = (1 / (Real.pi : ℂ)) *
      ∫ z : ℂ, LiZhongQC.dzbar f z *
        jordanLoopIntegralDz γ (fun w => 1 / (w - z)) := by
  let A (i : Fin γ.pieceCount) (z : ℂ) : ℂ :=
    ∫ t in γ.partition i.castSucc..γ.partition i.succ,
      jordanLoopDzIntegrand γ (fun w => 1 / (w - z)) i t
  have hψ := LiZhongQC.continuous_dzbar hf
  have hcψ := (finiteBoundary_wirtinger_compactSupport hc).1
  have hi (i : Fin γ.pieceCount) :
      Integrable (fun z => LiZhongQC.dzbar f z * A i z) :=
    integrable_curve_cauchy_integral (jordanLoop_piece_lt γ i).le hψ hcψ
      γ.path.continuous_extend (jordanLoop_piece_deriv_continuous γ i)
  have hp (i : Fin γ.pieceCount) :
      (∫ t in γ.partition i.castSucc..γ.partition i.succ,
        jordanLoopDzIntegrand γ f i t) =
      (1 / (Real.pi : ℂ)) * ∫ z : ℂ, LiZhongQC.dzbar f z * A i z := by
    calc
      (∫ t in γ.partition i.castSucc..γ.partition i.succ,
          jordanLoopDzIntegrand γ f i t) =
          (1 / (Real.pi : ℂ)) *
            ∫ t in γ.partition i.castSucc..γ.partition i.succ,
              (∫ z : ℂ, LiZhongQC.dzbar f z / (γ.path.extend t - z)) *
                derivWithin γ.path.extend
                  (Icc (γ.partition i.castSucc) (γ.partition i.succ)) t := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro t _
        dsimp only [jordanLoopDzIntegrand]
        rw [compact_cauchy_representation hf hc]
        ring
      _ = _ := congrArg (fun z : ℂ => (1 / (Real.pi : ℂ)) * z)
        (curve_cauchy_kernel_fubini (jordanLoop_piece_lt γ i).le hψ hcψ
          γ.path.continuous_extend (jordanLoop_piece_deriv_continuous γ i))
  calc
    jordanLoopIntegralDz γ f =
        ∑ i : Fin γ.pieceCount,
          (1 / (Real.pi : ℂ)) * ∫ z : ℂ, LiZhongQC.dzbar f z * A i z := by
      exact Finset.sum_congr rfl (fun i _ => hp i)
    _ = (1 / (Real.pi : ℂ)) *
        ∫ z : ℂ, ∑ i : Fin γ.pieceCount, LiZhongQC.dzbar f z * A i z := by
      rw [integral_finsetSum Finset.univ (fun i _ => hi i), Finset.mul_sum]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with z
      simp only [jordanLoopIntegralDz, Finset.mul_sum, A]

/-- The positive finite-boundary Green identity for globally C1 compact
functions, with all original boundary pieces and planar measure retained. -/
theorem finiteBoundary_compact_green_dzbar {D : Set ℂ} (hD : IsOpen D) {m : ℕ}
    {γ : Fin m → PiecewiseC1JordanLoop} (hb : IsPositiveFiniteJordanBoundary D γ)
    {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    (2 * Complex.I) * (∫ z in D, LiZhongQC.dzbar f z) =
      ∑ j : Fin m, jordanLoopIntegralDz (γ j) f := by
  have hψ := LiZhongQC.continuous_dzbar hf
  have hcψ := (finiteBoundary_wirtinger_compactSupport hc).1
  have hi (j : Fin m) := jordanLoop_cauchy_density_integrable (γ j) hψ hcψ
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hscale (z : ℂ) :
      (∑ j : Fin m, jordanLoopIntegralDz (γ j) (fun w => 1 / (w - z))) =
        (2 * (Real.pi : ℂ) * Complex.I) *
          (∑ j : Fin m, jordanLoopWindingIndex (γ j) z) := by
    simp only [jordanLoopWindingIndex, ← Finset.mul_sum]
    field_simp [hπ, Complex.I_ne_zero]
  symm
  calc
    (∑ j : Fin m, jordanLoopIntegralDz (γ j) f) =
        (1 / (Real.pi : ℂ)) * ∫ z : ℂ, LiZhongQC.dzbar f z *
          (∑ j : Fin m, jordanLoopIntegralDz (γ j) (fun w => 1 / (w - z))) := by
      simp_rw [jordanLoop_compact_cauchy _ hf hc, Finset.mul_sum]
      rw [integral_finsetSum Finset.univ (fun j _ => hi j), Finset.mul_sum]
    _ = (1 / (Real.pi : ℂ)) * ∫ z : ℂ,
        (2 * (Real.pi : ℂ) * Complex.I) * D.indicator (LiZhongQC.dzbar f) z := by
      congr 1
      apply integral_congr_ae
      filter_upwards [finiteBoundary_winding_ae_indicator hD hb] with z hz
      rw [hscale, hz]
      by_cases hzD : z ∈ D
      · simp only [indicator_of_mem hzD]
        ring
      · simp only [indicator_of_notMem hzD, mul_zero]
    _ = (2 * Complex.I) * ∫ z in D, LiZhongQC.dzbar f z := by
      rw [integral_const_mul, integral_indicator hD.measurableSet]
      field_simp [hπ]

end LowDimensionalTopology.Geometry.Quasiconformal
