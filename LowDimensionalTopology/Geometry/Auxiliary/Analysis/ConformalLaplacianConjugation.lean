module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.ConformalLaplacian
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

/-!
# Reflection and the planar Laplacian

The orthogonal reflection given by complex conjugation preserves the planar
Laplacian and harmonicity. Composing the holomorphic chain rule with this
reflection retains the antiholomorphic branch needed by metric isometries.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology InnerProductSpace
open scoped ComplexConjugate

namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis

/-- Reflection by complex conjugation preserves the planar Laplacian.
The derivative transport under a continuous linear equivalence also covers
the totalized derivative at nonsmooth points. -/
theorem laplacian_comp_conj (G : ℂ → ℝ) (z : ℂ) :
    Laplacian.laplacian (fun w => G (conj w)) z =
      Laplacian.laplacian G (conj z) := by
  have hiter : iteratedFDeriv ℝ 2 (G ∘ Complex.conjCLE) z =
      (iteratedFDeriv ℝ 2 G (conj z)).compContinuousLinearMap
        (fun _ => (Complex.conjCLE : ℂ →L[ℝ] ℂ)) := by
    simpa only [Set.preimage_univ, iteratedFDerivWithin_univ, Complex.conjCLE_apply] using
      Complex.conjCLE.iteratedFDerivWithin_comp_right G uniqueDiffOn_univ
        (Set.mem_univ (conj z)) 2
  have hconj (w : ℂ) : (Complex.conjCLE : ℂ →L[ℝ] ℂ) w = conj w := by
    change Complex.conjCLE w = conj w
    exact Complex.conjCLE_apply w
  change Laplacian.laplacian (G ∘ Complex.conjCLE) z = _
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  rw [hiter]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    hconj, map_one, Complex.conj_I, map_neg, neg_apply, neg_neg]

/-- Harmonicity is preserved by reflection without choosing an orientation. -/
theorem harmonicAt_comp_conj {G : ℂ → ℝ} {z : ℂ}
    (hG : HarmonicAt G (conj z)) : HarmonicAt (fun w => G (conj w)) z := by
  refine ⟨hG.1.comp z Complex.conjCLE.contDiff.contDiffAt, ?_⟩
  have ht : Tendsto (conj : ℂ → ℂ) (𝓝 z) (𝓝 (conj z)) :=
    Complex.continuous_conj.continuousAt.tendsto
  filter_upwards [ht hG.2] with w hw
  change Laplacian.laplacian (fun t => G (conj t)) w = 0
  rw [laplacian_comp_conj]
  exact hw

/-- The same local chain rule in the antiholomorphic branch. -/
theorem laplacian_comp_analyticAt_conj {G : ℂ → ℝ} {F : ℂ → ℂ} {z : ℂ}
    (hG : ContDiffAt ℝ 2 G (F z)) (hF : AnalyticAt ℂ (F ∘ conj) (conj z)) :
    Laplacian.laplacian (fun w => G (F w)) z =
      ‖deriv (F ∘ conj) (conj z)‖ ^ 2 * Laplacian.laplacian G (F z) := by
  have hG' : ContDiffAt ℝ 2 G ((F ∘ conj) (conj z)) := by
    simpa only [Function.comp_apply, Complex.conj_conj] using hG
  calc
    _ = Laplacian.laplacian (fun w => G ((F ∘ conj) w)) (conj z) := by
      simpa only [Function.comp_apply, Complex.conj_conj] using
        laplacian_comp_conj (fun w => G ((F ∘ conj) w)) z
    _ = _ := by
      simpa only [Function.comp_apply, Complex.conj_conj] using
        laplacian_comp_analyticAt hG' hF

end LowDimensionalTopology.Geometry.Auxiliary.Analysis
