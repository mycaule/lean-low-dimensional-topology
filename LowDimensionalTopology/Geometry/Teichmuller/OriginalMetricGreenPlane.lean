module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Tactic.Ring

/-!
# The planar integration and algebra for the original metric Green identity

The scalar calculation uses the full original Gram matrix. Compactly
supported directional derivatives have zero integral by the existing Haar
integration-by-parts theorem.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped BigOperators

namespace LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreen

/-- The real version of compact-support integration by parts on the complex plane. -/
theorem integral_directionalDeriv_eq_zero (φ : ℂ → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) (v : ℂ) :
    ∫ z : ℂ, fderiv ℝ φ z v = 0 := by
  have hc : Continuous (fun z : ℂ => fderiv ℝ φ z v) :=
    (hφ.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const)
  have hs : HasCompactSupport (fun z : ℂ => fderiv ℝ φ z v) :=
    (hsupp.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] ℝ => L v) (by simp)
  have hi : Integrable (fun z : ℂ => fderiv ℝ φ z v) := hc.integrable_of_hasCompactSupport hs
  have hz : Integrable (fun z : ℂ => fderiv ℝ (fun _ : ℂ => (1 : ℝ)) z v * φ z) := by
    simp only [fderiv_const_apply, zero_apply, zero_mul]
    exact integrable_zero _ _ _
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ : ℂ => (1 : ℝ)) (g := φ) (v := v) hz
    (by simpa only [one_mul] using hi)
    (by simpa only [one_mul] using hφ.continuous.integrable_of_hasCompactSupport hsupp)
    (fun _ _ => differentiableAt_const 1)
    (fun z _ => hφ.differentiable one_ne_zero z)
  simpa only [one_mul, fderiv_const_apply, zero_apply, zero_mul,
    integral_zero, neg_zero] using h

/-- Contracting the full metric Lie-coordinate expression separates the
metric-derivative term and the two derivatives of the given vector field. -/
theorem trace_metricLie_matrix
    (G Q : Matrix (Fin 2) (Fin 2) ℝ) (C : Fin 2 → ℝ)
    (dG : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (dC : Matrix (Fin 2) (Fin 2) ℝ)
    (hG : G 1 0 = G 0 1) (hQ : Q 1 0 = Q 0 1) :
    let L : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
      ∑ k : Fin 2, (C k * dG k i j + G i k * dC j k + G j k * dC i k)
    Matrix.trace (Q * L) =
      (∑ k : Fin 2, C k * Matrix.trace (Q * dG k)) +
        2 * ∑ i : Fin 2, ∑ j : Fin 2, (G * Q) i j * dC j i := by
  dsimp only
  change (∑ i : Fin 2, ∑ j : Fin 2, Q i j *
      (∑ k : Fin 2, (C k * dG k j i + G j k * dC i k + G i k * dC j k))) =
    (∑ k : Fin 2, C k * (∑ i : Fin 2, ∑ j : Fin 2, Q i j * dG k j i)) +
      2 * ∑ i : Fin 2, ∑ j : Fin 2, (∑ k : Fin 2, G i k * Q k j) * dC j i
  simp only [Fin.sum_univ_two, hG, hQ]
  ring

/-- The weighted divergence and Lie contractions combine into the exact
product-rule flux expression. This is the sign convention of the old contract. -/
theorem weighted_green_algebra
    (μ p : ℝ) (A dC dG : Matrix (Fin 2) (Fin 2) ℝ)
    (C δ : Fin 2 → ℝ) (D : Fin 2 → ℝ)
    (hμ : μ ≠ 0)
    (hp : p = (∑ i : Fin 2, C i * D i) +
      2 * ∑ i : Fin 2, ∑ j : Fin 2, A i j * dC j i)
    (hδ : ∀ i : Fin 2, δ i = μ⁻¹ * (∑ j : Fin 2, dG i j) - (1 / 2 : ℝ) * D i) :
    μ * (p + 2 * ∑ i : Fin 2, δ i * C i) =
      2 * ∑ i : Fin 2, ∑ j : Fin 2, (C i * dG i j + μ * A i j * dC j i) := by
  rw [hp]
  simp only [Fin.sum_univ_two, hδ]
  field_simp [hμ]
  ring

end LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreen
