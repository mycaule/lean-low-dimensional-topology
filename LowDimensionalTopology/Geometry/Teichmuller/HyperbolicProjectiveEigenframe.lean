/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Teichmuller.HyperbolicRawEigenframe

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Topology
namespace LowDimensionalTopology.Geometry.Teichmuller

/-- A hyperbolic raw projective family has a local positive analytic frame
without any sign assumption on the original trace. One CONSTANT representative
sign is selected at the chosen base point; it is never a parameter-dependent
analytic eigenvector or sign certificate. -/
theorem rawHyperbolic_exists_local_analytic_projective_eigenframe {n : ℕ}
    {A : (Fin n → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {v : Fin n → ℝ}
    (hA : ∀ i j, AnalyticAt ℝ (fun x => A x i j) v)
    (hdet : 0 < (A v).det) (hdisc : 0 < rawHyperbolicDiscriminant (A v)) :
    ∃ (ε : ℝ) (V : (Fin n → ℝ) → Matrix (Fin 2) (Fin 2) ℝ),
      (ε = 1 ∨ ε = -1) ∧
      (∀ i j, AnalyticAt ℝ (fun x => V x i j) v) ∧
      ∀ᶠ x in 𝓝 v, 0 < (V x).det ∧
        0 < rawHyperbolicEigenMinus (ε • A x) ∧
        rawHyperbolicEigenMinus (ε • A x) < rawHyperbolicEigenPlus (ε • A x) ∧
        (ε • A x) * V x = V x *
          !![rawHyperbolicEigenPlus (ε • A x), 0; 0, rawHyperbolicEigenMinus (ε • A x)] := by
  by_cases ht : 0 < Matrix.trace (A v)
  · obtain ⟨V, hV, hnear⟩ := rawHyperbolic_exists_local_analytic_eigenframe hA ht hdet hdisc
    exact ⟨1, V, Or.inl rfl, hV, by simpa only [one_smul] using hnear⟩
  · have htne : Matrix.trace (A v) ≠ 0 := by
      intro hzero
      have hd := hdisc
      dsimp only [rawHyperbolicDiscriminant] at hd
      rw [hzero] at hd
      norm_num at hd
      linarith
    have hneg : Matrix.trace (A v) < 0 := lt_of_le_of_ne (le_of_not_gt ht) htne
    let B : (Fin n → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun x => -A x
    have hB : ∀ i j, AnalyticAt ℝ (fun x => B x i j) v := by
      intro i j
      simpa only [B, Matrix.neg_apply, Pi.neg_def] using (hA i j).neg
    have hBt : 0 < Matrix.trace (B v) := by
      simpa only [B, Matrix.trace_neg] using neg_pos.mpr hneg
    have hBd : 0 < (B v).det := by simpa [B, Matrix.det_neg] using hdet
    have hBD : 0 < rawHyperbolicDiscriminant (B v) := by
      simpa [B, rawHyperbolicDiscriminant, Matrix.trace_neg, Matrix.det_neg] using hdisc
    obtain ⟨V, hV, hnear⟩ := rawHyperbolic_exists_local_analytic_eigenframe hB hBt hBd hBD
    exact ⟨-1, V, Or.inr rfl, hV, by simpa only [B, neg_one_smul] using hnear⟩

end LowDimensionalTopology.Geometry.Teichmuller
