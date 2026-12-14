module

public import LowDimensionalTopology.Statements.Teichmuller.FiniteKahlerCoordinateCurvature
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Tactic.Ring

/-!
# Real metric duality for the existing finite Kähler metric

The `sharp` in the original curvature contract is the genuine real metric
dual.  These calculations use its existing transposed inverse and the
normalization `metric = 2 Re hermitian`; no replacement metric is introduced.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate Matrix

namespace LowDimensionalTopology.Unproved.Teichmuller.FiniteKahlerCoordinateContract

theorem realLinearMap_eq_basis_sum {n : ℕ} (a : E n →ₗ[ℝ] ℝ) (w : E n) :
    a w = ∑ j, ((w j).re * a (basis j) +
      (w j).im * a (Complex.I • basis j)) := by
  classical
  have hs (j : Fin n) : Pi.single j (w j) =
      (w j).re • basis j + (w j).im • (Complex.I • basis j) := by
    ext k
    by_cases hk : k = j
    · subst k
      simp [basis, RCLike.real_smul_eq_coe_mul, Complex.re_add_im]
    · simp [basis, hk]
  have hw : w = ∑ j, ((w j).re • basis j +
      (w j).im • (Complex.I • basis j)) := by
    simp_rw [← hs]
    ext j
    simp
  calc
    a w = a (∑ j, ((w j).re • basis j +
        (w j).im • (Complex.I • basis j))) := congrArg a hw
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [map_add, map_smul, smul_eq_mul]

theorem hermitian_eq_vecMul_sum {n : ℕ} (H : Coeff n) (x u v : E n) :
    hermitian H x u v = ∑ k, (u ᵥ* H x) k * conj (v k) := by
  classical
  unfold hermitian
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  rfl

/-- The original `sharp` pairs to the given real-linear covector.
Invertibility alone suffices for this algebraic identity. -/
theorem metric_sharp {n : ℕ} (H : Coeff n) (x : E n)
    (hH : IsUnit (H x)) (a : E n →ₗ[ℝ] ℝ) (w : E n) :
    metric H x (sharp H x a) w = a w := by
  classical
  let d : Fin n → ℂ := fun j =>
    ((a (basis j) : ℂ) + Complex.I * (a (Complex.I • basis j) : ℂ)) / 2
  have hrow : (sharp H x a) ᵥ* H x = d := by
    change (d ᵥ* (H x)⁻¹) ᵥ* H x = d
    rw [Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hH),
      Matrix.vecMul_one]
  unfold metric
  rw [hermitian_eq_vecMul_sum, hrow]
  have hre : (∑ k, d k * conj (w k)).re = ∑ k, (d k * conj (w k)).re :=
    map_sum Complex.reCLM _ _
  rw [hre, Finset.mul_sum,
    realLinearMap_eq_basis_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [d]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- Dualizing the real metric covector recovers the original vector,
with the contract's factor two and inverse-index order unchanged. -/
theorem sharp_metric {n : ℕ} (H : Coeff n) (x : E n)
    (hH : IsUnit (H x)) (u : E n) :
    sharp H x (fun w => metric H x u w) = u := by
  classical
  have he (j : Fin n) : hermitian H x u (basis j) = (u ᵥ* H x) j := by
    rw [hermitian_eq_vecMul_sum]
    simp [basis, Pi.single_apply]
  have hi (j : Fin n) : hermitian H x u (Complex.I • basis j) =
      (u ᵥ* H x) j * (-Complex.I) := by
    rw [hermitian_eq_vecMul_sum, Finset.sum_eq_single j]
    · simp [basis]
    · intro k _ hkj
      simp [basis, hkj]
    · simp
  have hd (j : Fin n) :
      (((metric H x u (basis j) : ℝ) : ℂ) +
        Complex.I * ((metric H x u (Complex.I • basis j) : ℝ) : ℂ)) / 2 =
          (u ᵥ* H x) j := by
    unfold metric
    rw [he, hi]
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im]
  unfold sharp
  simp_rw [hd]
  change (u ᵥ* H x) ᵥ* (H x)⁻¹ = u
  rw [Matrix.vecMul_vecMul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hH),
    Matrix.vecMul_one]

/-- Testing against every vector determines the left metric slot. -/
theorem eq_of_metric_eq {n : ℕ} (H : Coeff n) (x : E n)
    (hH : IsUnit (H x)) (u v : E n)
    (h : ∀ w, metric H x u w = metric H x v w) : u = v := by
  calc
    u = sharp H x (fun w => metric H x u w) := (sharp_metric H x hH u).symm
    _ = sharp H x (fun w => metric H x v w) := congrArg (sharp H x) (funext h)
    _ = v := sharp_metric H x hH v

end LowDimensionalTopology.Unproved.Teichmuller.FiniteKahlerCoordinateContract
