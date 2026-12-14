module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter13.CircleCayley
public import Mathlib.Algebra.Polynomial.Roots

/-! # The two consecutive powers rule out a fixed fractional linear branch -/

@[expose] public section
noncomputable section

open Function Set Filter
open scoped Topology MatrixGroups OnePoint

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

open Polynomial

private def rowPoly (A : GL (Fin 2) ℂ) (i : Fin 2) : ℂ[X] :=
  C (A.val i 0) * X + C (A.val i 1)

private theorem eval_rowPoly (A : GL (Fin 2) ℂ) (i : Fin 2) (z : ℂ) :
    (rowPoly A i).eval z = A.val i 0 * z + A.val i 1 := by
  simp [rowPoly]

private theorem power_polynomial_ne (A : GL (Fin 2) ℂ) (n : ℕ) {d : ℂ} (hd : d ≠ 0)
    (h : rowPoly A 1 ≠ 0) :
    rowPoly A 0 ^ n - C d * (X ^ (n + 1) * rowPoly A 1 ^ n) ≠ 0 := by
  have h₁ : (rowPoly A 0).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · exact (natDegree_mul_le).trans (by simp)
    · simp
  intro he
  have he' := congrArg natDegree (sub_eq_zero.mp he)
  rw [natDegree_pow, natDegree_C_mul hd, natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ h),
    natDegree_X_pow] at he'
  have hn := Nat.mul_le_mul_left n h₁
  omega

/-- An actual finite value of the projectivity gives a nonzero denominator.
The two degrees are at most n and at least n+1, respectively. -/
theorem torus_finite_solutions (P : PGL(2, ℂ)) (n : ℕ) {d : ℂ} (hd : d ≠ 0) :
    {z : ℂ | ∃ w : ℂ, P • (z : OnePoint ℂ) = (w : OnePoint ℂ) ∧ w ^ n = d * z ^ (n + 1)}.Finite := by
  classical
  obtain ⟨A, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective P
  have finite_value (z w : ℂ)
      (he : Matrix.ProjGenLinGroup.mk A • (z : OnePoint ℂ) = (w : OnePoint ℂ)) :
      (rowPoly A 1).eval z ≠ 0 ∧ (rowPoly A 0).eval z = w * (rowPoly A 1).eval z := by
    rw [OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite] at he
    rw [eval_rowPoly, eval_rowPoly]
    split_ifs at he with hz
    · exact (OnePoint.infty_ne_coe w he).elim
    exact ⟨hz, (div_eq_iff hz).mp (OnePoint.coe_injective he)⟩
  by_cases h : rowPoly A 1 = 0
  · refine Set.finite_empty.subset ?_
    rintro z ⟨w, he, _⟩
    exact ((finite_value z w he).1 (by rw [h, eval_zero])).elim
  refine (finite_setOfPred_isRoot (power_polynomial_ne A n hd h)).subset ?_
  rintro z ⟨w, he, hw⟩
  change Polynomial.eval z _ = 0
  simp only [eval_sub, eval_pow, eval_mul, eval_C, eval_X, (finite_value z w he).2, mul_pow, hw]
  ring

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
