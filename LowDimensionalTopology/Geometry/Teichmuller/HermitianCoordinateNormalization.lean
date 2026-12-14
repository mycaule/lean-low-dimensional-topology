module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Tactic.Ring

/-!
# Normalizing a positive Hermitian coefficient matrix

The inverse square root supplies an invertible complex frame in the original
finite coordinate vector space. The normalization is twice the first-linear
Hermitian pairing, as required for the underlying real metric.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder

namespace LowDimensionalTopology.Geometry.Teichmuller.HolomorphicNormalCoordinates

/-- The first-linear Hermitian pairing associated with a coefficient matrix. -/
def pairing {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) : ℂ :=
  ∑ j, ∑ k, u j * conj (v k) * M j k

/-- A positive Hermitian matrix has an invertible complex frame in which
twice its first-linear pairing has the identity coefficient matrix. -/
theorem exists_normalizingFrame {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : M.PosDef) :
    ∃ L : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ), ∀ j k : Fin n,
      2 * pairing M (L (Pi.single j 1)) (L (Pi.single k 1)) =
        if j = k then 1 else 0 := by
  classical
  let N := (M + M)ᵀ
  have hN : N.PosDef := (hM.add hM).transpose
  let S := CFC.sqrt N
  have hS : S.PosSemidef := (CFC.sqrt_nonneg N).posSemidef
  have hSS : S * S = N := CFC.sqrt_mul_sqrt_self N hN.posSemidef.nonneg
  have hunitS : IsUnit S := isUnit_mul_self_iff.mp (hSS.symm ▸ hN.isUnit)
  have hdetS : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hunitS
  let T := S⁻¹
  have hT : T.IsHermitian := hS.inv.isHermitian
  have hTS : T * S = 1 := Matrix.nonsing_inv_mul S hdetS
  have hST : S * T = 1 := Matrix.mul_nonsing_inv S hdetS
  have hTNT : T * N * T = 1 := by
    rw [← hSS, ← Matrix.mul_assoc, hTS, Matrix.one_mul, hST]
  have htranspose : Tᵀ * (M + M) * Tᵀ = 1 := by
    have ht := congrArg Matrix.transpose hTNT
    simpa only [N, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_one, Matrix.mul_assoc] using ht
  let e := Matrix.toLinearEquiv (Pi.basisFun ℂ (Fin n)) T
    (Matrix.isUnit_nonsing_inv_det S hdetS)
  let L := e.toContinuousLinearEquiv
  have hL (j i : Fin n) : L (Pi.single j 1) i = T i j := by
    change (Matrix.toLin (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n)) T
      (Pi.single j 1)) i = T i j
    simp only [Matrix.toLin_eq_toLin', Matrix.toLin'_apply,
      Matrix.mulVec_single_one, Matrix.col_apply]
  refine ⟨L, fun j k => ?_⟩
  have hentry : (Tᵀ * (M + M) * Tᵀ) j k =
      2 * pairing M (L (Pi.single j 1)) (L (Pi.single k 1)) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
      Finset.sum_mul, pairing, hL]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    rw [show conj (T l k) = T k l from hT.apply k l]
    ring
  rw [← hentry, htranspose, Matrix.one_apply]

end LowDimensionalTopology.Geometry.Teichmuller.HolomorphicNormalCoordinates
