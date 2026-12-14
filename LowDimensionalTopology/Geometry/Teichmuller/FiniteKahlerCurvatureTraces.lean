module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteKahlerRealMetricDuality
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Real traces of the finite mixed-curvature formula

Tracing in the actual real coordinate basis gives the factor two in the
Ricci and scalar formulas. These are algebraic consumers of the precise
mixed-curvature identification; they assert no unproved reality property.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped ComplexConjugate Matrix

namespace LowDimensionalTopology.Unproved.Teichmuller.FiniteKahlerCoordinateContract

variable {n : ℕ} (H : Coeff n) (x : E n)
    (hR : ∀ (u v w : E n) (j : Fin n),
      realCurvature H x u v w j = ∑ k, ∑ l, ∑ m,
        mixed H x j k l m * w k * (u l * conj (v m) - v l * conj (u m)))

include hR

/-- The two real coordinate directions in each complex slot trace to
twice the real part of the original Ricci coefficient pairing. -/
theorem realRicci_eq_pairing_of_componentFormula (u v : E n) :
    realRicci H x u v =
      2 * (∑ j, ∑ k, ricci H x j k * v j * conj (u k)).re := by
  classical
  let A (j : Fin n) := ∑ k, ∑ m, mixed H x j k j m * v k * conj (u m)
  let B (j : Fin n) := ∑ k, ∑ l, mixed H x j k l j * v k * u l
  have hbasis (j k : Fin n) : conj ((basis j : E n) k) = basis j k := by
    by_cases hk : k = j <;> simp [basis, hk]
  have haxis (j : Fin n) (c : ℂ) :
      realCurvature H x (c • basis j) u v j = c * A j - conj c * B j := by
    rw [hR]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, hbasis,
      mul_sub, Finset.sum_sub_distrib]
    simp only [basis, Pi.single_apply, mul_ite, ite_mul, Finset.sum_ite_irrel,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      zero_mul, mul_zero, Finset.sum_const_zero, mul_one]
    simp only [A, B, Finset.mul_sum]
    apply congrArg₂ (· - ·)
    · apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro m _
      ring
    · apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
  have he (j : Fin n) : realCurvature H x (basis j) u v j = A j - B j := by
    simpa only [one_smul, map_one, one_mul] using haxis j 1
  have hi (j : Fin n) : realCurvature H x (Complex.I • basis j) u v j =
      Complex.I * (A j + B j) := by
    rw [haxis, Complex.conj_I]
    ring
  have htrace (j : Fin n) : (realCurvature H x (basis j) u v j).re +
      (realCurvature H x (Complex.I • basis j) u v j).im = 2 * (A j).re := by
    rw [he, hi]
    simp [Complex.mul_im]; ring
  have hsum : (∑ j, A j) = ∑ k, ∑ m, ricci H x k m * v k * conj (u m) := by
    simp only [A, ricci, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
  calc
    realRicci H x u v = ∑ j, 2 * (A j).re := by
      unfold realRicci
      simp_rw [htrace]
    _ = 2 * (∑ j, A j).re := by
      rw [show (∑ j, A j).re = ∑ j, (A j).re from map_sum Complex.reCLM _ _,
        Finset.mul_sum]
    _ = _ := by rw [hsum]

/-- The diagonal trace formula is the unchanged Ricci quadratic expression. -/
theorem realRicci_self_of_componentFormula (v : E n) :
    realRicci H x v v = 2 * (ricciQ H x v).re :=
  realRicci_eq_pairing_of_componentFormula H x hR v v

omit hR in
theorem sharp_re_coordinate (j k : Fin n) :
    sharp H x (fun w => (w j).re) k = (1 / 2 : ℂ) * (H x)⁻¹ j k := by
  classical
  unfold sharp
  rw [Finset.sum_eq_single j]
  · simp [basis]
  · intro m _ hm
    simp [basis, Ne.symm hm]
  · simp

omit hR in
theorem sharp_im_coordinate (j k : Fin n) :
    sharp H x (fun w => (w j).im) k = (Complex.I / 2) * (H x)⁻¹ j k := by
  classical
  unfold sharp
  rw [Finset.sum_eq_single j]
  · simp [basis]
  · intro m _ hm
    simp [basis, Ne.symm hm]
  · simp

/-- Dualizing the two real coordinate covectors gives the original
inverse-matrix scalar contraction, with its factor two unchanged. -/
theorem realScalar_of_componentFormula (hH : (H x).IsHermitian) :
    realScalar H x = 2 * (bookScalar H x).re := by
  classical
  let Q (u v : E n) := ∑ j, ∑ k, ricci H x j k * v j * conj (u k)
  have hb (a : E n) (j : Fin n) :
      Q a (basis j) = ∑ k, ricci H x j k * conj (a k) := by
    simp [Q, basis, Pi.single_apply, mul_ite, ite_mul]
  have hi (a : E n) (j : Fin n) :
      Q a (Complex.I • basis j) = ∑ k, ricci H x j k * Complex.I * conj (a k) := by
    simp [Q, basis, Pi.single_apply, Pi.smul_apply, smul_eq_mul, mul_ite, ite_mul]
  have hrow (j : Fin n) :
      Q (sharp H x (fun w => (w j).re)) (basis j) +
        Q (sharp H x (fun w => (w j).im)) (Complex.I • basis j) =
      ∑ k, (H x)⁻¹ k j * ricci H x j k := by
    rw [hb, hi, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [sharp_re_coordinate, sharp_im_coordinate]
    simp only [map_mul, map_div₀, map_one, map_ofNat, Complex.conj_I]
    rw [show conj ((H x)⁻¹ j k) = (H x)⁻¹ k j from hH.inv.apply k j]
    ring_nf
    rw [Complex.I_sq]
    ring
  calc
    realScalar H x = ∑ j,
        2 * (Q (sharp H x (fun w => (w j).re)) (basis j) +
          Q (sharp H x (fun w => (w j).im)) (Complex.I • basis j)).re := by
      unfold realScalar
      simp only [realRicci_eq_pairing_of_componentFormula H x hR,
        Q, Complex.add_re, mul_add]
    _ = ∑ j, 2 * (∑ k, (H x)⁻¹ k j * ricci H x j k).re := by simp_rw [hrow]
    _ = 2 * (bookScalar H x).re := by
      unfold bookScalar
      rw [show (∑ j, ∑ k, (H x)⁻¹ k j * ricci H x j k).re =
          ∑ j, (∑ k, (H x)⁻¹ k j * ricci H x j k).re from
        map_sum Complex.reCLM _ _, Finset.mul_sum]

end LowDimensionalTopology.Unproved.Teichmuller.FiniteKahlerCoordinateContract
