module

public import LowDimensionalTopology.Geometry.Teichmuller.HermitianCoordinateNormalization
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Tactic.Module

/-!
# Finite first derivatives of a Hermitian metric

The real derivative splits into its complex and conjugate-linear coordinate
parts. The raised coefficient array gives an actual complex bilinear map;
its lower-slot symmetry and contraction identity are finite algebra.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Matrix
open scoped ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.HolomorphicNormalCoordinates

abbrev CoordinateSpace (n : ℕ) := Fin n → ℂ

/-- The complex-linear slot of a real-linear functional. -/
def holSlot {n : ℕ} (D : CoordinateSpace n →L[ℝ] ℂ) (l : Fin n) : ℂ :=
  (D (Pi.single l 1) - Complex.I * D (Pi.single l Complex.I)) / 2

/-- The conjugate-linear slot of the same real-linear functional. -/
def antiHolSlot {n : ℕ} (D : CoordinateSpace n →L[ℝ] ℂ) (l : Fin n) : ℂ :=
  (D (Pi.single l 1) + Complex.I * D (Pi.single l Complex.I)) / 2

/-- The full real derivative is determined by its two complex coordinate slots. -/
theorem realLinearMap_eq_wirtingerSum {n : ℕ} (D : CoordinateSpace n →L[ℝ] ℂ)
    (w : CoordinateSpace n) :
    D w = ∑ l, (w l * holSlot D l + conj (w l) * antiHolSlot D l) := by
  classical
  have hw : w = ∑ l, ((w l).re • (Pi.single l (1 : ℂ) : CoordinateSpace n) +
      (w l).im • (Pi.single l Complex.I : CoordinateSpace n)) := by
    ext j
    simp [Finset.sum_add_distrib, Pi.single_apply,
      RCLike.real_smul_eq_coe_mul, Complex.re_add_im]
  conv_lhs => rw [hw, map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_add, map_smul, map_smul]
  apply Complex.ext <;>
    simp [holSlot, antiHolSlot, RCLike.real_smul_eq_coe_mul,
      Complex.mul_re, Complex.mul_im] <;> ring

/-- Conjugating a real-linear functional exchanges its two complex slots. -/
theorem antiHolSlot_eq_conj_holSlot {n : ℕ}
    (D E : CoordinateSpace n →L[ℝ] ℂ) (h : ∀ w, E w = conj (D w)) (l : Fin n) :
    antiHolSlot D l = conj (holSlot E l) := by
  simp only [holSlot, antiHolSlot, h, map_div₀, map_sub, map_mul,
    Complex.conj_I, Complex.conj_conj, map_ofNat]
  ring

/-- A coefficient array is bundled as a genuine complex bilinear map. -/
def connectionBilinear {n : ℕ} (Γ : Fin n → Fin n → Fin n → ℂ) :
    CoordinateSpace n →L[ℂ] CoordinateSpace n →L[ℂ] CoordinateSpace n :=
  ∑ j, ∑ l,
    (ContinuousLinearMap.proj l : CoordinateSpace n →L[ℂ] ℂ).smulRight
      ((ContinuousLinearMap.proj j : CoordinateSpace n →L[ℂ] ℂ).smulRight
        (fun r => Γ r j l))

theorem connectionBilinear_apply {n : ℕ} (Γ : Fin n → Fin n → Fin n → ℂ)
    (u v : CoordinateSpace n) (r : Fin n) :
    connectionBilinear Γ u v r = ∑ j, ∑ l, Γ r j l * v j * u l := by
  simp only [connectionBilinear, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Symmetry of the lower coefficient slots is precisely symmetry of the
associated complex bilinear correction. -/
theorem connectionBilinear_symm {n : ℕ} (Γ : Fin n → Fin n → Fin n → ℂ)
    (hΓ : ∀ r j l, Γ r j l = Γ r l j) (u v : CoordinateSpace n) :
    connectionBilinear Γ u v = connectionBilinear Γ v u := by
  ext r
  rw [connectionBilinear_apply, connectionBilinear_apply, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  rw [hΓ r l j]
  ring

/-- Raising a coefficient derivative and contracting back against the same
metric gives the original derivative, also on arbitrary coordinate vectors. -/
theorem connectionBilinear_contract {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (Γ Z : Fin n → Fin n → Fin n → ℂ)
    (hΓ : ∀ j l k, (∑ r, Γ r j l * M r k) = Z j k l)
    (u v : CoordinateSpace n) (k : Fin n) :
    (∑ r, connectionBilinear Γ u v r * M r k) =
      ∑ j, ∑ l, v j * u l * Z j k l := by
  simp_rw [connectionBilinear_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  calc
    (∑ r, Γ r j l * v j * u l * M r k) =
        v j * u l * ∑ r, Γ r j l * M r k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = v j * u l * Z j k l := by rw [hΓ]

/-- The finite pairing has the same conjugate symmetry as its matrix. -/
theorem pairing_conj {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : M.IsHermitian) (u v : CoordinateSpace n) :
    conj (pairing M v u) = pairing M u v := by
  simp only [pairing, map_sum, map_mul, Complex.conj_conj]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [show conj (M k j) = M j k from hM.apply j k]
  ring

/-- Pairing the bilinear correction contracts its raised index. -/
theorem pairing_connection {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (Γ Z : Fin n → Fin n → Fin n → ℂ)
    (hΓ : ∀ j l k, (∑ r, Γ r j l * M r k) = Z j k l)
    (w u v : CoordinateSpace n) :
    pairing M (connectionBilinear Γ w u) v =
      ∑ j, ∑ k, u j * conj (v k) * (∑ l, w l * Z j k l) := by
  unfold pairing
  rw [Finset.sum_comm]
  calc
    (∑ k, ∑ r, connectionBilinear Γ w u r * conj (v k) * M r k) =
        ∑ k, conj (v k) * (∑ r, connectionBilinear Γ w u r * M r k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = ∑ k, conj (v k) * (∑ j, ∑ l, u j * w l * Z j k l) := by
      simp only [connectionBilinear_contract M Γ Z hΓ]
    _ = ∑ j, ∑ k, u j * conj (v k) * (∑ l, w l * Z j k l) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring

/-- Conjugate symmetry and the holomorphic raised-index contraction give
the entire real first-derivative compatibility identity. -/
theorem connectionBilinear_metricCompatible {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian)
    (D : Fin n → Fin n → CoordinateSpace n →L[ℝ] ℂ)
    (hD : ∀ j k w, D k j w = conj (D j k w))
    (Γ : Fin n → Fin n → Fin n → ℂ)
    (hΓ : ∀ j l k, (∑ r, Γ r j l * M r k) = holSlot (D j k) l)
    (w u v : CoordinateSpace n) :
    (∑ j, ∑ k, u j * conj (v k) * D j k w) =
      pairing M (connectionBilinear Γ w u) v +
        pairing M u (connectionBilinear Γ w v) := by
  let Z (j k l : Fin n) := holSlot (D j k) l
  have hsum (j k : Fin n) : D j k w =
      (∑ l, w l * Z j k l) + (∑ l, conj (w l) * conj (Z k j l)) := by
    rw [realLinearMap_eq_wirtingerSum]
    simp only [antiHolSlot_eq_conj_holSlot (D j k) (D k j) (hD j k),
      Finset.sum_add_distrib, Z]
  have hanti :
      (∑ j, ∑ k, u j * conj (v k) * (∑ l, conj (w l) * conj (Z k j l))) =
        conj (∑ j, ∑ k, v j * conj (u k) * (∑ l, w l * Z j k l)) := by
    simp only [map_sum, map_mul, Complex.conj_conj, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  simp_rw [hsum, mul_add, Finset.sum_add_distrib]
  rw [hanti, pairing_connection M Γ Z hΓ,
    ← pairing_conj M hM u (connectionBilinear Γ w v),
    pairing_connection M Γ Z hΓ]

end LowDimensionalTopology.Geometry.Teichmuller.HolomorphicNormalCoordinates
