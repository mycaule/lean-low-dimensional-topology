module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter10.PencilRightGroups
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section
noncomputable section

open Set
open scoped MatrixGroups

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

inductive PencilGroupKind where
  | additive
  | split
  | circular
  deriving DecidableEq

variable {F E : Type*} [Field F] [Field E]

@[expose] def PencilGroupKind.generator (k : PencilGroupKind) : PencilMatrix F :=
  match k with
  | .additive => !![0, 1; 0, 0]
  | .split => !![1, 0; 0, 0]
  | .circular => !![0, -1; 1, 0]

@[expose] def PencilGroupKind.matrix (k : PencilGroupKind) (q p : F) : PencilMatrix F :=
  match k with
  | .additive => !![p, q; 0, p]
  | .split => !![q, 0; 0, p]
  | .circular => !![p, -q; q, p]

@[expose] def PencilGroupKind.numerator (k : PencilGroupKind) (p q : F) : F :=
  match k with
  | .split => p + q
  | _ => q

theorem PencilGroupKind.matrix_numerator (k : PencilGroupKind) (p q : F) :
    k.matrix (k.numerator p q) p = p • 1 + q • k.generator := by
  cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [PencilGroupKind.matrix, PencilGroupKind.numerator, PencilGroupKind.generator]

theorem PencilGroupKind.matrix_det_ne_zero [LinearOrder F] [IsStrictOrderedRing F]
    (k : PencilGroupKind) (q p : F) : (k.matrix q p).det ≠ 0 ↔
      match k with
      | .additive => p ≠ 0
      | .split => q ≠ 0 ∧ p ≠ 0
      | .circular => q ≠ 0 ∨ p ≠ 0 := by
  cases k with
  | additive => simp [PencilGroupKind.matrix, Matrix.det_fin_two]
  | split => simp [PencilGroupKind.matrix, Matrix.det_fin_two]
  | circular =>
    simp only [PencilGroupKind.matrix, Matrix.det_fin_two_of, neg_mul, sub_neg_eq_add, ne_eq,
      mul_self_add_mul_self_eq_zero]
    exact not_and_or.trans or_comm

theorem PencilGroupKind.matrix_mul (k : PencilGroupKind) (q p v u : F) :
    k.matrix q p * k.matrix v u =
      match k with
      | .additive => k.matrix (p * v + q * u) (p * u)
      | .split => k.matrix (q * v) (p * u)
      | .circular => k.matrix (p * v + q * u) (p * u - q * v) := by
  cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [PencilGroupKind.matrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

structure PencilNormalForm (C : PencilMatrix F) where
  kind : PencilGroupKind
  basis : GL (Fin 2) F
  shift : F
  scale : F
  scale_ne_zero : scale ≠ 0
  intertwine : C * (basis : PencilMatrix F) =
    (basis : PencilMatrix F) * (shift • 1 + scale • kind.generator)

private def companion (d : F) : PencilMatrix F := !![0, d; 1, 0]

private theorem exists_companion_basis [CharZero F] (a b c : F) (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ G : GL (Fin 2) F, !![a, b; c, -a] * (G : PencilMatrix F) =
      (G : PencilMatrix F) * companion (a ^ 2 + b * c) := by
  let B (x y : F) : PencilMatrix F := !![x, a * x + b * y; y, c * x - a * y]
  have hdet : ∃ x y, (B x y).det ≠ 0 := by
    by_cases hc : c = 0
    · by_cases hb : b = 0
      · have ha := hn.resolve_right (by simp [hb, hc])
        refine ⟨1, 1, ?_⟩
        intro h
        simp only [B, Matrix.det_fin_two_of, hb, hc] at h
        exact ha (by linear_combination -h / 2)
      · exact ⟨0, 1, by simpa [B, Matrix.det_fin_two] using hb⟩
    · exact ⟨1, 0, by simpa [B, Matrix.det_fin_two] using hc⟩
  obtain ⟨x, y, hxy⟩ := hdet
  refine ⟨.mkOfDetNeZero (B x y) hxy, ?_⟩
  change !![a, b; c, -a] * B x y = B x y * companion (a ^ 2 + b * c)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B, companion, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem companion_standard_form [CharZero F] [IsRealClosed F] (d : F) :
    ∃ (k : PencilGroupKind) (Q : GL (Fin 2) F) (s r : F), r ≠ 0 ∧
      companion d * (Q : PencilMatrix F) = (Q : PencilMatrix F) * (s • 1 + r • k.generator) := by
  by_cases hd : d = 0
  · subst d
    let T : PencilMatrix F := !![0, 1; 1, 0]
    refine ⟨.additive, .mkOfDetNeZero T (by simp [T, Matrix.det_fin_two]), 0, 1, one_ne_zero, ?_⟩
    change companion 0 * T = T * ((0 : F) • 1 + (1 : F) • PencilGroupKind.additive.generator)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T, companion, PencilGroupKind.generator, Matrix.mul_apply, Fin.sum_univ_two]
  rcases IsRealClosed.isSquare_or_isSquare_neg d with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hn : r ≠ 0 := fun hz ↦ hd (by simpa [hz] using hr)
    let T : PencilMatrix F := !![r, -r; 1, 1]
    have hT : T.det ≠ 0 := by
      simpa only [T, Matrix.det_fin_two_of, mul_one, sub_neg_eq_add, ← two_mul] using
        mul_ne_zero (two_ne_zero : (2 : F) ≠ 0) hn
    refine ⟨.split, .mkOfDetNeZero T hT, -r, 2 * r, mul_ne_zero two_ne_zero hn, ?_⟩
    change companion d * T = T * ((-r) • 1 + (2 * r) • PencilGroupKind.split.generator)
    rw [hr]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T, companion, PencilGroupKind.generator, Matrix.mul_apply, Fin.sum_univ_two, hn] <;>
      ring
  · have hn : r ≠ 0 := fun hz ↦ hd (neg_eq_zero.mp (by simpa [hz] using hr))
    have hneg : d = -(r * r) := (neg_neg d).symm.trans (congrArg Neg.neg hr)
    let T : PencilMatrix F := !![r, 0; 0, 1]
    refine ⟨.circular, .mkOfDetNeZero T (by simpa [T, Matrix.det_fin_two] using hn),
      0, r, hn, ?_⟩
    change companion d * T = T * ((0 : F) • 1 + r • PencilGroupKind.circular.generator)
    rw [hneg]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T, companion, PencilGroupKind.generator, Matrix.mul_apply, Fin.sum_univ_two]

theorem exists_pencil_normal_form [CharZero F] [IsRealClosed F] {C : PencilMatrix F}
    (hC : C ∉ range (Matrix.scalar (Fin 2))) : Nonempty (PencilNormalForm C) := by
  let m := (C 0 0 + C 1 1) / 2
  let a := (C 0 0 - C 1 1) / 2
  let b := C 0 1
  let c := C 1 0
  let N : PencilMatrix F := !![a, b; c, -a]
  have he : C = m • 1 + N := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [m, a, b, c, N] <;> ring
  have hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
    by_contra! h
    obtain ⟨ha, hb, hc⟩ := h
    apply hC
    apply TauCeti.mem_range_scalar_fin_two_iff.mpr
    refine ⟨hb, hc, ?_⟩
    change (C 0 0 - C 1 1) / 2 = 0 at ha
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp ha).resolve_right two_ne_zero)
  obtain ⟨G, hG⟩ := exists_companion_basis a b c hn
  obtain ⟨k, Q, p, q, hq, hQ⟩ := companion_standard_form (a ^ 2 + b * c)
  refine ⟨⟨k, G * Q, m + p, q, hq, ?_⟩⟩
  change C * (G.val * Q.val) = (G.val * Q.val) * ((m + p) • 1 + q • k.generator)
  calc
    _ = m • (G.val * Q.val) + (N * G.val) * Q.val := by
      rw [he, add_mul, Matrix.smul_mul, one_mul, Matrix.mul_assoc]
    _ = m • (G.val * Q.val) + G.val * (Q.val * (p • 1 + q • k.generator)) := by
      rw [show N * G.val = G.val * companion (a ^ 2 + b * c) from hG,
        Matrix.mul_assoc, hQ]
    _ = _ := by
      simp only [← Matrix.mul_assoc, mul_add, Matrix.mul_smul, mul_one, add_smul]
      abel

end LowDimensionalTopology.Geometry.GeodesicRigidity
