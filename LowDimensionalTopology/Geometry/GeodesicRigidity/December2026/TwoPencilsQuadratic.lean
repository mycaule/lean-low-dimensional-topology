module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.PencilData
public import Mathlib.Algebra.Polynomial.Roots

/-! # The quadratic identity for two pencils in adapted target coordinates -/

@[expose] public section
noncomputable section

open Set Matrix Polynomial

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

open Envelope

abbrev PencilForm := Column →ₗ[ℝ] ℝ

def pencilQuadratic (p q r s : PencilForm) (x : Column) : Column :=
  ![p x * s x, q x * r x, -(p x * r x)]

theorem pencil_equation (p q r s : PencilForm) (w x : Column) :
    w ⬝ᵥ pencilQuadratic p q r s x =
      w 0 * (p x * s x) + w 1 * (q x * r x) - w 2 * (p x * r x) := by
  rw [vec3_dotProduct]
  simp [pencilQuadratic, sub_eq_add_neg]

theorem pencil_quadratic_identity (p q r s : PencilForm) (w u v : Column)
    (h : {t : ℝ | w ⬝ᵥ pencilQuadratic p q r s (u + t • v) = 0}.Infinite) :
    ∀ a b : ℝ, w ⬝ᵥ pencilQuadratic p q r s (a • u + b • v) = 0 := by
  let affine (f : PencilForm) : ℝ[X] := C (f u) + C (f v) * X
  let P : ℝ[X] := C (w 0) * affine p * affine s +
    C (w 1) * affine q * affine r - C (w 2) * affine p * affine r
  have ev (t : ℝ) : P.eval t = w ⬝ᵥ pencilQuadratic p q r s (u + t • v) := by
    simp only [P, affine, eval_add, eval_sub, eval_mul, eval_C, eval_X,
      pencil_equation, map_add, map_smul, smul_eq_mul]
    ring
  have hP : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P
    (h.mono fun t ht => by simpa only [Polynomial.IsRoot, ev] using ht)
  have hz (t : ℝ) : w ⬝ᵥ pencilQuadratic p q r s (u + t • v) = 0 := by
    rw [← ev, hP, eval_zero]
  have h₀ := hz 0
  have h₁ := hz 1
  have h₂ := hz (-1)
  simp only [pencil_equation, map_add, map_smul, smul_eq_mul] at h₀ h₁ h₂
  intro a b
  simp only [pencil_equation, map_add, map_smul, smul_eq_mul]
  linear_combination (a*a-b*b)*h₀ + ((a*b+b*b)/2)*h₁ + ((b*b-a*b)/2)*h₂

def pencilMinor (p q : PencilForm) (u v : Column) : ℝ := p u * q v - p v * q u

theorem pencil_line_exception (p q r s : PencilForm) (w u v : Column) (hw : w ≠ 0)
    (h : {t : ℝ | w ⬝ᵥ pencilQuadratic p q r s (u + t • v) = 0}.Infinite) :
    pencilMinor p q u v = 0 ∨ pencilMinor r s u v = 0 ∨ pencilMinor p r u v = 0 := by
  by_contra! hn
  have H := pencil_quadratic_identity p q r s w u v h
  have h₀ := H (p v) (-p u)
  have h₁ := H (r v) (-r u)
  have h₂ := H (r v + p v) (-r u - p u)
  have wq : w 1 = 0 := by
    simp only [pencil_equation, map_add, map_smul, smul_eq_mul] at h₀
    have he : w 1 * (pencilMinor p q u v * pencilMinor p r u v) = 0 := by
      unfold pencilMinor
      linear_combination h₀
    exact (mul_eq_zero.mp he).resolve_right (mul_ne_zero hn.1 hn.2.2)
  have wp : w 0 = 0 := by
    simp only [pencil_equation, map_add, map_smul, smul_eq_mul] at h₁
    have he : w 0 * (pencilMinor p r u v * pencilMinor r s u v) = 0 := by
      unfold pencilMinor
      linear_combination -h₁
    exact (mul_eq_zero.mp he).resolve_right (mul_ne_zero hn.2.2 hn.2.1)
  have wr : w 2 = 0 := by
    simp only [pencil_equation, wp, wq, zero_mul, zero_add,
      map_add, map_smul, smul_eq_mul] at h₂
    have he : w 2 * (pencilMinor p r u v * pencilMinor p r u v) = 0 := by
      unfold pencilMinor
      linear_combination h₂
    exact (mul_eq_zero.mp he).resolve_right (mul_ne_zero hn.2.2 hn.2.2)
  apply hw
  funext i
  fin_cases i <;> assumption

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
