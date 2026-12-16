module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Finite Kähler coordinate definitions and classical comparison.
The final Prop is an independent classical theorem obligation, not an axiom.
Importing this file supplies definitions without a proof of that Prop. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate ComplexOrder ContDiff Matrix.Norms.Elementwise

namespace LowDimensionalTopology.Geometry.Teichmuller.FiniteKahlerCoordinateContract

abbrev E (n : ℕ) := Fin n → ℂ
abbrev Coeff (n : ℕ) := E n → Matrix (Fin n) (Fin n) ℂ

def basis {n : ℕ} (j : Fin n) : E n := Pi.single j 1

def hermitian {n : ℕ} (H : Coeff n) (x u v : E n) : ℂ :=
  ∑ j, ∑ k, u j * H x j k * conj (v k)

def metric {n : ℕ} (H : Coeff n) (x u v : E n) : ℝ :=
  2 * (hermitian H x u v).re

def omega {n : ℕ} (H : Coeff n) (x u v : E n) : ℝ :=
  metric H x (Complex.I • u) v

def dz {n : ℕ} (f : E n → ℂ) (l : Fin n) (x : E n) : ℂ :=
  (fderiv ℝ f x (basis l) -
    Complex.I * fderiv ℝ f x (Complex.I • basis l)) / 2

def dbar {n : ℕ} (f : E n → ℂ) (l : Fin n) (x : E n) : ℂ :=
  (fderiv ℝ f x (basis l) +
    Complex.I * fderiv ℝ f x (Complex.I • basis l)) / 2

def gamma {n : ℕ} (H : Coeff n) (x : E n) (j k l : Fin n) : ℂ :=
  ∑ m, (H x)⁻¹ m j * dz (fun t => H t k m) l x

def mixed {n : ℕ} (H : Coeff n) (x : E n) (j k l m : Fin n) : ℂ :=
  -dbar (fun t => gamma H t j k l) m x

def lowered {n : ℕ} (H : Coeff n) (x : E n) (j k l m : Fin n) : ℂ :=
  -∑ r, H x j r * conj (mixed H x r k m l)

def lower4 {n : ℕ} (H : Coeff n) (x u v w z : E n) : ℂ :=
  ∑ j, ∑ k, ∑ l, ∑ m,
    lowered H x j k l m * u j * conj (v k) * w l * conj (z m)

def ricci {n : ℕ} (H : Coeff n) (x : E n) (j k : Fin n) : ℂ :=
  ∑ l, mixed H x l j l k

def ricciQ {n : ℕ} (H : Coeff n) (x v : E n) : ℂ :=
  ∑ j, ∑ k, ricci H x j k * v j * conj (v k)

def bookScalar {n : ℕ} (H : Coeff n) (x : E n) : ℂ :=
  ∑ j, ∑ k, (H x)⁻¹ k j * ricci H x j k

-- Real metric duality, independently defined before using gamma or mixed.
-- For positive definite H x and real-linear alpha, this is the unique metric dual of alpha.
def sharp {n : ℕ} (H : Coeff n) (x : E n) (alpha : E n → ℝ) : E n :=
  fun j => ∑ m,
    (((alpha (basis m) : ℂ) +
      Complex.I * (alpha (Complex.I • basis m) : ℂ)) / 2) * (H x)⁻¹ m j

-- Constant-field Koszul formula: this uses only the REAL metric and its dual.
def koszul {n : ℕ} (H : Coeff n) (x u v : E n) : E n :=
  sharp H x (fun w =>
    (fderiv ℝ (fun t => metric H t v w) x u +
      fderiv ℝ (fun t => metric H t u w) x v -
      fderiv ℝ (fun t => metric H t u v) x w) / 2)

def nabla {n : ℕ} (H : Coeff n) (X Y : E n → E n) (x : E n) : E n :=
  fderiv ℝ Y x (X x) + koszul H x (X x) (Y x)

-- R(u,v)w = nabla_u nabla_v w - nabla_v nabla_u w on constant fields.
def realCurvature {n : ℕ} (H : Coeff n) (x u v w : E n) : E n :=
  fderiv ℝ (fun t => koszul H t v w) x u -
    fderiv ℝ (fun t => koszul H t u w) x v +
    koszul H x u (koszul H x v w) - koszul H x v (koszul H x u w)

-- Real trace in the basis e_j, i e_j. No metric orthonormality is assumed.
def realRicci {n : ℕ} (H : Coeff n) (x u v : E n) : ℝ :=
  ∑ j, (((realCurvature H x (basis j) u v) j).re +
    ((realCurvature H x (Complex.I • basis j) u v) j).im)

def realScalar {n : ℕ} (H : Coeff n) (x : E n) : ℝ :=
  ∑ j,
    (realRicci H x (sharp H x (fun w => (w j).re)) (basis j) +
      realRicci H x (sharp H x (fun w => (w j).im)) (Complex.I • basis j))

end LowDimensionalTopology.Geometry.Teichmuller.FiniteKahlerCoordinateContract
