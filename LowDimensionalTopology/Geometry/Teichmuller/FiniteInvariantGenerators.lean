/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariantPolynomialAction
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Adjoin.Tower
public import Mathlib.RingTheory.FiniteType

/-! Finite generation of the full invariant polynomial algebra. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariant

variable {d : ℕ} (K : Subgroup ((Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ))) [Finite K]
local notation "P" => MvPolynomial (Fin d) ℂ
local notation "A" => invariantAlgebra K

/-- Every polynomial is integral over the full invariant algebra. -/
theorem polynomial_integral_over_invariants : Algebra.IsIntegral A P := by
  let : Algebra.IsInvariant A P K := ⟨fun q hq => ⟨⟨q, hq⟩, rfl⟩⟩
  exact Algebra.IsInvariant.isIntegral A P K

/-- The polynomial algebra is module finite over the full invariant algebra. -/
theorem polynomial_finite_over_invariants : Module.Finite A P := by
  let := polynomial_integral_over_invariants K
  let : Algebra.FiniteType A P := Algebra.FiniteType.of_restrictScalars_finiteType ℂ A P
  exact Algebra.IsIntegral.finite

/-- Hilbert finite generation for a finite complex linear group, by Artin--Tate. -/
instance invariantAlgebra_finiteType : Algebra.FiniteType ℂ A := by
  let := polynomial_finite_over_invariants K
  exact ⟨fg_of_fg_of_fg ℂ A P (Algebra.FiniteType.out)
    (Module.Finite.fg_top) (Subtype.val_injective)⟩

/-- A finite set of coordinates generates the entire invariant algebra. -/
theorem exists_generators :
    ∃ (n : ℕ) (gen : Fin n → A), Function.Surjective (MvPolynomial.aeval (R := ℂ) gen) := by
  obtain ⟨n, f, hf⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := ℂ) (S := A)).mp
    inferInstance
  refine ⟨n, fun i => f (MvPolynomial.X i), ?_⟩
  have heq : MvPolynomial.aeval (fun i => f (MvPolynomial.X i)) = f := by ext; simp
  rwa [heq]

/-- The actual polynomial coordinate map attached to a generating family. -/
def coordinates {n : ℕ} (gen : Fin n → A) (x : Fin d → ℂ) : Fin n → ℂ :=
  fun i => MvPolynomial.eval x (gen i).val

omit [Finite K] in
/-- Every invariant polynomial is globally a polynomial in the chosen generators. -/
theorem invariant_polynomial_factors {n : ℕ} (gen : Fin n → A)
    (hgen : Function.Surjective (MvPolynomial.aeval (R := ℂ) gen))
    (q : P) (hq : q ∈ A) :
    ∃ r : MvPolynomial (Fin n) ℂ, ∀ x,
      MvPolynomial.eval (coordinates K gen x) r = MvPolynomial.eval x q := by
  obtain ⟨r, hr⟩ := hgen ⟨q, hq⟩
  refine ⟨r, fun x => ?_⟩
  have h : (MvPolynomial.aeval x).comp
      ((A).val.comp (MvPolynomial.aeval gen)) = MvPolynomial.aeval (coordinates K gen x) := by
    ext i
    simp [coordinates]
  have heq := congrArg (fun f : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ => f r) h
  have heq' : MvPolynomial.eval x ((A).val ((MvPolynomial.aeval gen) r)) =
      MvPolynomial.eval (coordinates K gen x) r := heq
  rw [hr] at heq'
  exact heq'.symm

end LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariant
