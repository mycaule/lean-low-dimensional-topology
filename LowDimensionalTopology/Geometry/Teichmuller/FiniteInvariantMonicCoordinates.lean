/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariantAlgebraicImage
public import Mathlib.Algebra.Polynomial.Lifts

/-! Monic coordinate relations over the invariant coordinate ring. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariant

variable {d n : ℕ} (K : Subgroup ((Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ)))
local notation "P" => MvPolynomial (Fin d) ℂ
local notation "A" => invariantAlgebra K
local notation "Q" => MvPolynomial (Fin n) ℂ

/-- Each source coordinate satisfies a monic polynomial whose coefficients
are actual polynomials in the chosen full invariant generators. -/
theorem exists_monic_coordinate_relation [Finite K] (gen : Fin n → A)
    (hgen : Function.Surjective (MvPolynomial.aeval (R := ℂ) gen)) (j : Fin d) :
    ∃ r : Polynomial Q, r.Monic ∧ ∀ x : Fin d → ℂ,
      (r.map (MvPolynomial.eval (coordinates K gen x))).IsRoot (x j) := by
  let := polynomial_integral_over_invariants K
  obtain ⟨p, hp, hp0⟩ := Algebra.IsIntegral.isIntegral (R := A) (MvPolynomial.X j : P)
  let f : Q →ₐ[ℂ] A := MvPolynomial.aeval gen
  obtain ⟨r, hr, _, hrmonic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective (f := f.toRingHom) hgen p) hp
  refine ⟨r, hrmonic, fun x => ?_⟩
  let evA : A →ₐ[ℂ] ℂ := (MvPolynomial.aeval x).comp (A).val
  have hev : evA.comp f = MvPolynomial.aeval (coordinates K gen x) := by
    ext i
    simp [evA, f, coordinates]
  have hevc : evA.toRingHom.comp f.toRingHom = MvPolynomial.eval (coordinates K gen x) :=
    congrArg AlgHom.toRingHom hev
  have hmap := Polynomial.map_aeval_eq_aeval_map
    (R := A) (S := P) (T := ℂ) (U := ℂ)
    (φ := evA.toRingHom) (ψ := MvPolynomial.eval x) (by ext a; rfl) p (MvPolynomial.X j)
  simp only [MvPolynomial.eval_X, Polynomial.coe_aeval_eq_eval] at hmap
  rw [Polynomial.aeval_def, hp0, map_zero, ← hr, Polynomial.map_map, hevc] at hmap
  exact hmap.symm

end LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariant
