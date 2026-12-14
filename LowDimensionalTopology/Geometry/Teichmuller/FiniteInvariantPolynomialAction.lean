/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.Analysis.Analytic.Polynomial

/-! Polynomial pullbacks for an actual finite linear action. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators

namespace LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariant

variable {d : ℕ}
local notation "E" => Fin d → ℂ
local notation "P" => MvPolynomial (Fin d) ℂ

/-- The polynomial representing one coordinate of an actual linear map. -/
def coordinatePolynomial (L : E →ₗ[ℂ] E) (i : Fin d) : P :=
  ∑ j : Fin d, MvPolynomial.C (L (Pi.single j 1) i) * MvPolynomial.X j

@[simp] theorem eval_coordinatePolynomial (L : E →ₗ[ℂ] E) (i : Fin d) (x : E) :
    MvPolynomial.eval x (coordinatePolynomial L i) = L x i := by
  have hx : (∑ j : Fin d, x j • Pi.single j (1 : ℂ)) = x := by
    ext i
    simp [Pi.single_apply]
  rw [coordinatePolynomial]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  calc
    _ = (L (∑ j : Fin d, x j • Pi.single j (1 : ℂ))) i := by
      simp [map_sum, map_smul, Finset.sum_apply, mul_comm]
    _ = _ := congrArg (fun y => L y i) hx

/-- Substitution by a linear map. -/
def pullback (L : E →ₗ[ℂ] E) : P →ₐ[ℂ] P := MvPolynomial.aeval (coordinatePolynomial L)

@[simp] theorem eval_pullback (L : E →ₗ[ℂ] E) (q : P) (x : E) :
    MvPolynomial.eval x (pullback L q) = MvPolynomial.eval (L x) q := by
  have h : (MvPolynomial.aeval x).comp (pullback L) = MvPolynomial.aeval (L x) := by
    ext i
    simp [pullback]
  exact congrArg (fun f : P →ₐ[ℂ] ℂ => f q) h

variable (K : Subgroup ((Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ)))

/-- The contragredient action on the polynomial ring. -/
instance polynomialAction : MulSemiringAction K P where
  smul g q := pullback (g.val.symm : E →ₗ[ℂ] E) q
  one_smul q := by
    apply MvPolynomial.funext
    intro x
    change MvPolynomial.eval x (pullback ((1 : K).val.symm : E →ₗ[ℂ] E) q) = _
    rw [eval_pullback]
    rfl
  mul_smul g h q := by
    apply MvPolynomial.funext
    intro x
    change MvPolynomial.eval x (pullback ((g * h).val.symm : E →ₗ[ℂ] E) q) =
      MvPolynomial.eval x (pullback (g.val.symm : E →ₗ[ℂ] E)
        (pullback (h.val.symm : E →ₗ[ℂ] E) q))
    simp only [eval_pullback]
    rfl
  smul_zero g := map_zero _
  smul_add g q r := map_add _ q r
  smul_one g := map_one _
  smul_mul g q r := map_mul _ q r

@[simp] theorem eval_smul (g : K) (q : P) (x : E) :
    MvPolynomial.eval x (g • q) = MvPolynomial.eval (g.val.symm x) q :=
  eval_pullback _ _ _

instance polynomialAction_smulCommClass : SMulCommClass K ℂ P where
  smul_comm g c q := map_smul (pullback (g.val.symm : E →ₗ[ℂ] E)) c q

/-- All invariant polynomials of the given linear group. -/
def invariantAlgebra : Subalgebra ℂ P := FixedPoints.subalgebra ℂ P K

instance invariantAlgebra_isInvariant : Algebra.IsInvariant (invariantAlgebra K) P K :=
  ⟨fun q hq => ⟨⟨q, hq⟩, rfl⟩⟩

instance invariantAlgebra_smulCommClass : SMulCommClass K (invariantAlgebra K) P where
  smul_comm g a q := by
    change g • (a.val * q) = a.val * (g • q)
    rw [smul_mul', a.property g]

@[simp] theorem mem_invariantAlgebra (q : P) :
    q ∈ invariantAlgebra K ↔
      ∀ g : K, ∀ x : E, MvPolynomial.eval (g.val x) q = MvPolynomial.eval x q := by
  constructor
  · intro h g x
    have h' : g⁻¹ • q = q := h g⁻¹
    have := congrArg (MvPolynomial.eval x) h'
    rw [eval_smul] at this
    have hx : (g⁻¹).val.symm x = g.val x := rfl
    simpa only [hx] using this
  · intro h g
    apply MvPolynomial.funext
    intro x
    exact (eval_smul K g q x).trans (h g⁻¹ x)

/-- Evaluation of invariant polynomials is constant on every actual orbit. -/
theorem invariant_eval (q : invariantAlgebra K) (g : K) (x : E) :
    MvPolynomial.eval (g.val x) q.val = MvPolynomial.eval x q.val :=
  (mem_invariantAlgebra K q.val).mp q.property g x

end LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariant
