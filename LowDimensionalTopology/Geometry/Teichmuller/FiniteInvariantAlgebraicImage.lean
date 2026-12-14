/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariantOrbitFibers
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The global image of invariant coordinates is their algebraic relation locus. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariant

variable {d n : ℕ} (K : Subgroup ((Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ)))
local notation "P" => MvPolynomial (Fin d) ℂ
local notation "A" => invariantAlgebra K

/-- Substitution of the invariant coordinates agrees with evaluation in the polynomial ring. -/
theorem eval_coordinates (gen : Fin n → A) (q : MvPolynomial (Fin n) ℂ) (x : Fin d → ℂ) :
    MvPolynomial.eval (coordinates K gen x) q =
      MvPolynomial.eval x ((MvPolynomial.aeval (R := ℂ) gen q).val) := by
  have h : (MvPolynomial.aeval x).comp ((A).val.comp (MvPolynomial.aeval gen)) =
      MvPolynomial.aeval (coordinates K gen x) := by
    ext i
    simp [coordinates]
  exact (congrArg (fun f : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ => f q) h).symm

/-- Invariant coordinate functions are entire. -/
theorem coordinates_analytic (gen : Fin n → A) :
    AnalyticOnNhd ℂ (coordinates K gen) univ := by
  intro x _
  apply analyticAt_pi_iff.mpr
  intro i
  exact AnalyticOnNhd.eval_mvPolynomial (gen i).val x (mem_univ x)

/-- The ideal of all relations between a generating family. -/
def relationIdeal (gen : Fin n → A) : Ideal (MvPolynomial (Fin n) ℂ) :=
  RingHom.ker (MvPolynomial.aeval (R := ℂ) gen).toRingHom

/-- A point of the relation locus extends to evaluation at an actual source point. -/
theorem exists_point_of_relations [Finite K] (gen : Fin n → A)
    (hgen : Function.Surjective (MvPolynomial.aeval (R := ℂ) gen))
    (y : Fin n → ℂ) (hy : y ∈ MvPolynomial.zeroLocus ℂ (relationIdeal K gen)) :
    ∃ x : Fin d → ℂ, coordinates K gen x = y := by
  let f := MvPolynomial.aeval (R := ℂ) gen
  have hk : RingHom.ker f.toRingHom ≤ RingHom.ker (MvPolynomial.aeval (R := ℂ) y).toRingHom := by
    intro q hq
    exact hy q hq
  let φ : A →ₐ[ℂ] ℂ := AlgHom.liftOfSurjective f hgen (MvPolynomial.aeval y) hk
  have hφ : Function.Surjective φ := by
    intro c
    exact ⟨algebraMap ℂ A c, by simp⟩
  let I := RingHom.ker φ.toRingHom
  let : I.IsMaximal := RingHom.ker_isMaximal_of_surjective φ.toRingHom hφ
  let := polynomial_integral_over_invariants K
  obtain ⟨J, hJ, hJI⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := P) I (by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective A P)]
    exact bot_le)
  obtain ⟨x, hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hJ
  have heval (q : A) : MvPolynomial.eval x q.val = φ q := by
    have hq : q - algebraMap ℂ A (φ q) ∈ I := by
      change φ (q - algebraMap ℂ A (φ q)) = 0
      simp
    have hqJ : (q - algebraMap ℂ A (φ q)).val ∈ J := by
      change q - algebraMap ℂ A (φ q) ∈ J.under A
      rwa [hJI]
    rw [hx, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hqJ
    have he : MvPolynomial.eval x (q.val - MvPolynomial.C (φ q)) = 0 := hqJ
    simpa only [map_sub, MvPolynomial.eval_C, sub_eq_zero] using he
  refine ⟨x, funext (fun i => ?_)⟩
  change MvPolynomial.eval x (gen i).val = y i
  rw [heval]
  have hf : f (MvPolynomial.X i) = gen i := MvPolynomial.aeval_X gen i
  rw [← hf]
  exact (AlgHom.liftOfSurjective_apply f hgen (MvPolynomial.aeval y) hk _).trans
    (MvPolynomial.aeval_X y i)

/-- The full invariant polynomial coordinate map is onto its algebraic relation locus. -/
theorem range_coordinates [Finite K] (gen : Fin n → A)
    (hgen : Function.Surjective (MvPolynomial.aeval (R := ℂ) gen)) :
    range (coordinates K gen) = MvPolynomial.zeroLocus ℂ (relationIdeal K gen) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩ q hq
    have hq' : MvPolynomial.aeval (R := ℂ) gen q = 0 := hq
    change MvPolynomial.eval (coordinates K gen x) q = 0
    rw [eval_coordinates, hq']
    exact map_zero _
  · exact exists_point_of_relations K gen hgen y

end LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariant
