/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariantAlgebraicImage

/-! Finite equations for the actual affine image of a finite linear quotient. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariant

variable {d n : ℕ} (K : Subgroup ((Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ)))

/-- The relation ideal has a finite family of actual polynomial generators. -/
theorem exists_relation_generators (gen : Fin n → invariantAlgebra K) :
    ∃ (r : ℕ) (eqn : Fin r → MvPolynomial (Fin n) ℂ),
      Ideal.span (range eqn) = relationIdeal K gen := by
  have hf := (relationIdeal K gen).fg_of_isNoetherianRing
  obtain ⟨r, eqn, hr⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hf
  exact ⟨r, eqn, hr⟩

/-- The full image is the common zero set of finitely many entire polynomial equations. -/
theorem exists_finite_equations [Finite K] (gen : Fin n → invariantAlgebra K)
    (hgen : Function.Surjective (MvPolynomial.aeval (R := ℂ) gen)) :
    ∃ (r : ℕ) (eqn : Fin r → MvPolynomial (Fin n) ℂ),
      range (coordinates K gen) = {y | ∀ i, MvPolynomial.eval y (eqn i) = 0} := by
  obtain ⟨r, eqn, hr⟩ := exists_relation_generators K gen
  refine ⟨r, eqn, ?_⟩
  rw [range_coordinates K gen hgen, ← hr, MvPolynomial.zeroLocus_span]
  ext y
  simp only [mem_ofPred_eq, forall_mem_range, MvPolynomial.aeval_eq_eval]

/-- A vector-valued entire map cuts out the image exactly. -/
theorem exists_entire_equations [Finite K] (gen : Fin n → invariantAlgebra K)
    (hgen : Function.Surjective (MvPolynomial.aeval (R := ℂ) gen)) :
    ∃ (r : ℕ) (F : (Fin n → ℂ) → Fin r → ℂ),
      AnalyticOnNhd ℂ F univ ∧ range (coordinates K gen) = {y | F y = 0} := by
  obtain ⟨r, eqn, hr⟩ := exists_finite_equations K gen hgen
  refine ⟨r, fun y i => MvPolynomial.eval y (eqn i), ?_, ?_⟩
  · intro y _
    apply analyticAt_pi_iff.mpr
    intro i
    exact AnalyticOnNhd.eval_mvPolynomial (eqn i) y (mem_univ y)
  · rw [hr]
    ext y
    simp only [mem_ofPred_eq, funext_iff, Pi.zero_apply]

end LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariant
