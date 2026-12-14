/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariantGenerators
public import Mathlib.RingTheory.Nullstellensatz

/-! The fibers of a full set of invariant generators are exactly the orbits. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Pointwise

namespace LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariant

variable {d n : ℕ} (K : Subgroup ((Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ)))
local notation "P" => MvPolynomial (Fin d) ℂ
local notation "A" => invariantAlgebra K

theorem coordinates_orbit (gen : Fin n → A) (g : K) (x : Fin d → ℂ) :
    coordinates K gen (g.val x) = coordinates K gen x :=
  funext (fun i => invariant_eval K (gen i) g x)

theorem invariant_eval_eq_of_coordinates_eq (gen : Fin n → A)
    (hgen : Function.Surjective (MvPolynomial.aeval (R := ℂ) gen)) {x y : Fin d → ℂ}
    (hxy : coordinates K gen x = coordinates K gen y) (q : A) :
    MvPolynomial.eval x q.val = MvPolynomial.eval y q.val := by
  obtain ⟨r, hr⟩ := invariant_polynomial_factors K gen hgen q.val q.property
  rw [← hr x, hxy, hr y]

/-- Full invariant generators separate the actual finite linear orbits. -/
theorem coordinates_eq_iff_orbit [Finite K] (gen : Fin n → A)
    (hgen : Function.Surjective (MvPolynomial.aeval (R := ℂ) gen)) (x y : Fin d → ℂ) :
    coordinates K gen x = coordinates K gen y ↔ ∃ g : K, g.val x = y := by
  constructor
  · intro hxy
    let I := MvPolynomial.vanishingIdeal ℂ {x}
    let J := MvPolynomial.vanishingIdeal ℂ {y}
    have hunder : I.under A = J.under A := by
      ext q
      change q.val ∈ I ↔ q.val ∈ J
      simp only [I, J, MvPolynomial.mem_vanishingIdeal_singleton_iff]
      change MvPolynomial.eval x q.val = 0 ↔ MvPolynomial.eval y q.val = 0
      rw [invariant_eval_eq_of_coordinates_eq K gen hgen hxy q]
    obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A P K I J hunder
    refine ⟨g, ?_⟩
    ext i
    let q : P := MvPolynomial.X i - MvPolynomial.C (y i)
    have hqJ : q ∈ J := by simp [J, q]
    have hqI : g⁻¹ • q ∈ I := Ideal.mem_pointwise_smul_iff_inv_smul_mem.mp (hg ▸ hqJ)
    have he : MvPolynomial.eval (g.val x) q = 0 := by
      have he' : MvPolynomial.eval x (g⁻¹ • q) = 0 :=
        (MvPolynomial.mem_vanishingIdeal_singleton_iff x _).mp hqI
      rw [eval_smul] at he'
      exact he'
    simpa only [q, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] using he
  · rintro ⟨g, rfl⟩
    exact (coordinates_orbit K gen g x).symm

end LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariant
