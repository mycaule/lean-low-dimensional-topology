/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariantGenerators
public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamilyPolynomial

/-! Actual orbit-polynomial relations with analytically descended coefficients. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped BigOperators

namespace LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariant

variable {d m : ℕ} (K : Subgroup ((Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ)))
local notation "P" => MvPolynomial (Fin d) ℂ

/-- A polynomial vanishing on a complete orbit satisfies an actual finite
polynomial relation whose central fiber is a power of its distinguished variable. -/
theorem exists_orbit_polynomial_relation [Finite K] (gen : Fin m → invariantAlgebra K)
    (hgen : Function.Surjective (MvPolynomial.aeval (R := ℂ) gen))
    (c : Fin d → ℂ) (h : P) (hc : ∀ g : K, MvPolynomial.eval (g.val c) h = 0) :
    ∃ (n : ℕ) (b : ℕ → (Fin m → ℂ) → ℂ),
      (∀ i, AnalyticAt ℂ (b i) 0) ∧
      (∀ w : ℂ, w ≠ 0 → AnalyticFamily.poly n b 0 w ≠ 0) ∧
      ∀ y, AnalyticFamily.poly n b (coordinates K gen y - coordinates K gen c)
        (MvPolynomial.eval y h) = 0 := by
  classical
  let := Fintype.ofFinite K
  let p : Polynomial P := MulSemiringAction.charpoly K h
  have hp (i : ℕ) : p.coeff i ∈ invariantAlgebra K := by
    intro g
    exact MulSemiringAction.smul_coeff_charpoly h i g
  choose q hq using fun i => invariant_polynomial_factors K gen hgen (p.coeff i) (hp i)
  let b : ℕ → (Fin m → ℂ) → ℂ :=
    fun i z => MvPolynomial.eval (z + coordinates K gen c) (q i)
  have hpoly (y : Fin d → ℂ) (t : ℂ) :
      AnalyticFamily.poly p.natDegree b (coordinates K gen y - coordinates K gen c) t =
        (p.map (MvPolynomial.eval y)).eval t := by
    rw [AnalyticFamily.poly, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [show b i (coordinates K gen y - coordinates K gen c) =
        MvPolynomial.eval y (p.coeff i) from by simp only [b, sub_add_cancel, hq]]
  have hgc (g : K) : MvPolynomial.eval c (g • h) = 0 := by
    rw [eval_smul]
    exact hc g⁻¹
  have hcentral : p.map (MvPolynomial.eval c) = Polynomial.X ^ Fintype.card K := by
    simp only [p, MulSemiringAction.charpoly_eq, Polynomial.map_prod,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hgc, Polynomial.C_0, sub_zero,
      Finset.prod_const, Finset.card_univ]
  refine ⟨p.natDegree, b, ?_, ?_, ?_⟩
  · intro i
    have he := (AnalyticOnNhd.eval_mvPolynomial (q i))
      (0 + coordinates K gen c) (mem_univ _)
    have ht : AnalyticAt ℂ (fun z : Fin m → ℂ => z + coordinates K gen c) 0 :=
      analyticAt_id.add analyticAt_const
    change AnalyticAt ℂ (fun z : Fin m → ℂ => MvPolynomial.eval (z + coordinates K gen c) (q i)) 0
    simpa only [Function.comp_def] using he.comp_of_eq ht rfl
  · intro w hw
    have he := hpoly c w
    rw [sub_self, hcentral] at he
    rw [he]
    simpa only [Polynomial.eval_pow, Polynomial.eval_X] using pow_ne_zero (Fintype.card K) hw
  · intro y
    rw [hpoly, Polynomial.eval_map, Polynomial.eval₂_at_apply,
      MulSemiringAction.eval_charpoly, map_zero]

end LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariant
