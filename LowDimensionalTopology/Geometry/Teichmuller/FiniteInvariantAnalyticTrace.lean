/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariantAlgebraicImage
public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamilyDivision

/-! Local analytic factorization of orbit sums with polynomial weights. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariant

open MvPolynomial
variable {d m : ℕ}
local notation "E" => Fin d → ℂ
local notation "A" => Fin m → ℂ
local notation "P" => MvPolynomial (Fin d) ℂ

variable (K : Subgroup ((Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ))) [Fintype K]
variable (gen : Fin m → invariantAlgebra K)
local notation "a" => coordinates K gen

/-- A function of a source point descends through the given coordinate map
in a neighbourhood of the fixed orbit representative. -/
def FactorsAt (x : E) (f : E → ℂ) : Prop :=
  ∃ H : A → ℂ, AnalyticAt ℂ H 0 ∧ ∀ᶠ y in 𝓝 x, f y = H (a y - a x)

variable {K gen}

omit [Fintype K] in
theorem FactorsAt.congr {x : E} {f g : E → ℂ} (hf : FactorsAt K gen x f)
    (he : f =ᶠ[𝓝 x] g) : FactorsAt K gen x g := by
  obtain ⟨H, hH, h⟩ := hf
  exact ⟨H, hH, he.symm.trans h⟩

omit [Fintype K] in
theorem FactorsAt.sum {ι : Type*} {x : E} (s : Finset ι) (f : ι → E → ℂ)
    (hf : ∀ i, FactorsAt K gen x (f i)) :
    FactorsAt K gen x (fun y => ∑ i ∈ s, f i y) := by
  choose H hH he using hf
  refine ⟨fun z => ∑ i ∈ s, H i z, AnalyticFamily.analytic_sum _ (fun i _ => hH i), ?_⟩
  filter_upwards [s.eventually_all.mpr (fun i _ => he i)] with y hy
  exact Finset.sum_congr rfl hy

variable (K gen)

theorem orbit_sum_polynomial (hgen : Function.Surjective (aeval (R := ℂ) gen)) (p : P) :
    ∃ q : MvPolynomial (Fin m) ℂ, ∀ y, eval (a y) q = ∑ g : K, eval (g.val y) p := by
  let r : P := ∑ g : K, pullback (g.val : E →ₗ[ℂ] E) p
  have he (y : E) : eval y r = ∑ g : K, eval (g.val y) p := by
    simp [r]
  have hr : r ∈ invariantAlgebra K := by
    apply (mem_invariantAlgebra K r).mpr
    intro h y
    rw [he, he]
    exact Equiv.sum_comp (Equiv.mulRight h) (fun g : K => eval (g.val y) p)
  obtain ⟨q, hq⟩ := invariant_polynomial_factors K gen hgen r hr
  exact ⟨q, fun y => (hq y).trans (he y)⟩

variable {ι : Type} [Fintype ι]
local notation "Z" => ι → ℂ

/-- A weighted orbit sum of a function of finitely many auxiliary polynomials. -/
def weightedTrace (x : E) (p : P) (h : ι → P) (f : A × Z → ℂ) (y : E) : ℂ :=
  ∑ g : K, eval (g.val y) p * f (a y - a x, fun i => eval (g.val y) (h i))

theorem factors_zero (hgen : Function.Surjective (aeval (R := ℂ) gen))
    (x : E) (p : P) (h : ι → P) (hh : ∀ i, h i = 0)
    (f : A × Z → ℂ) (hf : AnalyticAt ℂ f 0) :
    FactorsAt K gen x (weightedTrace K gen x p h f) := by
  obtain ⟨q, hq⟩ := orbit_sum_polynomial K gen hgen p
  refine ⟨fun z => eval (z + a x) q * f (z, 0), ?_, ?_⟩
  · have h₁ : AnalyticAt ℂ (fun z : A => z + a x) 0 := analyticAt_id.add analyticAt_const
    exact (((AnalyticOnNhd.eval_mvPolynomial q) _ (mem_univ _)).comp h₁).fun_mul
      (hf.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl)
  · filter_upwards with y
    simp [weightedTrace, hh, hq, Finset.sum_mul, Pi.zero_def]

end LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariant
