/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticGermPreparationNormalized
public import Mathlib.Analysis.Analytic.Order

/-! Actual local Weierstrass preparation and division for analytic functions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Finset
open scoped Topology ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- A finite order in the distinguished variable gives a unit times a monic
polynomial whose lower coefficients vanish at the parameter origin. -/
theorem analytic_weierstrass_preparation {f : E × ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    {d : ℕ} (hd : analyticOrderAt (fun t : ℂ => f (0, t)) 0 = d) :
    ∃ (c : Fin d → E → ℂ) (u : E × ℂ → ℂ),
      (∀ i, AnalyticAt ℂ (c i) 0) ∧ (∀ i, c i 0 = 0) ∧
      AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0 : E × ℂ),
        f z = (z.2 ^ d + ∑ i : Fin d, c i z.1 * z.2 ^ i.val) * u z := by
  obtain ⟨v, hv, hv0, hfact⟩ := hf.curry_right.analyticOrderAt_eq_natCast.mp hd
  let F : E × ℂ → ℂ := fun p => f p / v p.2
  have hv2 : AnalyticAt ℂ (fun p : E × ℂ => v p.2) 0 := hv.comp_of_eq analyticAt_snd rfl
  have hF : AnalyticAt ℂ F 0 := hf.div hv2 hv0
  have hnorm : ∀ᶠ t in 𝓝 (0 : ℂ), F (0, t) = t ^ d := by
    filter_upwards [hfact, hv.continuousAt.eventually_ne hv0] with t ht hvt
    change f (0, t) / v t = t ^ d
    have ht' : f (0, t) = t ^ d * v t := by simpa only [Prod.fst_zero, Prod.snd_zero, sub_zero, smul_eq_mul] using ht
    rw [ht', mul_div_cancel_right₀ _ hvt]
  obtain ⟨c, q, hc, hc0, hq, hq0, hprep⟩ := analytic_weierstrass_preparation_normalized hF d hnorm
  refine ⟨c, fun p => q p * v p.2, hc, hc0, hq.mul hv2, mul_ne_zero hq0 hv0, ?_⟩
  filter_upwards [hprep, hv2.continuousAt.eventually_ne hv0] with p hp hvp
  have he : f p = F p * v p.2 := by dsimp only [F]; rw [div_mul_cancel₀ _ hvp]
  rw [he, hp, mul_assoc]

private def monicCoeff {d : ℕ} (c : Fin d → E → ℂ) (i : ℕ) (x : E) : ℂ :=
  if h : i < d then c ⟨i, h⟩ x else if i = d then 1 else 0

omit [FiniteDimensional ℂ E] in
private theorem monicCoeff_analytic {d : ℕ} {c : Fin d → E → ℂ}
    (hc : ∀ i, AnalyticAt ℂ (c i) 0) (i : ℕ) : AnalyticAt ℂ (monicCoeff c i) 0 := by
  classical
  by_cases hi : i < d
  · have he : monicCoeff c i = c ⟨i, hi⟩ := by
      funext x
      exact dite_eq_left hi
    rw [he]
    exact hc ⟨i, hi⟩
  · have he : monicCoeff c i = fun _ => if i = d then (1 : ℂ) else 0 := by
      funext x
      exact dite_eq_right hi
    rw [he]
    exact analyticAt_const

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
private theorem monicCoeff_poly {d : ℕ} (c : Fin d → E → ℂ) (x : E) (t : ℂ) :
    AnalyticFamily.poly d (monicCoeff c) x t = t ^ d + ∑ i : Fin d, c i x * t ^ i.val := by
  classical
  unfold AnalyticFamily.poly
  rw [Finset.sum_range_succ]
  have hd : monicCoeff c d x = 1 := by simp [monicCoeff]
  rw [hd, one_mul, add_comm]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [show monicCoeff c i.val x = c i x from by
    simp only [monicCoeff, dite_eq_left i.isLt]]

/-- Every analytic numerator admits an actual analytic quotient and a
polynomial remainder of degree below the distinguished order. -/
theorem analytic_weierstrass_division {f : E × ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    {d : ℕ} (hd : analyticOrderAt (fun t : ℂ => f (0, t)) 0 = d)
    (g : E × ℂ → ℂ) (hg : AnalyticAt ℂ g 0) :
    ∃ (q : E × ℂ → ℂ) (b : ℕ → E → ℂ),
      AnalyticAt ℂ q 0 ∧ (∀ j, AnalyticAt ℂ (b j) 0) ∧
      ∀ᶠ z in 𝓝 (0 : E × ℂ),
        g z = f z * q z + ∑ j ∈ Finset.range d, b j z.1 * z.2 ^ j := by
  obtain ⟨c, u, hc, hc0, hu, hu0, hprep⟩ := analytic_weierstrass_preparation hf hd
  have hpoly (w : ℂ) (hw : w ≠ 0) : AnalyticFamily.poly d (monicCoeff c) 0 w ≠ 0 := by
    rw [monicCoeff_poly]
    simpa only [hc0, zero_mul, Finset.sum_const_zero, add_zero] using pow_ne_zero d hw
  obtain ⟨q, b, hq, hb, hdiv⟩ := AnalyticFamily.analytic_division d (monicCoeff_analytic hc) hpoly hg
  refine ⟨fun p => q p / u p, b, hq.div hu hu0, hb, ?_⟩
  filter_upwards [hdiv, hprep, hu.continuousAt.eventually_ne hu0] with p hp hfp hup
  rw [monicCoeff_poly] at hp
  rw [hp, hfp, mul_assoc, mul_div_cancel₀ _ hup]

end LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm
