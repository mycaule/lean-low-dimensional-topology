/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Continuous real angle lifts retain their exact affine clocks once
all circle phases and the initial real angles have been fixed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller

/-- Circle-valued affine phase laws determine the same real affine
angle laws on the whole parameter line. No principal argument is chosen. -/
theorem continuous_real_angles_eq_affine_of_circle_exp
    {ι : Type*} (θ : C(ℝ, ι → ℝ)) (a : ι → ℝ)
    (hphase : ∀ (t : ℝ) (i : ι),
      Circle.exp (θ t i) = Circle.exp (θ 0 i) * Circle.exp (a i * t)) :
    ∀ (t : ℝ) (i : ι), θ t i = θ 0 i + a i * t := by
  intro t i
  have hcomp : Circle.exp ∘ (fun u : ℝ => θ u i) =
      Circle.exp ∘ (fun u : ℝ => θ 0 i + a i * u) := by
    funext u
    change Circle.exp (θ u i) = Circle.exp (θ 0 i + a i * u)
    rw [Circle.exp_add]
    exact hphase u i
  have heq := Circle.isCoveringMap_exp.eq_of_comp_eq
    ((continuous_apply i).comp θ.continuous)
    (continuous_const.add (continuous_const.mul continuous_id)) hcomp (0 : ℝ) (by simp)
  exact congrFun heq t

/-- Moving one circle phase while keeping all the others fixed gives
exactly the update of the same continuous full real angle vector. -/
theorem continuous_real_angles_eq_update_of_circle_exp
    {ι : Type*} [DecidableEq ι] (θ : C(ℝ, ι → ℝ)) (j : ι) (a : ℝ)
    (hphase : ∀ (t : ℝ) (i : ι), Circle.exp (θ t i) =
      if i = j then Circle.exp (θ 0 i) * Circle.exp (a * t)
      else Circle.exp (θ 0 i)) :
    ∀ t : ℝ, θ t = Function.update (θ 0) j (θ 0 j + a * t) := by
  have h := continuous_real_angles_eq_affine_of_circle_exp θ
    (fun i => if i = j then a else 0) (by
      intro t i
      by_cases hi : i = j
      · simpa only [ite_eq_left hi] using hphase t i
      · simpa only [ite_eq_right hi, zero_mul, Circle.exp_zero, mul_one] using hphase t i)
  intro t
  funext i
  by_cases hi : i = j
  · subst i
    simpa only [↓reduceIte, Function.update_self] using h t j
  · simpa [Function.update, hi, Ne.symm hi] using h t i

end LowDimensionalTopology.Geometry.Teichmuller
