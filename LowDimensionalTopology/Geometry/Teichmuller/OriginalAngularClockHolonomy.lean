/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularAdjacentIsometries
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Products.CommutatorGeometry

/-! The exact holonomy jump across one actual angular cut. Complete axis
clocks determine the full projective real matrix, including its sign ambiguity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- Agreement on a complete genuine axis determines a real Mobius action. -/
theorem realSLMobius_eq_of_stripClock (A B Q : Deck)
    (h : ∀ u : ℝ, A • stripClock Q u = B • stripClock Q u) :
    realSLMobius A = realSLMobius B := by
  have hi : Function.Injective (fun u : ℝ =>
      ((stripClock Q u : ℂ) : Mobius.ExtendedComplex)) :=
    OnePoint.coe_injective.comp (UpperHalfPlane.coe_injective.comp
      (stripClock_isHGeodesicParam Q).1.injective)
  apply Mobius.mobius_eq_of_agree_triple _ _
    ((stripClock Q 0 : ℂ) : Mobius.ExtendedComplex)
    ((stripClock Q 1 : ℂ) : Mobius.ExtendedComplex)
    ((stripClock Q 2 : ℂ) : Mobius.ExtendedComplex)
  · exact ⟨hi.ne (by norm_num), hi.ne (by norm_num), hi.ne (by norm_num)⟩
  · simpa only [realSLMobius_action] using congrArg
      (fun z : ℍ => ((z : ℂ) : Mobius.ExtendedComplex)) (h 0)
  · simpa only [realSLMobius_action] using congrArg
      (fun z : ℍ => ((z : ℂ) : Mobius.ExtendedComplex)) (h 1)
  · simpa only [realSLMobius_action] using congrArg
      (fun z : ℍ => ((z : ℂ) : Mobius.ExtendedComplex)) (h 2)

/-- A signed physical angular displacement along the indicated original axis. -/
def axisTwistMatrix (Q : Deck) (v t : ℝ) : Deck :=
  Q * hLogDilationSL (v * t) * Q⁻¹

theorem axisTwistMatrix_clock (Q : Deck) (v t u : ℝ) :
    axisTwistMatrix Q v t • stripClock Q u = stripClock Q (u + 2 * v * t) := by
  simp only [axisTwistMatrix, stripClock, mul_smul, inv_smul_smul]
  congr 1
  apply UpperHalfPlane.ext
  rw [hLogDilationSL_coe, imaginaryAxisParam_coe, imaginaryAxisParam_coe]
  rw [show u + 2 * v * t = 2 * (v * t) + u by ring, Real.exp_add]
  push_cast
  ring

/-- The two banks of an actual crossing differ by the full signed twist. -/
theorem realSLMobius_clock_jump (F : ℍ → ℍ) (Q C D : Deck) (v t : ℝ)
    (hC : ∀ u : ℝ, F (stripClock Q u) = C • stripClock Q (u + v * t))
    (hD : ∀ u : ℝ, F (stripClock Q u) = D • stripClock Q (u - v * t)) :
    realSLMobius D = realSLMobius (C * axisTwistMatrix Q v t) := by
  apply realSLMobius_eq_of_stripClock _ _ Q
  intro u
  have he := (hD (u + v * t)).symm.trans (hC (u + v * t))
  rw [show u + v * t - v * t = u by ring,
    show u + v * t + v * t = u + 2 * v * t by ring] at he
  simpa only [mul_smul, axisTwistMatrix_clock] using he

/-- The ordered product uses the terminal lift of each complementary interval. -/
def crossingTwistProduct (A : ℕ → Deck) (v : ℕ → ℝ) (t : ℝ) (n : ℕ) : Deck :=
  ((List.range n).map fun i => axisTwistMatrix (A (i + 1)) (v (i + 1)) t).prod

@[simp] theorem crossingTwistProduct_zero (A : ℕ → Deck) (v : ℕ → ℝ) (t : ℝ) :
    crossingTwistProduct A v t 0 = 1 := rfl

theorem crossingTwistProduct_succ (A : ℕ → Deck) (v : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    crossingTwistProduct A v t (n + 1) =
      crossingTwistProduct A v t n * axisTwistMatrix (A (n + 1)) (v (n + 1)) t := by
  simp [crossingTwistProduct, List.range_succ]

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
