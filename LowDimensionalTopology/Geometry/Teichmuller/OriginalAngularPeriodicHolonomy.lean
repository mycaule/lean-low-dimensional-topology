/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularClockHolonomy

/-! The full projective holonomy of an actual angular period is the ordered
product of its signed crossing translations and its original deck matrix. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- Complete bank clocks, rather than distances alone, determine the actual
holonomy after any positive finite number of transverse crossings. -/
theorem realSLMobius_periodic_clock_holonomy
    (n : ℕ) (hn : 0 < n) (F : ℍ → ℍ) (D D' : Deck)
    (A C : ℕ → Deck) (v : ℕ → ℝ) (t : ℝ)
    (hclock : ∀ i < n,
      (∀ u : ℝ, F (stripClock (A i) u) = C i • stripClock (A i) (u - v i * t)) ∧
      (∀ u : ℝ, F (stripClock (A (i + 1)) u) =
        C i • stripClock (A (i + 1)) (u + v (i + 1) * t)))
    (hA : A n = D * A 0) (hv : v n = v 0)
    (hequiv : ∀ z : ℍ, F (D • z) = D' • F z) :
    realSLMobius D' = realSLMobius
      (C 0 * (crossingTwistProduct A v t n * D) * (C 0)⁻¹) := by
  have hprefix : ∀ k < n,
      realSLMobius (C k) = realSLMobius (C 0 * crossingTwistProduct A v t k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hkn : k < n := by omega
      have hj := realSLMobius_clock_jump F (A (k + 1)) (C k) (C (k + 1))
        (v (k + 1)) t (hclock k hkn).2 (hclock (k + 1) hk).1
      rw [hj, crossingTwistProduct_succ]
      simp only [map_mul, ih hkn, mul_assoc]
  have hlast : n - 1 < n := by omega
  have hsucc : n - 1 + 1 = n := by omega
  have hclose : realSLMobius (D' * C 0) = realSLMobius
      (C (n - 1) * axisTwistMatrix (A n) (v n) t * D) := by
    apply realSLMobius_eq_of_stripClock _ _ (A 0)
    intro u
    have hstart := (hclock 0 hn).1 (u + v 0 * t)
    rw [show u + v 0 * t - v 0 * t = u by ring] at hstart
    have hend := (hclock (n - 1) hlast).2 (u + v 0 * t)
    rw [hsucc] at hend
    calc
      (D' * C 0) • stripClock (A 0) u = D' • F (stripClock (A 0) (u + v 0 * t)) := by
        rw [mul_smul, hstart]
      _ = F (stripClock (A n) (u + v 0 * t)) := by
        simpa only [hA, stripClock, mul_smul] using
          (hequiv (stripClock (A 0) (u + v 0 * t))).symm
      _ = C (n - 1) • stripClock (A n) (u + 2 * v n * t) := by
        rw [hend, hv]
        congr 2
        ring
      _ = (C (n - 1) * axisTwistMatrix (A n) (v n) t * D) • stripClock (A 0) u := by
        simp only [mul_smul]
        rw [show D • stripClock (A 0) u = stripClock (A n) u by
          simp only [hA, stripClock, mul_smul]]
        rw [axisTwistMatrix_clock]
  have hp : crossingTwistProduct A v t n = crossingTwistProduct A v t (n - 1) *
      axisTwistMatrix (A n) (v n) t := by
    simpa only [hsucc] using crossingTwistProduct_succ A v t (n - 1)
  have hproduct : realSLMobius (D' * C 0) =
      realSLMobius (C 0 * (crossingTwistProduct A v t n * D)) := by
    rw [hclose, hp]
    simp only [map_mul, hprefix (n - 1) hlast, mul_assoc]
  apply mul_right_cancel (b := realSLMobius (C 0))
  simpa only [map_mul, map_inv, mul_assoc, inv_mul_cancel, mul_one] using hproduct

/-- The actual metric translation length is exactly the length of the
ordered source crossing word; no asymptotic approximation enters here. -/
theorem translationLength_periodic_clock_holonomy
    (n : ℕ) (hn : 0 < n) (F : ℍ → ℍ) (D D' : Deck)
    (A C : ℕ → Deck) (v : ℕ → ℝ) (t : ℝ)
    (hclock : ∀ i < n,
      (∀ u : ℝ, F (stripClock (A i) u) = C i • stripClock (A i) (u - v i * t)) ∧
      (∀ u : ℝ, F (stripClock (A (i + 1)) u) =
        C i • stripClock (A (i + 1)) (u + v (i + 1) * t)))
    (hA : A n = D * A 0) (hv : v n = v 0)
    (hequiv : ∀ z : ℍ, F (D • z) = D' • F z) :
    hTranslationLength (hSLIsometry D') =
      hTranslationLength (hSLIsometry (crossingTwistProduct A v t n * D)) := by
  rw [hSLIsometry_eq_of_realSLMobius_eq _ _
    (realSLMobius_periodic_clock_holonomy n hn F D D' A C v t hclock hA hv hequiv)]
  exact hSL_translationLength_conjugation _ _

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
