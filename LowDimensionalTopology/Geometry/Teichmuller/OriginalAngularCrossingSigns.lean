/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCrossingSpeed

/-! The actual bank clock always has signed half-speed, so each full
crossing translation has physical displacement equal to the angular time. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

theorem stripSpeed_eq_half_or_neg_half (c : Fin 2) :
    stripSpeed c = 1 / 2 ∨ stripSpeed c = -(1 / 2) := by
  unfold stripSpeed
  split <;> simp

theorem crossingSpeed_eq_half_or_neg_half (γ : ℝ → ℍ) (B : Deck) (r : ℝ) :
    crossingSpeed γ B r = 1 / 2 ∨ crossingSpeed γ B r = -(1 / 2) :=
  stripSpeed_eq_half_or_neg_half _

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
