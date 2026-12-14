/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.GeodesicSegments

/-! The adjacent-segment inputs for the finite crossing induction
for twist lengths. The endpoint signs use the same fixed crossing orientation, with
opposite signs for arrival and departure at an intermediate line. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- The actual distance between specified points on two moving lines. -/
def twistCrossingSegmentDistance (F : ℝ → ℍ ≃ₜ ℍ) (α : ℝ → ℝ → ℍ)
    (x y t u v : ℝ) : ℝ :=
  dist (F t (α x u)) (F t (α y v))

/-- Midpoint convexity and its equality restriction for one ordered pair
of crossings. Arrival at the right line has the opposite signed shift. -/
def TwistCrossingSegmentMidpointControl
    (F : ℝ → ℍ ≃ₜ ℍ) (α : ℝ → ℝ → ℍ) (σ : ℝ → ℝ) (x y : ℝ) : Prop :=
  ∀ t r u₁ v₁ u₂ v₂ : ℝ,
    twistCrossingSegmentDistance F α x y ((t + r) / 2) ((u₁ + u₂) / 2) ((v₁ + v₂) / 2) ≤
      (twistCrossingSegmentDistance F α x y t u₁ v₁ +
        twistCrossingSegmentDistance F α x y r u₂ v₂) / 2 ∧
    (twistCrossingSegmentDistance F α x y ((t + r) / 2) ((u₁ + u₂) / 2) ((v₁ + v₂) / 2) =
      (twistCrossingSegmentDistance F α x y t u₁ v₁ +
        twistCrossingSegmentDistance F α x y r u₂ v₂) / 2 →
      u₂ - u₁ = σ x * (r - t) ∧ v₂ - v₁ = -(σ y) * (r - t))

/-- A distance sublevel uniformly bounds both signed endpoint parameters
throughout the actual moving family. -/
def TwistCrossingSegmentEndpointBounds
    (F : ℝ → ℍ ≃ₜ ℍ) (α : ℝ → ℝ → ℍ) (σ : ℝ → ℝ) (x y : ℝ) : Prop :=
  ∀ M : ℝ, ∃ C : ℝ, ∀ t u v : ℝ,
    twistCrossingSegmentDistance F α x y t u v ≤ M →
      |u - σ x * t| ≤ C ∧ |v + σ y * t| ≤ C

/-- The midpoint assertion is supplied only for consecutive crossings
in the fixed finite crossing set. -/
def TwistAdjacentSegmentMidpointControl
    (E : Set ℝ) (F : ℝ → ℍ ≃ₜ ℍ) (α : ℝ → ℝ → ℍ) (σ : ℝ → ℝ) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, x < y → E ∩ Ioo x y = ∅ →
    TwistCrossingSegmentMidpointControl F α σ x y

/-- The endpoint bound is supplied only for consecutive crossings. -/
def TwistAdjacentSegmentEndpointBounds
    (E : Set ℝ) (F : ℝ → ℍ ≃ₜ ℍ) (α : ℝ → ℝ → ℍ) (σ : ℝ → ℝ) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, x < y → E ∩ Ioo x y = ∅ →
    TwistCrossingSegmentEndpointBounds F α σ x y

end LowDimensionalTopology.Geometry.Hyperbolic
