/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffIsometricTransport

/-! Actual original BV foot phases compose. Replacing either foot by a point
whose displacement is an integer half-period preserves the phase square. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Surfaces
variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  {M : HyperbolicSurfaceModel R}

/-- Actual ordered-foot phases compose by adding the original BV length
coordinate differences modulo the original complete cuff length. -/
theorem originalCuffTwistPhase_mul
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (a b c : range q.curve) :
    originalCuffTwistPhase q hq a b * originalCuffTwistPhase q hq b c =
      originalCuffTwistPhase q hq a c := by
  unfold originalCuffTwistPhase originalCuffSignedDisplacement
  rw [← AddCircle.toCircle_add, ← AddCircle.coe_add]
  congr 2
  ring

/-- Replacing each actual endpoint by any point an integer half-period
away preserves the doubled original BV phase, including coincident feet. -/
theorem originalCuffTwistPhase_sq_eq_of_endpoint_halfperiods
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (a₀ a₁ b₀ b₁ : range q.curve)
    (h₀ : originalCuffTwistPhase q hq a₀ b₀ ^ 2 = 1)
    (h₁ : originalCuffTwistPhase q hq a₁ b₁ ^ 2 = 1) :
    originalCuffTwistPhase q hq b₀ b₁ ^ 2 = originalCuffTwistPhase q hq a₀ a₁ ^ 2 := by
  have hcompose : originalCuffTwistPhase q hq b₀ b₁ =
      (originalCuffTwistPhase q hq a₀ b₀)⁻¹ * originalCuffTwistPhase q hq a₀ a₁ *
        originalCuffTwistPhase q hq a₁ b₁ := by
    rw [← originalCuffTwistPhase_reverse q hq a₀ b₀,
      originalCuffTwistPhase_mul, originalCuffTwistPhase_mul]
  rw [hcompose, mul_pow, mul_pow, inv_pow, h₀, h₁]
  simp

end LowDimensionalTopology.Geometry.Surfaces
