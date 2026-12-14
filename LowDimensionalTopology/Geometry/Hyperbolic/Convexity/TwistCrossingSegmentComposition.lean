/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.TwistCrossingConvexityInputs
public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.OrderedCrossingSegment

/-! Exact distance splitting at a constructed intermediate intersection
propagates the midpoint equality restrictions and the uniform endpoint
bounds. The intermediate parameter may differ at the two times. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- The two actual midpoint estimates add along a separating middle line.
Equality in the resulting estimate forces equality in both subestimates. -/
theorem twistCrossingSegmentMidpointControl_of_split
    (F : ℝ → ℍ ≃ₜ ℍ) (α : ℝ → ℝ → ℍ) (σ : ℝ → ℝ) (x c y : ℝ)
    (hsplit : ∀ t u v : ℝ, ∃ w : ℝ,
      twistCrossingSegmentDistance F α x c t u w +
        twistCrossingSegmentDistance F α c y t w v = twistCrossingSegmentDistance F α x y t u v)
    (hleft : TwistCrossingSegmentMidpointControl F α σ x c)
    (hright : TwistCrossingSegmentMidpointControl F α σ c y) :
    TwistCrossingSegmentMidpointControl F α σ x y := by
  intro t r u₁ v₁ u₂ v₂
  obtain ⟨w₁, hw₁⟩ := hsplit t u₁ v₁
  obtain ⟨w₂, hw₂⟩ := hsplit r u₂ v₂
  obtain ⟨hL, hLeq⟩ := hleft t r u₁ w₁ u₂ w₂
  obtain ⟨hR, hReq⟩ := hright t r w₁ v₁ w₂ v₂
  have htri : twistCrossingSegmentDistance F α x y ((t + r) / 2)
      ((u₁ + u₂) / 2) ((v₁ + v₂) / 2) ≤
      twistCrossingSegmentDistance F α x c ((t + r) / 2) ((u₁ + u₂) / 2) ((w₁ + w₂) / 2) +
        twistCrossingSegmentDistance F α c y ((t + r) / 2) ((w₁ + w₂) / 2) ((v₁ + v₂) / 2) :=
    dist_triangle _ _ _
  refine ⟨by linarith, ?_⟩
  intro heq
  have heL : twistCrossingSegmentDistance F α x c ((t + r) / 2)
      ((u₁ + u₂) / 2) ((w₁ + w₂) / 2) =
      (twistCrossingSegmentDistance F α x c t u₁ w₁ +
        twistCrossingSegmentDistance F α x c r u₂ w₂) / 2 := by linarith
  have heR : twistCrossingSegmentDistance F α c y ((t + r) / 2)
      ((w₁ + w₂) / 2) ((v₁ + v₂) / 2) =
      (twistCrossingSegmentDistance F α c y t w₁ v₁ +
        twistCrossingSegmentDistance F α c y r w₂ v₂) / 2 := by linarith
  exact ⟨(hLeq heL).1, (hReq heR).2⟩

/-- An exact actual splitting bounds each subsegment by the original
distance, so the two inherited endpoint constants give a common bound. -/
theorem twistCrossingSegmentEndpointBounds_of_split
    (F : ℝ → ℍ ≃ₜ ℍ) (α : ℝ → ℝ → ℍ) (σ : ℝ → ℝ) (x c y : ℝ)
    (hsplit : ∀ t u v : ℝ, ∃ w : ℝ,
      twistCrossingSegmentDistance F α x c t u w +
        twistCrossingSegmentDistance F α c y t w v = twistCrossingSegmentDistance F α x y t u v)
    (hleft : TwistCrossingSegmentEndpointBounds F α σ x c)
    (hright : TwistCrossingSegmentEndpointBounds F α σ c y) :
    TwistCrossingSegmentEndpointBounds F α σ x y := by
  intro M
  obtain ⟨C₁, hC₁⟩ := hleft M
  obtain ⟨C₂, hC₂⟩ := hright M
  refine ⟨max C₁ C₂, ?_⟩
  intro t u v hM
  obtain ⟨w, hw⟩ := hsplit t u v
  have hL : twistCrossingSegmentDistance F α x c t u w ≤ M := by
    have hp : 0 ≤ twistCrossingSegmentDistance F α c y t w v := dist_nonneg
    linarith
  have hR : twistCrossingSegmentDistance F α c y t w v ≤ M := by
    have hp : 0 ≤ twistCrossingSegmentDistance F α x c t u w := dist_nonneg
    linarith
  exact ⟨(hC₁ t u w hL).1.trans (le_max_left _ _),
    (hC₂ t w v hR).2.trans (le_max_right _ _)⟩

/-- For a nonzero signed intermediate shift and distinct times the
two equality restrictions at that same intermediate point are incompatible. -/
theorem twistCrossingSegment_strict_midpoint_of_split
    (F : ℝ → ℍ ≃ₜ ℍ) (α : ℝ → ℝ → ℍ) (σ : ℝ → ℝ) (x c y : ℝ)
    (hsplit : ∀ t u v : ℝ, ∃ w : ℝ,
      twistCrossingSegmentDistance F α x c t u w +
        twistCrossingSegmentDistance F α c y t w v = twistCrossingSegmentDistance F α x y t u v)
    (hleft : TwistCrossingSegmentMidpointControl F α σ x c)
    (hright : TwistCrossingSegmentMidpointControl F α σ c y)
    (hc : σ c ≠ 0) (t r u₁ v₁ u₂ v₂ : ℝ) (htr : t ≠ r) :
    twistCrossingSegmentDistance F α x y ((t + r) / 2) ((u₁ + u₂) / 2) ((v₁ + v₂) / 2) <
      (twistCrossingSegmentDistance F α x y t u₁ v₁ +
        twistCrossingSegmentDistance F α x y r u₂ v₂) / 2 := by
  have htotal := twistCrossingSegmentMidpointControl_of_split F α σ x c y hsplit hleft hright
    t r u₁ v₁ u₂ v₂
  apply lt_of_le_of_ne htotal.1
  intro he
  obtain ⟨w₁, hw₁⟩ := hsplit t u₁ v₁
  obtain ⟨w₂, hw₂⟩ := hsplit r u₂ v₂
  obtain ⟨hL, hLeq⟩ := hleft t r u₁ w₁ u₂ w₂
  obtain ⟨hR, hReq⟩ := hright t r w₁ v₁ w₂ v₂
  have htri : twistCrossingSegmentDistance F α x y ((t + r) / 2)
      ((u₁ + u₂) / 2) ((v₁ + v₂) / 2) ≤
      twistCrossingSegmentDistance F α x c ((t + r) / 2) ((u₁ + u₂) / 2) ((w₁ + w₂) / 2) +
        twistCrossingSegmentDistance F α c y ((t + r) / 2) ((w₁ + w₂) / 2) ((v₁ + v₂) / 2) :=
    dist_triangle _ _ _
  have heL : twistCrossingSegmentDistance F α x c ((t + r) / 2)
      ((u₁ + u₂) / 2) ((w₁ + w₂) / 2) =
      (twistCrossingSegmentDistance F α x c t u₁ w₁ +
        twistCrossingSegmentDistance F α x c r u₂ w₂) / 2 := by linarith
  have heR : twistCrossingSegmentDistance F α c y ((t + r) / 2)
      ((w₁ + w₂) / 2) ((v₁ + v₂) / 2) =
      (twistCrossingSegmentDistance F α c y t w₁ v₁ +
        twistCrossingSegmentDistance F α c y r w₂ v₂) / 2 := by linarith
  have hminus := (hLeq heL).2
  have hplus := (hReq heR).1
  have hzero : σ c * (r - t) = 0 := by linarith
  exact htr ((sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hc)).symm)

end LowDimensionalTopology.Geometry.Hyperbolic
