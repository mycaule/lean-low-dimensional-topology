/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AngularAdjacentAxisPeriodBounds
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularClockHolonomy

/-! The common left complementary-piece frame fixes the incoming adjacent
line and sends the outgoing line by exactly the full signed central twist. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian Mobius
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- A shift in the complete real clock does not change its image line. -/
theorem image_stripClock_eq_of_shift (F : ℍ → ℍ) (B P : Deck) (a : ℝ)
    (hF : ∀ u, F (stripClock B u) = P • stripClock B (u + a)) :
    F '' range (stripClock B) = (P • · : ℍ → ℍ) '' range (stripClock B) := by
  ext z
  constructor
  · rintro ⟨w, ⟨u, rfl⟩, rfl⟩
    exact ⟨stripClock B (u + a), mem_range_self _, (hF u).symm⟩
  · rintro ⟨w, ⟨u, rfl⟩, rfl⟩
    refine ⟨stripClock B (u - a), mem_range_self _, ?_⟩
    rw [hF, sub_add_cancel]

/-- Removing one actual piece frame retains the incoming cuff and shifts the
outgoing cuff by the true full angular displacement. -/
theorem normalize_adjacent_axis_points
    (F : ℍ → ℍ) (A B C P Q : Deck) (v t a b Lold Lnew : ℝ)
    (hB : ∀ u, F (stripClock B u) = P • stripClock B (u + a))
    (hAleft : ∀ u, F (stripClock A u) = P • stripClock A (u + v * t))
    (hAright : ∀ u, F (stripClock A u) = Q • stripClock A (u - v * t))
    (hC : ∀ u, F (stripClock C u) = Q • stripClock C (u + b))
    (hpoints : ∃ b₀ c₀ b₁ c₁ : ℍ,
      b₀ ∈ range (stripClock B) ∧ c₀ ∈ range (stripClock C) ∧
      b₁ ∈ F '' range (stripClock B) ∧ c₁ ∈ F '' range (stripClock C) ∧
      dist b₀ c₀ ≤ Lold ∧ dist b₁ c₁ ≤ Lnew) :
    ∃ b₀ c₀ b₁ c₁ : ℍ,
      b₀ ∈ range (stripClock B) ∧ c₀ ∈ range (stripClock C) ∧
      b₁ ∈ range (stripClock B) ∧ c₁ ∈ range (stripClock C) ∧
      dist b₀ c₀ ≤ Lold ∧ dist b₁ (axisTwistMatrix A v t • c₁) ≤ Lnew := by
  have hQ := realSLMobius_clock_jump F A P Q v t hAleft hAright
  have hQact (z : ℍ) : Q • z = (P * axisTwistMatrix A v t) • z :=
    congrArg (fun f : ℍ ≃ᵢ ℍ => f z) (hSLIsometry_eq_of_realSLMobius_eq _ _ hQ)
  have hFB := image_stripClock_eq_of_shift F B P a hB
  have hFC := image_stripClock_eq_of_shift F C Q b hC
  obtain ⟨b₀, c₀, b₁, c₁, hb₀, hc₀, hb₁, hc₁, hold, hnew⟩ := hpoints
  obtain ⟨b', hb', hPb⟩ := hFB.subset hb₁
  obtain ⟨c', hc', hQc⟩ := hFC.subset hc₁
  change P • b' = b₁ at hPb
  change Q • c' = c₁ at hQc
  refine ⟨b₀, c₀, b', c', hb₀, hc₀, hb', hc', hold, ?_⟩
  have he : P • (axisTwistMatrix A v t • c') = c₁ := by
    rw [← mul_smul, ← hQact, hQc]
  have hdist : dist b' (axisTwistMatrix A v t • c') = dist b₁ c₁ := by
    rw [← (isometry_smul ℍ P).dist_eq, hPb, he]
  exact hdist.trans_le hnew

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
