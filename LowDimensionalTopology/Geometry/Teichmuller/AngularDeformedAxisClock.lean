/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AngularConjugateAxisIntersection

/-! A true target-axis clock based at an actual image cuff, with exactly the
full original target deck period. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Mobius
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- Anchor the actual unit-speed target axis on the specified image cuff. -/
theorem exists_deformed_axis_clock_at_cuff
    (D E : Deck) (hD : realSLMobius D ≠ 1) (htD : 4 < (Matrix.trace D.val) ^ 2)
    (hE : realSLMobius E ≠ 1) (htE : 4 < (Matrix.trace E.val) ^ 2)
    (F : ℍ ≃ₜ ℍ) (hDE : ∀ z : ℍ, F (D • z) = E • F z)
    (γ : ℝ → ℍ) (haxis : range γ = (hHyperbolicAxis D hD htD).carrier)
    (A : Deck) (hx : γ 0 ∈ range (stripClock A)) (hne : range γ ≠ range (stripClock A)) :
    ∃ δ : ℝ → ℍ, IsHGeodesicParam δ ∧
      (∀ t, δ (t + hTranslationLength (hSLIsometry E)) = E • δ t) ∧
      ∃ w : ℝ, δ 0 = F (stripClock A w) := by
  obtain ⟨z, hzAxis, u, hu, hFu⟩ := conjugate_axis_intersects_image_stripClock
    D E hD htD hE htE F hDE γ haxis A hx hne
  obtain ⟨w, hw⟩ := hu
  obtain ⟨κ, hκ, hκrange, _, hκperiod⟩ := exists_unitSpeed_axis_with_actual_period E hE htE
  obtain ⟨a, ha⟩ := hκrange.symm.subset hzAxis
  let δ : ℝ → ℍ := fun t => κ (t + a)
  have hrange : range δ = range κ := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t + a, rfl⟩
    · rintro ⟨t, rfl⟩
      refine ⟨t - a, ?_⟩
      change κ ((t - a) + a) = κ t
      rw [sub_add_cancel]
  refine ⟨δ, ⟨hκ.1.comp (isometry_add_right a), hrange.symm ▸ hκ.2⟩, ?_, w, ?_⟩
  · intro t
    change κ ((t + hTranslationLength (hSLIsometry E)) + a) = E • κ (t + a)
    rw [show (t + hTranslationLength (hSLIsometry E)) + a =
      (t + a) + hTranslationLength (hSLIsometry E) by ring]
    exact hκperiod _
  · change κ (0 + a) = F (stripClock A w)
    rw [zero_add, ha, hw, hFu]

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
