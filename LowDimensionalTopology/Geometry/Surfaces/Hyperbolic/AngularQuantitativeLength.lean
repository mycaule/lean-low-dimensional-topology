/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AngularGapPeriodBounds
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ActualOrderedAngularPeriod

/-! The length error is uniform in the twist time, with the genuine intersection slope. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces.NativeOnCutCrossingPeriodData
open Hyperbolic Fuchsian Mobius Teichmuller.AngularTwist

local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
variable {X : Type} [TopologicalSpace X] {p : ℍ → X} {Γ : Subgroup Deck}
    {Z : Set X} {b : LiZhongQC.Loop X} {T : ℝ} {n : ℕ}

/-- The complete period pays once for every crossing. The loss only
depends on the initial length, the core length and the crossing number. -/
theorem actual_crossing_length_error [ChartedSpace ℂ X]
    (d : NativeOnCutCrossingPeriodData p Γ Z b T n) (hn : 0 < n)
    (hp : LiZhongQC.IsUniformization Γ p) (s : ℝ) (hs : 0 < s)
    (hf : ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      ∀ w ∈ hCanonicalRegion (hLogDilationSL s),
        p z = p w ↔ ∃ k : ℤ, w = hLogDilationSL (k * s) • z)
    (ho : IsOpen (p ⁻¹' (p '' closedCanonicalSlopeBand s)ᶜ))
    (hZ : Z = p '' (HalfPlaneLine.vertical 0).carrier)
    (t : ℝ) (F : ℍ ≃ₜ ℍ) (hF : IsAngularPlaneLift p s hs t F)
    (E : Deck) (hequiv : ∀ z : ℍ, F (d.deck • z) = E • F z)
    (hD : realSLMobius d.deck ≠ 1) (htD : 4 < (Matrix.trace d.deck.val) ^ 2)
    (htE : 4 < (Matrix.trace E.val) ^ 2) :
    |LiZhongQC.translationLength E - (n : ℝ) * (|t|)| ≤
      LiZhongQC.translationLength d.deck + (n : ℝ) * (4 * s + 4) := by
  have hd := equivariant_hGeodesic_axis_and_period d.deck hD htD d.geodesic T d.equivariance
  have hh := qc_isHyperbolic_of_hTranslationLength_pos d.deck
    (hHyperbolic_translationLength_pos d.deck hD htD)
  have hlen : T = LiZhongQC.translationLength d.deck := by
    rw [liZhong_translationLength_eq_native d.deck hh]
    simpa only [abs_of_pos d.period_pos] using hd.2
  obtain ⟨w, hw, he⟩ :=
    d.exists_ordered_deformed_period_clocks hn hp s hs t F hF E hequiv hD htD htE
  change d.gapPeriodCost F w = LiZhongQC.translationLength E at he
  have hl := d.gapPeriodCost_lower hp s hs hf ho hZ t F hF hn w hw
  rw [he] at hl
  have hu := (d.translationLength_le_gapPeriodCost F E hequiv htE _
    d.originalClockParameter_period).trans (d.originalClock_gapPeriodCost_le hp s hs hf ho hZ t F hF hn)
  have hc : 0 ≤ (n : ℝ) * (4 * s + 4) := by positivity
  rw [abs_le]
  constructor <;> linarith

end LowDimensionalTopology.Geometry.Surfaces.NativeOnCutCrossingPeriodData
