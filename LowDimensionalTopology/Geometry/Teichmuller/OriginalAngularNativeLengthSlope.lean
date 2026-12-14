/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularOnCutHolonomy
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCrossingLengthSlope

/-! A genuine marked angular family has length slope equal to the exact
number of crossings of its original complete period. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces.NativeOnCutCrossingPeriodData
open Hyperbolic Teichmuller.AngularTwist
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
variable {X : Type} [TopologicalSpace X] {p : ℍ → X} {Γ : Subgroup Deck}
    {Z : Set X} {b : LiZhongQC.Loop X} {T : ℝ} {n : ℕ}

theorem normalizerExtension_period (d : NativeOnCutCrossingPeriodData p Γ Z b T n) :
    d.normalizerExtension n = d.deck * d.normalizerExtension 0 := by
  rw [d.normalizerExtension_le n (by omega), d.normalizerExtension_le 0 (by omega)]
  exact d.normalizer_last

theorem speedExtension_period (d : NativeOnCutCrossingPeriodData p Γ Z b T n) :
    crossingSpeed d.clock (d.normalizerExtension n) (d.cutExtension n) =
      crossingSpeed d.clock (d.normalizerExtension 0) (d.cutExtension 0) := by
  rw [d.normalizerExtension_period, d.cutExtension_le n (by omega),
    d.cutExtension_le 0 (by omega)]
  change crossingSpeed d.clock (d.deck * d.normalizerExtension 0) (d.cuts (Fin.last n)) =
    crossingSpeed d.clock (d.normalizerExtension 0) (d.cuts 0)
  rw [d.cuts_last, d.cuts_zero]
  simpa only [zero_add] using
    crossingSpeed_period d.clock d.deck (d.normalizerExtension 0) T 0 d.equivariance

theorem normalizerExtension_pairwise (d : NativeOnCutCrossingPeriodData p Γ Z b T n)
    (i : ℕ) (hi : i ≤ n) (j : ℕ) (hj : j ≤ n) (hij : i ≠ j) :
    ((HalfPlaneLine.vertical 0).realGLMap
      (Matrix.SpecialLinearGroup.mapGL ℝ (d.normalizerExtension i))).HDisjoint
    ((HalfPlaneLine.vertical 0).realGLMap
      (Matrix.SpecialLinearGroup.mapGL ℝ (d.normalizerExtension j))) := by
  rw [d.normalizerExtension_le i hi, d.normalizerExtension_le j hj]
  apply d.pairwise_disjoint
  intro he
  exact hij (congrArg Fin.val he)

/-- The actual deformed marked period has exactly its geometric crossing slope. -/
theorem tendsto_actual_length_div [ChartedSpace ℂ X]
    (d : NativeOnCutCrossingPeriodData p Γ Z b T n) (hn : 0 < n)
    (hp : LiZhongQC.IsUniformization Γ p) (s : ℝ) (hs : 0 < s)
    (hf : ∀ z ∈ hCanonicalRegion (Fuchsian.hLogDilationSL s),
      ∀ w ∈ hCanonicalRegion (Fuchsian.hLogDilationSL s),
        p z = p w ↔ ∃ k : ℤ, w = Fuchsian.hLogDilationSL (k * s) • z)
    (ho : IsOpen (p ⁻¹' (p '' closedCanonicalSlopeBand s)ᶜ))
    (hZ : Z = p '' (HalfPlaneLine.vertical 0).carrier)
    (F : ℝ → ℍ ≃ₜ ℍ) (hF : ∀ t, IsAngularPlaneLift p s hs t (F t))
    (L : ℝ → ℝ)
    (hL : ∀ t, ∃ D' : Deck, (∀ z : ℍ, F t (d.deck • z) = D' • F t z) ∧
      L t = LiZhongQC.translationLength D') :
    Tendsto (fun t : ℝ => L t / t) atTop (𝓝 (n : ℝ)) := by
  have hword := tendsto_crossingTwistProduct_translationLength_div d.normalizerExtension
    (fun i => crossingSpeed d.clock (d.normalizerExtension i) (d.cutExtension i)) d.deck n hn
    (fun i _ => crossingSpeed_eq_half_or_neg_half _ _ _)
    d.normalizerExtension_period d.speedExtension_period d.normalizerExtension_pairwise
  have he (t : ℝ) : L t = LiZhongQC.translationLength
      (crossingTwistProduct d.normalizerExtension
        (fun i => crossingSpeed d.clock (d.normalizerExtension i) (d.cutExtension i)) t n * d.deck) := by
    obtain ⟨D', hD', hlen⟩ := hL t
    exact hlen.trans (d.actual_translationLength hn hp s hs hf ho hZ t (F t) (hF t) D' hD')
  simpa only [he] using hword

end LowDimensionalTopology.Geometry.Surfaces.NativeOnCutCrossingPeriodData

namespace LowDimensionalTopology.Geometry.Surfaces.NativeCrossingPeriodData
open Hyperbolic Teichmuller.AngularTwist
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
variable {X : Type} [TopologicalSpace X] {p : ℍ → X} {Γ : Subgroup Deck}
    {Z : Set X} {b : LiZhongQC.Loop X} {T : ℝ} {n : ℕ}

/-- Use the original full period based away from the cut directly; the
change of its clock origin and all holonomy comparisons are internal. -/
theorem tendsto_actual_length_div [ChartedSpace ℂ X]
    (d : NativeCrossingPeriodData p Γ Z b T n) (hn : 0 < n)
    (hp : LiZhongQC.IsUniformization Γ p) (s : ℝ) (hs : 0 < s)
    (hf : ∀ z ∈ hCanonicalRegion (Fuchsian.hLogDilationSL s),
      ∀ w ∈ hCanonicalRegion (Fuchsian.hLogDilationSL s),
        p z = p w ↔ ∃ k : ℤ, w = Fuchsian.hLogDilationSL (k * s) • z)
    (ho : IsOpen (p ⁻¹' (p '' closedCanonicalSlopeBand s)ᶜ))
    (hZ : Z = p '' (HalfPlaneLine.vertical 0).carrier)
    (F : ℝ → ℍ ≃ₜ ℍ) (hF : ∀ t, IsAngularPlaneLift p s hs t (F t))
    (L : ℝ → ℝ)
    (hL : ∀ t, ∃ D' : Deck, (∀ z : ℍ, F t (d.deck • z) = D' • F t z) ∧
      L t = LiZhongQC.translationLength D') :
    Tendsto (fun t : ℝ => L t / t) atTop (𝓝 (n : ℝ)) := by
  let d₀ := d.toOnCut hn (fun z => LiZhongQC.s30a_p_smul hp d.deck_mem z)
  exact d₀.tendsto_actual_length_div hn hp s hs hf ho hZ F hF L hL

end LowDimensionalTopology.Geometry.Surfaces.NativeCrossingPeriodData
