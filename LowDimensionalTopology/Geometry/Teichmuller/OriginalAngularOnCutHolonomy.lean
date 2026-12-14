/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularActualHolonomy
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCrossingSigns
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeOnCutCrossingPeriodData
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Products.TwistProjectiveLength

/-! Apply the actual angular holonomy law directly to the finite native
crossing data, retaining the same complete source period and target deck. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces.NativeOnCutCrossingPeriodData
open Hyperbolic
open Teichmuller.AngularTwist
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
variable {X : Type} [TopologicalSpace X] {p : ℍ → X} {Γ : Subgroup Deck}
    {Z : Set X} {b : LiZhongQC.Loop X} {T : ℝ} {n : ℕ}

/-- Extend only the indexing convention, keeping every original finite lift. -/
def normalizerExtension (d : NativeOnCutCrossingPeriodData p Γ Z b T n) (i : ℕ) : Deck :=
  d.normalizer ⟨min i n, lt_of_le_of_lt (min_le_right i n) (Nat.lt_succ_self n)⟩

/-- The finite actual crossing times with the last value repeated afterwards. -/
def cutExtension (d : NativeOnCutCrossingPeriodData p Γ Z b T n) (i : ℕ) : ℝ :=
  d.cuts ⟨min i n, lt_of_le_of_lt (min_le_right i n) (Nat.lt_succ_self n)⟩

@[simp] theorem normalizerExtension_le (d : NativeOnCutCrossingPeriodData p Γ Z b T n)
    (i : ℕ) (hi : i ≤ n) : d.normalizerExtension i = d.normalizer ⟨i, by omega⟩ := by
  simp only [normalizerExtension, min_eq_left hi]

@[simp] theorem cutExtension_le (d : NativeOnCutCrossingPeriodData p Γ Z b T n)
    (i : ℕ) (hi : i ≤ n) : d.cutExtension i = d.cuts ⟨i, by omega⟩ := by
  simp only [cutExtension, min_eq_left hi]

/-- A transverse full period cannot coincide with any of its disjoint cut lifts. -/
theorem clock_trace_ne (d : NativeOnCutCrossingPeriodData p Γ Z b T n) (hn : 0 < n)
    (i : Fin (n + 1)) : range d.clock ≠ range (stripClock (d.normalizer i)) := by
  intro he
  obtain ⟨j, hij⟩ : ∃ j : Fin (n + 1), i ≠ j := by
    by_cases hi : i = 0
    · refine ⟨Fin.last n, ?_⟩
      intro h
      have hv := congrArg Fin.val (hi.symm.trans h)
      simp only [Fin.val_zero, Fin.val_last] at hv
      omega
    · exact ⟨0, hi⟩
  have hd := (d.pairwise_disjoint hij).2.2
  apply disjoint_left.mp hd
  · rw [← translated_imaginaryAxisParam_range]
    exact he ▸ mem_range_self (d.cuts j)
  · rw [← translated_imaginaryAxisParam_range]
    exact d.crossing j

/-- The actual source crossing data determines the deformed deck action. -/
theorem actual_holonomy [ChartedSpace ℂ X]
    (d : NativeOnCutCrossingPeriodData p Γ Z b T n) (hn : 0 < n)
    (hp : LiZhongQC.IsUniformization Γ p) (s : ℝ) (hs : 0 < s)
    (hf : ∀ z ∈ hCanonicalRegion (Fuchsian.hLogDilationSL s),
      ∀ w ∈ hCanonicalRegion (Fuchsian.hLogDilationSL s),
        p z = p w ↔ ∃ k : ℤ, w = Fuchsian.hLogDilationSL (k * s) • z)
    (ho : IsOpen (p ⁻¹' (p '' closedCanonicalSlopeBand s)ᶜ))
    (hZ : Z = p '' (HalfPlaneLine.vertical 0).carrier)
    (t : ℝ) (F : ℍ ≃ₜ ℍ) (hF : IsAngularPlaneLift p s hs t F)
    (D' : Deck) (hequiv : ∀ z : ℍ, F (d.deck • z) = D' • F z) :
    ∃ C : Deck, realSLMobius D' = realSLMobius C *
      realSLMobius (crossingTwistProduct d.normalizerExtension
        (fun i => crossingSpeed d.clock (d.normalizerExtension i) (d.cutExtension i)) t n * d.deck) *
      (realSLMobius C)⁻¹ := by
  have hdeck (u v : ℍ) (huv : p u = p v) :
      ∃ B : Deck, (∀ w : ℍ, p (B • w) = p w) ∧ B • u = v := by
    obtain ⟨B, hB, he⟩ := (hp.2.2.2 u v).mp huv
    exact ⟨B, LiZhongQC.s30a_p_smul hp hB, he⟩
  refine hF.actual_periodic_holonomy p s hp.1.isLocalHomeomorph hf hs t F ho hdeck
    d.geodesic n hn d.cutExtension d.normalizerExtension ?_ ?_ ?_ ?_ ?_
    d.deck D' T ?_ ?_ d.equivariance hequiv
  · intro i hi
    rw [d.cutExtension_le i (by omega), d.cutExtension_le (i + 1) (by omega)]
    exact d.cuts.strictMono (by change i < i + 1; omega)
  · intro i hi w
    rw [d.normalizerExtension_le i hi]
    exact LiZhongQC.s30a_p_smul hp (d.normalizer_mem _) w
  · intro i hi
    rw [d.cutExtension_le i hi, d.normalizerExtension_le i hi]
    exact d.crossing _
  · intro i hi
    rw [d.normalizerExtension_le i hi]
    exact d.clock_trace_ne hn _
  · intro i hi r hr h
    rw [d.cutExtension_le i (by omega), d.cutExtension_le (i + 1) (by omega)] at hr
    exact d.gap ⟨i, hi⟩ r hr (hZ.symm ▸ h)
  · rw [d.cutExtension_le n (by omega), d.cutExtension_le 0 (by omega)]
    change d.cuts (Fin.last n) = d.cuts 0 + T
    rw [d.cuts_last, d.cuts_zero, zero_add]
  · rw [d.normalizerExtension_le n (by omega), d.normalizerExtension_le 0 (by omega)]
    exact d.normalizer_last

/-- The actual target period length is exactly the original signed crossing
word length, for every real deformation time. -/
theorem actual_translationLength [ChartedSpace ℂ X]
    (d : NativeOnCutCrossingPeriodData p Γ Z b T n) (hn : 0 < n)
    (hp : LiZhongQC.IsUniformization Γ p) (s : ℝ) (hs : 0 < s)
    (hf : ∀ z ∈ hCanonicalRegion (Fuchsian.hLogDilationSL s),
      ∀ w ∈ hCanonicalRegion (Fuchsian.hLogDilationSL s),
        p z = p w ↔ ∃ k : ℤ, w = Fuchsian.hLogDilationSL (k * s) • z)
    (ho : IsOpen (p ⁻¹' (p '' closedCanonicalSlopeBand s)ᶜ))
    (hZ : Z = p '' (HalfPlaneLine.vertical 0).carrier)
    (t : ℝ) (F : ℍ ≃ₜ ℍ) (hF : IsAngularPlaneLift p s hs t F)
    (D' : Deck) (hequiv : ∀ z : ℍ, F (d.deck • z) = D' • F z) :
    LiZhongQC.translationLength D' = LiZhongQC.translationLength
      (crossingTwistProduct d.normalizerExtension
        (fun i => crossingSpeed d.clock (d.normalizerExtension i) (d.cutExtension i)) t n * d.deck) := by
  obtain ⟨C, hC⟩ := d.actual_holonomy hn hp s hs hf ho hZ t F hF D' hequiv
  exact translationLength_eq_of_projective_conjugate _ _ (realSLMobius C) hC

end LowDimensionalTopology.Geometry.Surfaces.NativeOnCutCrossingPeriodData
