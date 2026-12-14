/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.CanonicalFanLoopWinding
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.ClosedHalfPlaneLoopWinding

/-! Positive winding selects the strict right side of the first arc
between a lower and an upper imaginary-axis crossing. The two crossings
can occur at any distinct circle times. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Complex
open scoped Real

namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis
open LiZhongQC

/-- A nonzero positively winding loop with only its two displayed
imaginary-axis crossings must travel on the right between its lower and
upper crossing, independently of their angular separation. -/
theorem loop_first_arc_positive_of_positive_log_change
    (γ : ℝ → ℂ) (hγ : ContinuousOn γ (Icc 0 1)) (hper : γ 1 = γ 0)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hre0 : (γ 0).re = 0) (hrec : (γ c).re = 0)
    (hdown : (γ 0).im < 0) (hup : 0 < (γ c).im)
    (haxis : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).re = 0 → t = 0 ∨ t = c ∨ t = 1)
    (L : ℝ → ℂ) (hL : ContinuousOn L (Icc 0 1))
    (hLe : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L t) = γ t)
    (hchange : L 1 - L 0 = 2 * Real.pi * Complex.I) :
    ∀ t ∈ Ioo (0 : ℝ) c, 0 < (γ t).re := by
  have hsplit (U : Set ℝ) (hU : U ⊆ Icc 0 1) (hc : IsPreconnected U)
      (hUa : ∀ t ∈ U, (γ t).re ≠ 0) :
      (∀ t ∈ U, (γ t).re < 0) ∨ (∀ t ∈ U, 0 < (γ t).re) := by
    let f : ℝ → ℝ := fun t => (γ t).re
    have hfc : ContinuousOn f U := Complex.continuous_re.comp_continuousOn (hγ.mono hU)
    have hconn := hc.image f hfc
    have hsub : f '' U ⊆ Iio 0 ∪ Ioi 0 := by
      rintro _ ⟨t, ht, rfl⟩
      exact lt_or_gt_of_ne (hUa t ht)
    have hdis : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
      disjoint_left.mpr (fun _ hn hp => lt_asymm hn hp)
    rcases hconn.subset_or_subset isOpen_Iio isOpen_Ioi hdis hsub with hn | hp
    · exact Or.inl (fun t ht => hn (mem_image_of_mem f ht))
    · exact Or.inr (fun t ht => hp (mem_image_of_mem f ht))
  have hleftsub : Ioo (0 : ℝ) c ⊆ Icc 0 1 :=
    fun _ ht => ⟨ht.1.le, ht.2.le.trans hc1.le⟩
  have hrightsub : Ioo c (1 : ℝ) ⊆ Icc 0 1 :=
    fun _ ht => ⟨hc0.le.trans ht.1.le, ht.2.le⟩
  have hleftne : ∀ t ∈ Ioo (0 : ℝ) c, (γ t).re ≠ 0 := by
    intro t ht he
    rcases haxis t (hleftsub ht) he with he | he | he <;> linarith [ht.1, ht.2]
  have hrightne : ∀ t ∈ Ioo c (1 : ℝ), (γ t).re ≠ 0 := by
    intro t ht he
    rcases haxis t (hrightsub ht) he with he | he | he <;> linarith [ht.1, ht.2]
  rcases hsplit (Ioo 0 c) hleftsub isPreconnected_Ioo hleftne with hn | hp
  · rcases hsplit (Ioo c 1) hrightsub isPreconnected_Ioo hrightne with hnn | hpp
    · have hnonpos : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).re ≤ 0 := by
        intro t ht
        rcases eq_or_lt_of_le ht.1 with he | ht0
        · subst t
          exact hre0.le
        · rcases lt_trichotomy t c with htc | he | hct
          · exact (hn t ⟨ht0, htc⟩).le
          · subst t
            exact hrec.le
          · rcases eq_or_lt_of_le ht.2 with he | ht1
            · subst t
              rw [hper]
              exact hre0.le
            · exact (hnn t ⟨hct, ht1⟩).le
      have hz := log_change_eq_zero_of_nonpos_re γ hγ hper hne hnonpos L hL hLe
      rw [hchange] at hz
      have hi := congrArg Complex.im hz
      simp at hi
    · have hz := log_change_eq_neg_of_two_halfPlane_arcs γ hγ hper hc0 hc1 hdown hup hn hpp L hL hLe
      rw [hchange] at hz
      have hi := congrArg Complex.im hz
      simp at hi
      nlinarith [Real.pi_pos]
  · exact hp

end LowDimensionalTopology.Geometry.Auxiliary.Analysis
