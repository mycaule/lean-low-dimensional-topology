/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.SensePreservingLocalWinding
public import LowDimensionalTopology.External.LiZhongQC.Lemmas.LowGenusQC
public import Mathlib.Analysis.Complex.Convex

/-! Positive local winding forbids reversing the sides of an oriented
axis. The zero-avoiding affine homotopy is the same geometric argument
as ComplexAxisSideHomology, evaluated by the credited LiZhongQC winding
API instead of singular local homology. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Complex
open scoped Real unitInterval

namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis
open LiZhongQC

/-- A positive-winding homeomorphism fixing zero cannot reverse both
strict real sides while retaining the orientation of the imaginary axis. -/
theorem not_axis_side_flip_of_positiveLocalWinding
    (F : ℂ ≃ₜ ℂ) (hF0 : F 0 = 0) (hF : HasPositiveLocalWindingAt F 0)
    (hflip : ∀ z : ℂ, z.re ≠ 0 → (F z).re * z.re < 0)
    (haxis : ∀ z : ℂ, z.re = 0 → z ≠ 0 → 0 < (F z).im * z.im) : False := by
  let L : C(ℂ, ℂ) := ⟨fun z => -(starRingEnd ℂ) z, by fun_prop⟩
  let H := ContinuousMap.Homotopy.affine (ContinuousMap.ofClass F) L
  have hH (t : I) (z : ℂ) (hz : z ∉ ({0} : Set ℂ)) : H (t, z) ∉ ({0} : Set ℂ) := by
    intro hzero
    have hz0 : z ≠ 0 := hz
    change H (t, z) = 0 at hzero
    dsimp only [H] at hzero
    rw [ContinuousMap.Homotopy.affine_apply, AffineMap.lineMap_apply_module] at hzero
    by_cases hre : z.re = 0
    · have him : z.im ≠ 0 := by
        intro him
        exact hz0 (Complex.ext hre him)
      have ha := haxis z hre hz0
      have hb : 0 < z.im * z.im := mul_self_pos.mpr him
      have hc := (convex_Ioi (0 : ℝ)).lineMap_mem ha hb t.property
      have heq : (1 - (t : ℝ)) * (F z).im + (t : ℝ) * z.im = 0 := by
        simpa [L, Complex.real_smul, ContinuousMap.coe_mk] using congrArg Complex.im hzero
      have hw : (1 - (t : ℝ)) * ((F z).im * z.im) + (t : ℝ) * (z.im * z.im) = 0 := by
        calc
          _ = ((1 - (t : ℝ)) * (F z).im + (t : ℝ) * z.im) * z.im := by ring
          _ = 0 := by rw [heq, zero_mul]
      change 0 < AffineMap.lineMap ((F z).im * z.im) (z.im * z.im) (t : ℝ) at hc
      rw [AffineMap.lineMap_apply_module] at hc
      exact hc.ne' hw
    · have ha := hflip z hre
      have hb : -(z.re * z.re) < 0 := neg_neg_of_pos (mul_self_pos.mpr hre)
      have hc := (convex_Iio (0 : ℝ)).lineMap_mem ha hb t.property
      have heq : (1 - (t : ℝ)) * (F z).re + (t : ℝ) * -z.re = 0 := by
        simpa [L, Complex.real_smul, ContinuousMap.coe_mk] using congrArg Complex.re hzero
      have hw : (1 - (t : ℝ)) * ((F z).re * z.re) + (t : ℝ) * -(z.re * z.re) = 0 := by
        calc
          _ = ((1 - (t : ℝ)) * (F z).re + (t : ℝ) * -z.re) * z.re := by ring
          _ = 0 := by rw [heq, zero_mul]
      change AffineMap.lineMap ((F z).re * z.re) (-(z.re * z.re)) (t : ℝ) < 0 at hc
      rw [AffineMap.lineMap_apply_module] at hc
      exact hc.ne hw
  obtain ⟨r, hr, hw⟩ := hF
  let ρ := r / 2
  have hρ : 0 < ρ := half_pos hr
  let K : ℝ → ℝ → ℂ := fun s t =>
    H (projIcc 0 1 zero_le_one s, ρ * Complex.exp (2 * π * Complex.I * t))
  have hc : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1) := by
    have hp : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
    exact (by dsimp [K]; fun_prop : Continuous (Function.uncurry K)).continuousOn
  have hper : ∀ s ∈ Icc (0 : ℝ) 1, K s 1 = K s 0 := by
    intro s _
    simp [K]
  have hn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, K s t ≠ 0 := by
    intro s _ t _
    apply hH
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne') (Complex.exp_ne_zero _)
  obtain ⟨A, hA, hAe⟩ := exists_continuousOn_log_lift
    (γ := K 0) (w := 0) (by
      have h0 : Continuous (K 0) := by
        have hp : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
        dsimp [K]; fun_prop
      exact h0.continuousOn) (fun t ht => hn 0 ⟨le_rfl, zero_le_one⟩ t ht)
  obtain ⟨B, hB, hBe⟩ := exists_continuousOn_log_lift
    (γ := K 1) (w := 0) (by
      have h1 : Continuous (K 1) := by
        have hp : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
        dsimp [K]; fun_prop
      exact h1.continuousOn) (fun t ht => hn 1 ⟨zero_le_one, le_rfl⟩ t ht)
  have hAp : A 1 - A 0 = 2 * π * Complex.I := by
    apply hw ρ hρ (half_lt_self hr) A hA
    intro t ht
    simpa [K, H, hF0] using hAe t ht
  have hBn : B 1 - B 0 = -(2 * π * Complex.I) := by
    apply s24q_lg_winding_neg (α := 0) (β := -1) (by norm_num) hρ hB
    intro t ht
    simpa [K, H, L] using hBe t ht
  have he := lift_change_eq_of_homotopy hc hper hn hA hB hAe hBe
  rw [hAp, hBn] at he
  have hi := congrArg Complex.im he
  simp at hi
  nlinarith [Real.pi_pos]

/-- A topological plane homeomorphism preserving positive local winding and the oriented imaginary axis preserves both strict sides.
Its axis clock need only preserve order; no derivative is requested. -/
theorem complex_axis_sides_preserved_of_positiveLocalWinding
    (F : ℂ ≃ₜ ℂ) (hF0 : F 0 = 0)
    (hF : HasPositiveLocalWindingAt F 0)
    (haxis : ∀ z : ℂ, (F z).re = 0 ↔ z.re = 0)
    (hclock : ∀ z : ℂ, z.re = 0 → z ≠ 0 → 0 < (F z).im * z.im) (z : ℂ) :
    ((F z).re < 0 ↔ z.re < 0) ∧ (0 < (F z).re ↔ 0 < z.re) := by
  have hsplit (S : Set ℂ) (hS : IsPreconnected S) (hne : ∀ w ∈ S, w.re ≠ 0) :
      (∀ w ∈ S, (F w).re < 0) ∨ (∀ w ∈ S, 0 < (F w).re) := by
    have hc := hS.image F F.continuous.continuousOn
    have hs : F '' S ⊆ {w : ℂ | w.re < 0} ∪ {w : ℂ | 0 < w.re} := by
      rintro _ ⟨w, hw, rfl⟩
      exact lt_or_gt_of_ne (fun he => hne w hw ((haxis w).mp he))
    rcases hc.subset_or_subset (isOpen_lt Complex.continuous_re continuous_const)
      (isOpen_lt continuous_const Complex.continuous_re)
      (disjoint_left.mpr fun w hn hp => lt_asymm (show w.re < 0 from hn) (show 0 < w.re from hp)) hs
      with h | h
    · exact Or.inl (fun w hw => h (mem_image_of_mem F hw))
    · exact Or.inr (fun w hw => h (mem_image_of_mem F hw))
  have hp := hsplit {w : ℂ | 0 < w.re} (convex_halfSpace_re_gt 0).isPreconnected
    (fun _ hw => ne_of_gt hw)
  have hn := hsplit {w : ℂ | w.re < 0} (convex_halfSpace_re_lt 0).isPreconnected
    (fun _ hw => ne_of_lt hw)
  rcases hp with hp | hp <;> rcases hn with hn | hn
  · obtain ⟨w, hw⟩ := F.surjective 1
    have hne : w.re ≠ 0 := by
      intro he
      have hh := (haxis w).mpr he
      rw [hw] at hh
      norm_num at hh
    rcases lt_or_gt_of_ne hne with hwneg | hwpos
    · have hh := hn w hwneg
      rw [hw] at hh
      norm_num at hh
    · have hh := hp w hwpos
      rw [hw] at hh
      norm_num at hh
  · apply False.elim
    apply not_axis_side_flip_of_positiveLocalWinding F hF0 hF _ hclock
    intro w hw
    rcases lt_or_gt_of_ne hw with hwneg | hwpos
    · exact mul_neg_of_pos_of_neg (hn w hwneg) hwneg
    · exact mul_neg_of_neg_of_pos (hp w hwpos) hwpos
  · by_cases hz : z.re = 0
    · have hfz := (haxis z).mpr hz
      simp [hfz, hz]
    · rcases lt_or_gt_of_ne hz with hzneg | hzpos
      · have hfz := hn z hzneg
        exact ⟨iff_of_true hfz hzneg, iff_of_false (not_lt.mpr hfz.le) (not_lt.mpr hzneg.le)⟩
      · have hfz := hp z hzpos
        exact ⟨iff_of_false (not_lt.mpr hfz.le) (not_lt.mpr hzpos.le), iff_of_true hfz hzpos⟩
  · obtain ⟨w, hw⟩ := F.surjective (-1)
    have hne : w.re ≠ 0 := by
      intro he
      have hh := (haxis w).mpr he
      rw [hw] at hh
      norm_num at hh
    rcases lt_or_gt_of_ne hne with hwneg | hwpos
    · have hh := hn w hwneg
      rw [hw] at hh
      norm_num at hh
    · have hh := hp w hwpos
      rw [hw] at hh
      norm_num at hh


end LowDimensionalTopology.Geometry.Auxiliary.Analysis
