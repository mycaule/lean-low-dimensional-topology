/-
Copyright (c) 2026 Wu Xiaobin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The fractional-part chart argument is adapted from Li-Zhong-QC-formalization,
commit 1c0d5473c020b66ed5106331a38a61536760b9b2,
LiZhongQC/Lemmas/StdGenChordLoops.lean. The chart and the four original
midpoint paths here are the native polygon-quotient constructions.
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalHandleChordSimplicity
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalHandleCenterChart

/-!
# The four radial germs of the prescribed handle chords

The actual center chart identifies both original periodic chords with their
literal radial segments. Their four directions occur in the original boundary
order, and chart membership retains the full integer period.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Topology

namespace LowDimensionalTopology.Geometry.Surfaces.HandleChord
open HandlePresentation

private theorem periodic_chord_chart {g : ℕ}
    (e : OpenPartialHomeomorph (PolygonQuotient g) ℂ)
    (he : ∀ z : HandleSeparation.Disc, ‖(z : ℂ)‖ < 1 →
      projection g z ∈ e.source ∧ e (projection g z) = (z : ℂ))
    (hsrc : ∀ q ∈ e.source, ∃ z : HandleSeparation.Disc,
      ‖(z : ℂ)‖ < 1 ∧ q = projection g z)
    (L : Path (center g) (center g)) (u v : ℝ)
    (hL : ∀ t, L t = projection g (chordPoint g u v t)) :
    (∀ t : ℝ, periodicLoop L t ∈ e.source ↔ ∃ n : ℤ, |t - n| < 1 / 2) ∧
      (∀ t : ℝ, 0 < t → t < 1 / 2 →
        e (periodicLoop L t) = ((t / (1 / 2) : ℝ) : ℂ) * (boundaryPoint g u : ℂ)) ∧
      (∀ t : ℝ, -(1 / 2) < t → t < 0 →
        e (periodicLoop L t) = ((-t / (1 / 2) : ℝ) : ℂ) * (boundaryPoint g v : ℂ)) ∧
      periodicLoop L 0 ∈ e.source ∧ e (periodicLoop L 0) = 0 := by
  have hmem (t : ℝ) : periodicLoop L t ∈ e.source ↔
      (if Int.fract t ≤ 1 / 2 then 2 * Int.fract t else 2 * (1 - Int.fract t)) < 1 := by
    rw [periodicLoop_fract, hL, center_chart_source_iff e he hsrc, chordPoint_norm]
  have hzero : periodicLoop L 0 = projection g (chordPoint g u v 0) := by
    rw [show (0 : ℝ) = ((0 : unitInterval) : ℝ) from rfl, periodicLoop_apply, hL]
  have hnormzero : ‖(chordPoint g u v 0 : ℂ)‖ < 1 := by
    norm_num [chordPoint_norm]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [hmem]
    have hu0 := Int.fract_nonneg t
    have hu1 := Int.fract_lt_one t
    have hfl := Int.self_sub_floor t
    constructor
    · intro ht
      by_cases hu : Int.fract t ≤ 1 / 2
      · rw [ite_eq_left hu] at ht
        refine ⟨⌊t⌋, abs_lt.mpr ⟨?_, ?_⟩⟩ <;> linarith
      · rw [ite_eq_right hu] at ht
        refine ⟨⌊t⌋ + 1, ?_⟩
        rw [abs_lt]
        push_cast
        constructor <;> linarith
    · rintro ⟨n, hn⟩
      rw [abs_lt] at hn
      have hnf : ⌊t⌋ ≤ n := by
        by_contra h
        have hlt : (n : ℝ) + 1 ≤ ⌊t⌋ := by
          exact_mod_cast (by omega : n + 1 ≤ ⌊t⌋)
        linarith [Int.floor_le t]
      have hfn : n ≤ ⌊t⌋ + 1 := by
        by_contra h
        have hlt : (⌊t⌋ : ℝ) + 2 ≤ n := by
          exact_mod_cast (by omega : ⌊t⌋ + 2 ≤ n)
        linarith [Int.lt_floor_add_one t]
      have hcases : n = ⌊t⌋ ∨ n = ⌊t⌋ + 1 := by omega
      rcases hcases with rfl | rfl
      · rw [ite_eq_left (by linarith : Int.fract t ≤ 1 / 2)]
        linarith
      · push_cast at hn
        rw [ite_eq_right (by linarith : ¬Int.fract t ≤ 1 / 2)]
        linarith
  · intro t ht0 ht1
    have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨ht0.le, by linarith⟩
    rw [periodicLoop_fract, hL]
    have hsmall : Int.fract t ≤ 1 / 2 := by linarith
    have hbound : 2 * Int.fract t < 1 := by linarith
    have hn : ‖(chordPoint g u v
        ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ : ℂ)‖ < 1 := by
      simpa only [chordPoint_norm, ite_eq_left hsmall] using hbound
    rw [(he _ hn).2, chordPoint_left g u v _ hsmall]
    change ((2 * Int.fract t : ℝ) : ℂ) * (boundaryPoint g u : ℂ) = _
    rw [hfr]
    push_cast
    ring
  · intro t ht0 ht1
    have hfr : Int.fract t = 1 + t := by
      apply Int.fract_eq_iff.mpr
      refine ⟨by linarith, by linarith, -1, ?_⟩
      push_cast
      ring
    rw [periodicLoop_fract, hL]
    have hlarge : 1 / 2 < Int.fract t := by linarith
    have hbound : 2 * (1 - Int.fract t) < 1 := by linarith
    have hn : ‖(chordPoint g u v
        ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ : ℂ)‖ < 1 := by
      simpa only [chordPoint_norm, ite_eq_right (not_le.mpr hlarge)] using hbound
    rw [(he _ hn).2, chordPoint_right g u v _ hlarge]
    change ((2 * (1 - Int.fract t) : ℝ) : ℂ) * (boundaryPoint g v : ℂ) = _
    rw [hfr]
    push_cast
    ring
  · rw [hzero]
    exact (he _ hnormzero).1
  · rw [hzero, (he _ hnormzero).2, chordPoint_left g u v 0 (by norm_num)]
    norm_num

/-- The angular coordinate of an original boundary clock position. -/
def chordAngle (g : ℕ) (u : ℝ) : ℝ := 2 * Real.pi * (u / (4 * (g : ℝ)))

theorem boundaryPoint_eq_exp (g : ℕ) (u : ℝ) :
    (boundaryPoint g u : ℂ) = Complex.exp ((chordAngle g u : ℂ) * Complex.I) := rfl

/-- The four actual midpoint directions alternate in their original boundary order. -/
theorem chord_angles_ordered {g : ℕ} (i : Fin g) :
    chordAngle g (4 * (i.val : ℝ) + 1 / 2) < chordAngle g (4 * (i.val : ℝ) + 3 / 2) ∧
      chordAngle g (4 * (i.val : ℝ) + 3 / 2) < chordAngle g (4 * (i.val : ℝ) + 5 / 2) ∧
      chordAngle g (4 * (i.val : ℝ) + 5 / 2) < chordAngle g (4 * (i.val : ℝ) + 7 / 2) ∧
      chordAngle g (4 * (i.val : ℝ) + 7 / 2) <
        chordAngle g (4 * (i.val : ℝ) + 1 / 2) + 2 * Real.pi := by
  have hg : (1 : ℝ) ≤ g := by exact_mod_cast (by have := i.isLt; omega : 1 ≤ g)
  have hg4 : 0 < 4 * (g : ℝ) := by linarith
  have hpi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hmono {u v : ℝ} (h : u < v) : chordAngle g u < chordAngle g v :=
    mul_lt_mul_of_pos_left (div_lt_div_of_pos_right h hg4) hpi
  refine ⟨hmono (by linarith), hmono (by linarith), hmono (by linarith), ?_⟩
  have hratio : (4 * (i.val : ℝ) + 7 / 2) / (4 * (g : ℝ)) <
      (4 * (i.val : ℝ) + 1 / 2) / (4 * (g : ℝ)) + 1 := by
    calc
      _ < (4 * (i.val : ℝ) + 1 / 2 + 4 * (g : ℝ)) / (4 * (g : ℝ)) :=
        div_lt_div_of_pos_right (by linarith) hg4
      _ = _ := by field_simp
  unfold chordAngle
  calc
    _ < 2 * Real.pi * ((4 * (i.val : ℝ) + 1 / 2) / (4 * (g : ℝ)) + 1) :=
      mul_lt_mul_of_pos_left hratio hpi
    _ = _ := by ring

/-- The same native chart supplies the exact four radial germs and full-period
source condition for the two prescribed midpoint loops. -/
theorem exists_chord_chart_germs {g : ℕ} (i : Fin g) :
    ∃ e : OpenPartialHomeomorph (PolygonQuotient g) ℂ,
      e.target = ball (0 : ℂ) 1 ∧
      periodicLoop (aChord i) 0 ∈ e.source ∧ e (periodicLoop (aChord i) 0) = 0 ∧
      (∀ t : ℝ, periodicLoop (aChord i) t ∈ e.source ↔ ∃ n : ℤ, |t - n| < 1 / 2) ∧
      (∀ t : ℝ, 0 < t → t < 1 / 2 → e (periodicLoop (aChord i) t) =
        ((t / (1 / 2) : ℝ) : ℂ) *
          Complex.exp ((chordAngle g (4 * (i.val : ℝ) + 1 / 2) : ℂ) * Complex.I)) ∧
      (∀ t : ℝ, -(1 / 2) < t → t < 0 → e (periodicLoop (aChord i) t) =
        ((-t / (1 / 2) : ℝ) : ℂ) *
          Complex.exp ((chordAngle g (4 * (i.val : ℝ) + 5 / 2) : ℂ) * Complex.I)) ∧
      (∀ t : ℝ, 0 < t → t < 1 / 2 → e (periodicLoop (bChord i) t) =
        ((t / (1 / 2) : ℝ) : ℂ) *
          Complex.exp ((chordAngle g (4 * (i.val : ℝ) + 3 / 2) : ℂ) * Complex.I)) ∧
      (∀ t : ℝ, -(1 / 2) < t → t < 0 → e (periodicLoop (bChord i) t) =
        ((-t / (1 / 2) : ℝ) : ℂ) *
          Complex.exp ((chordAngle g (4 * (i.val : ℝ) + 7 / 2) : ℂ) * Complex.I)) := by
  obtain ⟨e, het, he, hsrc⟩ := exists_center_chart g
  obtain ⟨hae, hap, ham, ha0, hea0⟩ :=
    periodic_chord_chart e he hsrc (aChord i) _ _ (aChord_apply i)
  obtain ⟨_hbe, hbp, hbm, _hb0, _heb0⟩ :=
    periodic_chord_chart e he hsrc (bChord i) _ _ (bChord_apply i)
  refine ⟨e, het, ha0, hea0, hae, ?_, ?_, ?_, ?_⟩
  · simpa only [boundaryPoint_eq_exp] using hap
  · simpa only [boundaryPoint_eq_exp] using ham
  · simpa only [boundaryPoint_eq_exp] using hbp
  · simpa only [boundaryPoint_eq_exp] using hbm

end LowDimensionalTopology.Geometry.Surfaces.HandleChord
