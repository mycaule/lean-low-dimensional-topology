/-
Copyright (c) 2026 Wu Xiaobin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The fractional-part chart argument is adapted from Li-Zhong-QC-formalization,
commit 1c0d5473c020b66ed5106331a38a61536760b9b2,
LiZhongQC/Lemmas/StdGenChordLoops.lean. The chart and the four original
midpoint paths here are the native polygon-quotient constructions.
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalHandleChordGerms
import all LowDimensionalTopology.Geometry.Teichmuller.CanonicalHandleChordGerms

/-! Retain the literal inverse of the actual native center chart along
with all four original radial germs and the full-period source condition.
This refinement connects the credited chord-chart construction to the
actual oriented polygon-cut plane map. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Topology

namespace LowDimensionalTopology.Geometry.Surfaces.HandleChord
open HandlePresentation

/-- The original native chart has its literal closed-disc-clamp inverse,
as well as the four actual germs and full-period source condition. -/
theorem exists_chord_chart_germs_with_inverse {g : ℕ} (i : Fin g) :
    ∃ e : OpenPartialHomeomorph (PolygonQuotient g) ℂ,
      e.target = ball (0 : ℂ) 1 ∧
      (∀ z ∈ ball (0 : ℂ) 1, e.symm z = projection g (HandleCW.closedDiscClamp z)) ∧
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
  refine ⟨e, het, ?_, ha0, hea0, hae, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hnorm : ‖(HandleCW.closedDiscClamp z).val‖ < 1 := by
      rw [HandleCW.closedDiscClamp_eq_of_norm_le hz'.le]
      exact hz'
    have hs := he (HandleCW.closedDiscClamp z) hnorm
    have hev : e (projection g (HandleCW.closedDiscClamp z)) = z :=
      hs.2.trans (HandleCW.closedDiscClamp_eq_of_norm_le hz'.le)
    exact (congrArg e.symm hev.symm).trans (e.left_inv hs.1)
  · simpa only [boundaryPoint_eq_exp] using hap
  · simpa only [boundaryPoint_eq_exp] using ham
  · simpa only [boundaryPoint_eq_exp] using hbp
  · simpa only [boundaryPoint_eq_exp] using hbm


end LowDimensionalTopology.Geometry.Surfaces.HandleChord
