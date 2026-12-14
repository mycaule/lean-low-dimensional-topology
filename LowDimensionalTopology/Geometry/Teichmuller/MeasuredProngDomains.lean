/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredProngNaturalCoordinates

/-! L-shaped sectors support two simultaneous slides to genuine transverse arcs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.Measured
open Surfaces Filter
open scoped ENNReal NNReal

open Metric


open Complex
namespace Sheet

variable {m : ℕ} (A : Sheet m) {d : ℝ}

def sector := {w : ℂ | 0 < A.k.re * w.re ∨ 0 < A.k.im * w.im}
def domain (d : ℝ) := square d ∩ A.sector

theorem open_sector : IsOpen A.sector := by
  exact (isOpen_lt continuous_const (continuous_const.mul continuous_re)).union
    (isOpen_lt continuous_const (continuous_const.mul continuous_im))

theorem sector_slit : A.sector ⊆ slit A.k := by
  intro z hz
  by_contra h
  change ¬ (0 < (z / A.k).re ∨ (z / A.k).im ≠ 0) at h
  push Not at h
  have he : z = ((z / A.k).re : ℂ) * A.k := by
    have hv : ((z / A.k).re : ℂ) = z / A.k := Complex.ext rfl h.2.symm
    rw [hv, div_mul_cancel₀ _ A.k_ne]
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero] at hr hi
  rcases hz with hz | hz
  · rw [hr, mul_left_comm, ← pow_two] at hz
    exact (mul_nonpos_of_nonpos_of_nonneg h.1 (sq_nonneg _)).not_gt hz
  · rw [hi, mul_left_comm, ← pow_two] at hz
    exact (mul_nonpos_of_nonpos_of_nonneg h.1 (sq_nonneg _)).not_gt hz

theorem sector_ne {w : ℂ} (hw : w ∈ A.sector) : w ≠ 0 := by
  intro h
  simp [sector, h] at hw

theorem domain_source : A.domain d ⊆ A.chart.source := by
  rw [A.source]
  exact inter_subset_right.trans A.sector_slit

theorem domain_mem {w : ℂ} (hw : w ∈ A.sector) (hd : ‖w‖ < d) : A.domain d ∈ 𝓝 w := by
  have h : square d ∈ 𝓝 w := by
    refine mem_of_superset ((isOpen_lt continuous_norm continuous_const).mem_nhds hd) ?_
    intro z hz
    exact ⟨abs_le.mp ((abs_re_le_norm z).trans (le_of_lt hz)),
      abs_le.mp ((abs_im_le_norm z).trans (le_of_lt hz))⟩
  exact inter_mem h (A.open_sector.mem_nhds hw)

theorem side (hd : 0 < d) {b : ℝ} (hb : b = 1 ∨ b = -1) :
    b * d ∈ Icc (-d) d ∧ 0 < b * (b * d) := by
  rcases hb with rfl | rfl <;> simp [hd, neg_le_self hd.le]

theorem slide_pos {x y b : ℝ} (hx : 0 < b * x) (hy : 0 < b * y)
    (t : unitInterval) : 0 < b * interpolation x y t := by
  have he : b * interpolation x y t = (1 - (t : ℝ)) * (b * x) + (t : ℝ) * (b * y) := by
    unfold interpolation
    ring
  rw [he]
  rcases t.property.1.eq_or_lt with h | h
  · simpa only [← h, sub_zero, one_mul, zero_mul, add_zero] using hx
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) hx.le) (mul_pos h hy)

theorem box (hd : 0 < d) : Box d (A.domain d) := by
  obtain ⟨hx, hx'⟩ := side hd A.real
  obtain ⟨hy, hy'⟩ := side hd A.imag
  constructor
  · refine ⟨_, fun x h => ⟨⟨h, hy⟩, Or.inr hy'⟩, fun _ hw => hw.1.1, ?_⟩
    intro w hw t
    exact ⟨⟨hw.1.1, interpolation_mem hw.1.2 hy t⟩,
      hw.2.imp id fun h => slide_pos h hy' t⟩
  · refine ⟨_, fun y h => ⟨⟨hx, h⟩, Or.inl hx'⟩, fun _ hw => hw.1.2, ?_⟩
    intro w hw t
    exact ⟨⟨interpolation_mem hw.1.1 hx t, hw.1.2⟩,
      hw.2.imp (fun h => slide_pos h hx' t) id⟩

end Sheet

end LowDimensionalTopology.Geometry.Teichmuller.Measured
