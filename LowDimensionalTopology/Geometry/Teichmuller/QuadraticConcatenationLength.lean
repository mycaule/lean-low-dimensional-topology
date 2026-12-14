module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticLocalMinimumSubdivision

/-! Exact interval lengths for concatenations in the original path clock. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A positive affine change of the actual parameter preserves the length
on the corresponding original intervals. -/
theorem quadratic_lengthOn_pos_affine (q : X → ℂ → ℂ)
    {a b c d : X} (α : Path a b) (β : Path c d)
    {l m s t : ℝ} (hl : 0 < l) (hst : s ≤ t)
    (he : ∀ u ∈ Icc s t, β.extend u = α.extend (l * u + m)) :
    phiLengthOn q β s t = phiLengthOn q α (l * s + m) (l * t + m) := by
  apply le_antisymm (s25i_transport α β hl hst he)
  have hinv (u : ℝ) (hu : u ∈ Icc (l * s + m) (l * t + m)) :
      α.extend u = β.extend (1 / l * u + -m / l) := by
    have hv' : 1 / l * u + -m / l ∈ Icc s t := by
      have heq : 1 / l * u + -m / l = (u - m) / l := by ring
      rw [heq]
      exact ⟨(le_div_iff₀ hl).mpr (by linarith [hu.1]),
        (div_le_iff₀ hl).mpr (by linarith [hu.2])⟩
    have hh := he _ hv'
    have hcancel : l * (1 / l * u + -m / l) + m = u := by field_simp; ring
    simpa only [hcancel] using hh.symm
  have h := s25i_transport (q := q) β α (l := 1 / l) (m := -m / l)
    (one_div_pos.mpr hl) (by nlinarith) hinv
  have hs : 1 / l * (l * s + m) + -m / l = s := by field_simp; ring
  have ht : 1 / l * (l * t + m) + -m / l = t := by field_simp; ring
  simpa only [hs, ht] using h

theorem quadratic_lengthOn_trans_left (q : X → ℂ → ℂ) {a b c : X}
    (α : Path a b) (β : Path b c) {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 1 / 2) :
    phiLengthOn q (α.trans β) s t = phiLengthOn q α (2 * s) (2 * t) := by
  simpa only [add_zero] using quadratic_lengthOn_pos_affine q α (α.trans β)
    (l := 2) (m := 0) (by norm_num) hst
    (fun u hu => by simpa only [add_zero] using Path.extend_trans_of_le_half α β (hu.2.trans ht))

theorem quadratic_lengthOn_trans_right (q : X → ℂ → ℂ) {a b c : X}
    (α : Path a b) (β : Path b c) {s t : ℝ} (hst : s ≤ t) (hs : 1 / 2 ≤ s) :
    phiLengthOn q (α.trans β) s t = phiLengthOn q β (2 * s - 1) (2 * t - 1) := by
  simpa only [sub_eq_add_neg] using quadratic_lengthOn_pos_affine q β (α.trans β)
    (l := 2) (m := -1) (by norm_num) hst
    (fun u hu => by simpa only [sub_eq_add_neg] using
      Path.extend_trans_of_half_le α β (hs.trans hu.1))

theorem quadratic_lengthOn_trans_cross (q : X → ℂ → ℂ) {a b c : X}
    (α : Path a b) (β : Path b c) {s t : ℝ} (hs : s ≤ 1 / 2) (ht : 1 / 2 ≤ t) :
    phiLengthOn q (α.trans β) s t =
      phiLengthOn q α (2 * s) 1 + phiLengthOn q β 0 (2 * t - 1) := by
  rw [le_antisymm (s25i_split_le (α.trans β) hs ht)
    (s25i_split_ge (α.trans β) hs ht),
    quadratic_lengthOn_trans_left q α β hs le_rfl,
    quadratic_lengthOn_trans_right q α β ht le_rfl]
  norm_num

theorem quadratic_lengthPath_trans (q : X → ℂ → ℂ) {a b c : X}
    (α : Path a b) (β : Path b c) :
    phiLengthPath q (α.trans β) = phiLengthPath q α + phiLengthPath q β := by
  simpa only [phiLengthPath, mul_zero, mul_one, show (2 : ℝ) - 1 = 1 by norm_num] using
    quadratic_lengthOn_trans_cross q α β (s := 0) (t := 1) (by norm_num) (by norm_num)

theorem quadratic_lengthOn_self (q : X → ℂ → ℂ) {a b : X}
    (γ : Path a b) (s : ℝ) : phiLengthOn q γ s s = 0 := by
  apply le_antisymm _ zero_le
  unfold phiLengthOn
  refine iInf_le_of_le 0 (iInf_le_of_le (fun _ => s)
    (iInf_le_of_le Fin.elim0 (iInf_le_of_le ?_ ?_)))
  · exact ⟨rfl, rfl, monotone_const, fun i => Fin.elim0 i⟩
  · simp

end LowDimensionalTopology.Geometry.Teichmuller
