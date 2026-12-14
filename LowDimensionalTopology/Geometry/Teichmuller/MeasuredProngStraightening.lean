/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredProngProfileGluing

/-! Straightening on a full neighborhood of a prong, with the isolated zero retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.Measured
open Surfaces Filter
open scoped ENNReal NNReal

open Metric

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {F : SingularMeasuredFoliation R}


open Complex
variable {m : ℕ} {A B : Sheet m} {d : ℝ} {h : OpenPartialHomeomorph X ℂ}
    {G : SingularMeasuredFoliation R}


theorem exists_fit (m : ℕ) (h : OpenPartialHomeomorph X ℂ) (hz : (0 : ℂ) ∈ h.target) :
    ∃ d : ℝ, 0 < d ∧ Sheet.Fits (m := m) h d := by
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (h.open_target.mem_nhds hz)
  let d := Real.sqrt (r ^ (m + 2)) / 3
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d, hd, ?_⟩
  intro z w hw he
  have h₁ : ‖z‖ ^ (m+2) = ‖w‖ ^ 2 := by rw [← norm_pow, he, norm_pow]
  have h₂ : ‖w‖ ≤ 2 * d := by
    linarith [norm_le_abs_re_add_abs_im w, abs_le.mpr hw.1, abs_le.mpr hw.2]
  have h₃ : (2 * d) ^ 2 < r ^ (m + 2) := by
    unfold d
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ r ^ (m + 2)), pow_pos hr (m + 2)]
  apply hs
  rw [Metric.mem_ball, dist_zero_right]
  exact lt_of_pow_lt_pow_left₀ _ hr.le (h₁.trans_lt
    ((pow_le_pow_left₀ (norm_nonneg _) h₂ 2).trans_lt h₃))

def disc (m : ℕ) (d : ℝ) := {z : ℂ | ‖z‖ ^ (m+2) < d ^ 2}

theorem disc_open (m : ℕ) (d : ℝ) : IsOpen (disc m d) :=
  isOpen_lt (continuous_norm.pow _) continuous_const

theorem zero_mem_disc (m : ℕ) (hd : 0 < d) : 0 ∈ disc m d := by
  simpa only [disc, mem_ofPred_eq, norm_zero, zero_pow (by omega : m+2 ≠ 0)] using pow_pos hd 2

theorem disc_lift_norm {z w : ℂ} (hd : 0 < d) (hz : z ∈ disc m d)
    (he : z ^ (m+2) = w ^ 2) : ‖w‖ < d := by
  apply lt_of_pow_lt_pow_left₀ 2 hd.le
  rw [← norm_pow, ← he, norm_pow]
  exact hz

theorem exists_sector_sheet {z : ℂ} (hd : 0 < d) (hz : z ∈ disc m d) (hz' : z ≠ 0) :
    ∃ (A : Sheet m) (w : ℂ), w ∈ A.sector ∧ ‖w‖ < d ∧ A.map w = z := by
  let w := (z ^ (m+2)) ^ ((2 : ℂ)⁻¹)
  have he : z ^ (m+2) = w ^ 2 := by
    simpa only [Nat.cast_ofNat, w] using
      (Complex.cpow_nat_inv_pow (z ^ (m+2)) (by decide : (2 : ℕ) ≠ 0)).symm
  have hw : w ≠ 0 := fun e => pow_ne_zero _ hz' (by rw [he, e]; simp)
  let k := Complex.mk (if 0 < w.re then 1 else -1) (if 0 < w.im then 1 else -1)
  have hr : k.re = 1 ∨ k.re = -1 := by simp only [k]; split <;> simp
  have hi : k.im = 1 ∨ k.im = -1 := by simp only [k]; split <;> simp
  obtain ⟨A, hk, ha⟩ := Sheet.exists_at m hw he hr hi
  refine ⟨A, w, ?_, disc_lift_norm hd hz he, ha⟩
  unfold Sheet.sector
  rw [hk]
  have hp (t : ℝ) (ht : t ≠ 0) : 0 < (if 0 < t then 1 else -1) * t := by
    rcases lt_or_gt_of_ne ht with h | h <;> split <;> linarith
  by_cases h : w.re = 0
  · exact Or.inr (hp w.im (fun he => hw (Complex.ext h he)))
  · exact Or.inl (hp w.re h)

theorem exists_sheet {z : ℂ} (hd : 0 < d) (hz : z ∈ disc m d) (hz' : z ≠ 0) :
    ∃ (A : Sheet m) (w : ℂ), w ∈ A.domain d ∧ A.map w = z := by
  obtain ⟨A, w, hw, hlt, he⟩ := exists_sector_sheet hd hz hz'
  exact ⟨A, w, mem_of_mem_nhds (A.domain_mem hw hlt), he⟩

namespace Family

variable (M : Family F G h m d)

def convert (z : ℂ) : ℂ := by
  classical
  exact if hs : ∃ t : Sheet m × ℂ, t.2 ∈ t.1.domain d ∧ t.1.map t.2 = z then
    hs.choose.1.map (M.transform hs.choose.1 hs.choose.2) else 0

theorem convert_zero : M.convert 0 = 0 := by
  unfold convert
  rw [dite_eq_right]
  rintro ⟨t, _, he⟩
  exact t.1.map_ne _ he

theorem convert_sheet {w : ℂ} (hw : w ∈ A.domain d) :
    M.convert (A.map w) = A.map (M.transform A w) := by
  have hs : ∃ t : Sheet m × ℂ, t.2 ∈ t.1.domain d ∧ t.1.map t.2 = A.map w :=
    ⟨⟨A, w⟩, hw, rfl⟩
  rw [convert, dite_eq_left hs]
  exact M.glue hs.choose_spec.1 hw hs.choose_spec.2

theorem inj : InjOn M.convert (disc m d) := by
  intro z hz y hy he
  by_cases h₁ : z = 0
  · by_contra hne
    obtain ⟨B, v, hv, rfl⟩ := exists_sheet M.pos hy (h₁ ▸ Ne.symm hne)
    rw [h₁, M.convert_zero, M.convert_sheet hv] at he
    exact B.map_ne _ he.symm
  obtain ⟨A, w, hw, rfl⟩ := exists_sheet M.pos hz h₁
  rw [M.convert_sheet hw] at he
  have h₂ : y ≠ 0 := fun h' => A.map_ne _ (he.trans (h' ▸ M.convert_zero))
  obtain ⟨B, v, hv, rfl⟩ := exists_sheet M.pos hy h₂
  rw [M.convert_sheet hv] at he
  exact M.separate hw hv he

end Family

end LowDimensionalTopology.Geometry.Teichmuller.Measured
