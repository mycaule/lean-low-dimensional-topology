/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredProngStraightening

/-! Continuity through the zero of the common straightening coordinate. -/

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


namespace Family
variable (M : Family F G h m d)

theorem transform_zero (A : Sheet m) : M.transform A 0 = 0 :=
  Complex.ext (M.first A).zero (M.second A).zero

theorem continuous_transform (A : Sheet m) {w : ℂ} (hw : ‖w‖ < d) :
    ContinuousAt (M.transform A) w := by
  have hn : square d ∈ 𝓝 w := by
    refine mem_of_superset ((isOpen_lt continuous_norm continuous_const).mem_nhds hw) ?_
    intro z hz
    exact ⟨abs_le.mp ((abs_re_le_norm z).trans (le_of_lt hz)),
      abs_le.mp ((abs_im_le_norm z).trans (le_of_lt hz))⟩
  exact (continuousOn_pair _ _).continuousAt hn

theorem continuous_zero : ContinuousAt M.convert 0 := by
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  have hu : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ A : Sheet m, ∀ w ∈ A.domain d, A.map w = z →
      ‖A.map (M.transform A w)‖ < ε := by
    apply eventually_all.mpr
    intro A
    have hc := M.continuous_transform A (w := 0) (by simpa using M.pos)
    have hh : ∀ᶠ w in 𝓝 (0 : ℂ), ‖M.transform A w‖ ^ 2 < ε ^ (m + 2) :=
      (hc.norm.pow 2).eventually (gt_mem_nhds (by
        change ‖M.transform A 0‖ ^ 2 < ε ^ (m + 2)
        simp only [M.transform_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
        exact pow_pos hε _))
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hh
    filter_upwards [(disc_open m r).mem_nhds (zero_mem_disc m hr)] with z hz
    intro w hw he
    have hw' := disc_lift_norm hr hz (he.symm ▸ A.pow (A.sector_ne hw.2))
    apply lt_of_pow_lt_pow_left₀ (m + 2) hε.le
    rw [← norm_pow, A.pow (A.sector_ne (M.sector hw)), norm_pow]
    exact hsub (show w ∈ ball (0 : ℂ) r from by rwa [Metric.mem_ball, dist_zero_right])
  filter_upwards [hu, (disc_open m d).mem_nhds (zero_mem_disc m M.pos)] with z hz hZ
  rw [M.convert_zero, dist_zero_right]
  by_cases hz' : z = 0
  · simpa only [hz', M.convert_zero, norm_zero]
  obtain ⟨A, w, hw, rfl⟩ := exists_sheet M.pos hZ hz'
  rw [M.convert_sheet hw]
  exact hz A w hw rfl

theorem read_near {w : ℂ} (hw : w ∈ A.sector) (hwd : ‖w‖ < d) :
    ∀ᶠ z in 𝓝 (A.map w), A.chart.symm z ∈ A.domain d ∧ A.map (A.chart.symm z) = z := by
  have hmem : w ∈ A.chart.source := A.domain_source (mem_of_mem_nhds (A.domain_mem hw hwd))
  rw [← A.coe_chart]
  filter_upwards [(A.chart.tendsto_symm hmem) (A.domain_mem hw hwd),
    A.chart.open_target.mem_nhds (A.chart.map_source hmem)] with z hz hzt
  exact ⟨hz, A.chart.right_inv hzt⟩

theorem continuous_convert : ContinuousOn M.convert (disc m d) := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  by_cases h : z = 0
  · exact h ▸ M.continuous_zero
  obtain ⟨A, w, hw, hwd, rfl⟩ := exists_sector_sheet M.pos hz h
  have hm := mem_of_mem_nhds (A.domain_mem hw hwd)
  have hcx := (A.analytic _ (A.sector_slit (M.sector hm))).continuousAt.comp
    (M.continuous_transform A hwd)
  have hc : ContinuousAt (A.map ∘ M.transform A ∘ A.chart.symm) (A.map w) := by
    have ha := A.domain_source hm
    have hi : ContinuousAt A.chart.symm (A.map w) := by
      rw [← A.coe_chart]
      exact A.chart.symm.continuousAt (A.chart.map_source ha)
    have hw' : A.chart.symm (A.map w) = w := by rw [← A.coe_chart, A.chart.left_inv ha]
    exact (show ContinuousAt ((A.map ∘ M.transform A) ∘ A.chart.symm) (A.map w) from
      ContinuousAt.comp_of_eq hcx hi hw')
  apply hc.congr
  filter_upwards [read_near hw hwd] with y hy
  exact (M.convert_sheet hy.1).symm.trans (congrArg M.convert hy.2)

end Family

end LowDimensionalTopology.Geometry.Teichmuller.Measured
