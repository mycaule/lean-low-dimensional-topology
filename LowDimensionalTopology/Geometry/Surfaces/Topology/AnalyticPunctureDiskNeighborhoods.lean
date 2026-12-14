/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.FiniteSmoothDiskNeighborhoods

/-! Actual holomorphic coordinate disks around punctures. Keeping this
analytic property permits a genuine complex double of the compact truncation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Surfaces

/-- Both directions of the same disk coordinate are complex analytic. -/
def IsAnalyticDiskNeighborhood {X : Type} [TopologicalSpace X]
    (R : RiemannSurface X) (d : SmoothDiskNeighborhood R) : Prop :=
  letI := R.toRiemannAtlas.toChartedSpace
  ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω d.chart d.chart.source ∧
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω d.chart.symm d.chart.target

/-- Every specified neighborhood contains a genuine smooth coordinate disk
centered at the same original point, including its entire closed disk. -/
theorem RiemannSurface.exists_analyticDiskNeighborhood_subset
    {X : Type} [TopologicalSpace X] (R : RiemannSurface X)
    (p : X) (W : Set X) (hW : W ∈ 𝓝 p) :
    ∃ d : SmoothDiskNeighborhood R, d.chart 0 = p ∧ d.closedDisk ⊆ W ∧
      IsAnalyticDiskNeighborhood R d := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealSmoothManifold
  let := R.toRiemannAtlas.isManifold
  let e := chartAt ℂ p
  have hp : p ∈ e.source := mem_chart_source ℂ p
  have htarget : e p ∈ e.target := e.map_source hp
  have hnear : e.target ∩ e.symm ⁻¹' W ∈ 𝓝 (e p) := by
    apply inter_mem (e.open_target.mem_nhds htarget)
    apply (e.continuousAt_symm htarget).preimage_mem_nhds
    rwa [e.left_inv hp]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let a : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ (r : ℂ) hrC).trans (Homeomorph.addLeft (e p))
  have ha (z : ℂ) : a z = e p + (r : ℂ) * z := rfl
  have has (z : ℂ) : a.symm z = (r : ℂ)⁻¹ * (z - e p) := by
    change (r : ℂ)⁻¹ * (-e p + z) = _
    congr 1
    ring
  have haSmooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ a := by
    rw [contMDiff_iff_contDiff]
    change ContDiff ℝ ∞ (fun z : ℂ => e p + (r : ℂ) * z)
    fun_prop
  have haInvSmooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ a.symm := by
    rw [contMDiff_iff_contDiff]
    rw [show (a.symm : ℂ → ℂ) = (fun z => (r : ℂ)⁻¹ * (z - e p)) from funext has]
    fun_prop
  have haAnalytic : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω a := by
    rw [contMDiff_iff_contDiff]
    change ContDiff ℂ ω (fun z : ℂ => e p + (r : ℂ) * z)
    fun_prop
  have haInvAnalytic : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω a.symm := by
    rw [contMDiff_iff_contDiff]
    rw [show (a.symm : ℂ → ℂ) = (fun z => (r : ℂ)⁻¹ * (z - e p)) from funext has]
    fun_prop
  let χ := a.toOpenPartialHomeomorph.trans e.symm
  have hsmall {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
      a z ∈ e.target ∩ e.symm ⁻¹' W := by
    apply hball
    rw [Metric.mem_ball, ha, dist_eq_norm, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hr.le]
    calc
      r * ‖z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hr.le
      _ = r := mul_one _
      _ < ε := half_lt_self hε
  have hχsource : closedBall (0 : ℂ) 1 ⊆ χ.source := by
    intro z hz
    exact ⟨mem_univ _, (hsmall hz).1⟩
  let d : SmoothDiskNeighborhood R :=
    { chart := χ
      closedBall_subset_source := hχsource
      contMDiffOn_forward := by
        change ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (e.symm ∘ a) (univ ∩ a ⁻¹' e.target)
        exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := p)).comp'
          haSmooth.contMDiffOn
      contMDiffOn_inverse := by
        change ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (a.symm ∘ e) (e.source ∩ e ⁻¹' univ)
        exact haInvSmooth.comp_contMDiffOn
          ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := p)).mono inter_subset_left) }
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · change e.symm (a 0) = p
    rw [ha, mul_zero, add_zero, e.left_inv hp]
  · rintro x ⟨z, hz, rfl⟩
    exact (hsmall hz).2

  · change ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (e.symm ∘ a) (univ ∩ a ⁻¹' e.target)
    exact (contMDiffOn_chart_symm (I := 𝓘(ℂ)) (n := ω) (x := p)).comp'
      haAnalytic.contMDiffOn
  · change ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (a.symm ∘ e) (e.source ∩ e ⁻¹' univ)
    exact haInvAnalytic.comp_contMDiffOn
      ((contMDiffOn_chart (I := 𝓘(ℂ)) (n := ω) (x := p)).mono inter_subset_left)

/-- The analytic disk has analytic transitions into every original atlas chart. -/
theorem IsAnalyticDiskNeighborhood.transition_analytic
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {d : SmoothDiskNeighborhood R} (hd : IsAnalyticDiskNeighborhood R d)
    (c : OpenPartialHomeomorph X ℂ) (hc : c ∈ R.charts) :
    AnalyticOnNhd ℂ (d.chart.trans c) (d.chart.trans c).source := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  have hcm : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω c c.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hcomp : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (d.chart.trans c) (d.chart.trans c).source :=
    hcm.comp (hd.1.mono inter_subset_left) (fun z hz => hz.2)
  intro z hz
  exact (hcomp.contDiffOn.contDiffAt ((d.chart.trans c).open_source.mem_nhds hz)).analyticAt

end LowDimensionalTopology.Geometry.Surfaces
