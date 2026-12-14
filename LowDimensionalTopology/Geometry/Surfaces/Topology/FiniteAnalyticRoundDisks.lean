/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.AnalyticPunctureDiskNeighborhoods
public import LowDimensionalTopology.Geometry.Surfaces.RoundCoreFromDisks
public import LowDimensionalTopology.Geometry.Surfaces.Topology.FiniteRetainedRadialDeformation

/-! Actual disjoint analytic round charts around any specified finite puncture set. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Surfaces

namespace SmoothDiskNeighborhood
variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (d : SmoothDiskNeighborhood R)

/-- Reserve a factor two of the original coordinate disk for the retained collar. -/
def halfChart : OpenPartialHomeomorph ℂ X :=
  (Homeomorph.mulLeft₀ (1 / 2 : ℂ) (by norm_num)).toOpenPartialHomeomorph.trans
    (d.chart.restrOpen (ball (0 : ℂ) 1) isOpen_ball)

theorem halfChart_apply (z : ℂ) : d.halfChart z = d.chart ((1 / 2 : ℂ) * z) := rfl

private theorem norm_half (z : ℂ) : ‖(1 / 2 : ℂ) * z‖ = ‖z‖ / 2 := by
  rw [norm_mul]
  norm_num
  ring

theorem halfChart_source : d.halfChart.source = ball (0 : ℂ) 2 := by
  ext z
  change (z ∈ (univ : Set ℂ) ∧ ((1 / 2 : ℂ) * z ∈ d.chart.source ∧
    (1 / 2 : ℂ) * z ∈ ball (0 : ℂ) 1)) ↔ z ∈ ball (0 : ℂ) 2
  constructor
  · rintro ⟨_, _, hz⟩
    rw [mem_ball_zero_iff, norm_half] at hz
    exact mem_ball_zero_iff.mpr (by linarith)
  · intro hz
    have hnorm : ‖(1 / 2 : ℂ) * z‖ < 1 := by
      rw [norm_half]
      have := mem_ball_zero_iff.mp hz
      linarith
    have hb := mem_ball_zero_iff.mpr hnorm
    exact ⟨mem_univ _, d.closedBall_subset_source (ball_subset_closedBall hb), hb⟩

theorem halfChart_target_subset : d.halfChart.target ⊆ d.closedDisk := by
  intro x hx
  let z := d.halfChart.symm x
  have hz := d.halfChart.map_target hx
  have hn : (1 / 2 : ℂ) * z ∈ ball (0 : ℂ) 1 := hz.2.2
  exact ⟨_, ball_subset_closedBall hn, d.halfChart.right_inv hx⟩

theorem halfChart_analytic (hd : IsAnalyticDiskNeighborhood R d)
    (c : OpenPartialHomeomorph X ℂ) (hc : c ∈ R.charts) :
    AnalyticOnNhd ℂ (d.halfChart.trans c) (d.halfChart.trans c).source := by
  intro z hz
  have ha := hd.transition_analytic c hc ((1 / 2 : ℂ) * z) ⟨hz.1.2.1, hz.2⟩
  exact ha.comp (f := fun w : ℂ => (1 / 2 : ℂ) * w)
    (analyticAt_const.mul analyticAt_id)

theorem halfChart_openImage :
    d.halfChart '' ball (0 : ℂ) 1 = d.chart '' ball (0 : ℂ) (1 / 2) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(1 / 2 : ℂ) * z, ?_, rfl⟩
    rw [mem_ball_zero_iff, norm_half]
    have := mem_ball_zero_iff.mp hz
    linarith
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(2 : ℂ) * z, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul]
      norm_num
      have := mem_ball_zero_iff.mp hz
      linarith
    · rw [halfChart_apply]
      congr 1
      ring

/-- The half-sized disk remains an actual smooth coordinate disk. -/
def halfDisk : SmoothDiskNeighborhood R where
  chart := d.halfChart
  closedBall_subset_source := by
    rw [d.halfChart_source]
    intro z hz
    exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt (by norm_num))
  contMDiffOn_forward := by
    let := R.toRiemannAtlas.toChartedSpace
    have hlin : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => (1 / 2 : ℂ) * z) := by
      rw [contMDiff_iff_contDiff]
      fun_prop
    exact d.contMDiffOn_forward.comp hlin.contMDiffOn (fun z hz => hz.2.1)
  contMDiffOn_inverse := by
    let := R.toRiemannAtlas.toChartedSpace
    have hlin : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => (1 / 2 : ℂ)⁻¹ * z) := by
      rw [contMDiff_iff_contDiff]
      fun_prop
    apply hlin.comp_contMDiffOn (d.contMDiffOn_inverse.mono ?_)
    intro x hx
    obtain ⟨z, hz, rfl⟩ := d.halfChart_target_subset hx
    exact d.chart.map_source (d.closedBall_subset_source hz)

end SmoothDiskNeighborhood

/-- The same original finite points admit disjoint full analytic round charts. -/
theorem ClosedRiemannSurface.exists_roundDiskFamily
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) (P : Finset X) :
    ∃ D : RoundDiskFamily R (Fintype.card P),
      ∃ e : Fin (Fintype.card P) ≃ P, ∀ i, D.chart i 0 = (e i).val := by
  let := R.t2Space
  obtain ⟨W, hW, hdis⟩ := P.finite_toSet.t2_separation
  have hex (p : P) := R.toRiemannSurface.exists_analyticDiskNeighborhood_subset p.val (W p.val)
    ((hW p.val).2.mem_nhds (hW p.val).1)
  choose d hcenter hsub ha using hex
  let e : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  let D : RoundDiskFamily R (Fintype.card P) :=
    { chart i := (d (e i)).halfChart
      source i := (d (e i)).halfChart_source
      disjoint := by
        intro i j hij
        exact (hdis (e i).property (e j).property
          (fun h => hij (e.injective (Subtype.ext h)))).mono
            ((d (e i)).halfChart_target_subset.trans (hsub (e i)))
            ((d (e j)).halfChart_target_subset.trans (hsub (e j)))
      analytic i c hc := (d (e i)).halfChart_analytic (ha (e i)) c hc }
  refine ⟨D, e, fun i => ?_⟩
  change (d (e i)).chart ((1 / 2 : ℂ) * 0) = (e i).val
  simpa only [mul_zero] using hcenter (e i)

/-- The actual analytic puncture disks, before reserving the collar margin. -/
theorem ClosedRiemannSurface.exists_analyticRetainedBoundaryData
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) (P : Finset X) :
    ∃ D : FiniteRetainedBoundaryData R, D.punctures = ∅ ∧ D.centerPunctures = P ∧
      ∀ i, IsAnalyticDiskNeighborhood R.toRiemannSurface (D.disks i) := by
  classical
  let := R.t2Space
  obtain ⟨W, hW, hdis⟩ := P.finite_toSet.t2_separation
  have hex (p : P) := R.toRiemannSurface.exists_analyticDiskNeighborhood_subset p.val (W p.val)
    ((hW p.val).2.mem_nhds (hW p.val).1)
  choose d hcenter hsub ha using hex
  let e : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  let D : FiniteRetainedBoundaryData R :=
    { punctures := ∅
      circleCount := Fintype.card P
      disks i := d (e i)
      disjoint_closures := by
        intro i j hij
        rw [← SmoothDiskNeighborhood.closedDisk_eq_closure_openDisk R,
          ← SmoothDiskNeighborhood.closedDisk_eq_closure_openDisk R]
        exact (hdis (e i).property (e j).property
          (fun h => hij (e.injective (Subtype.ext h)))).mono (hsub (e i)) (hsub (e j))
      punctures_disjoint_closures := by intro i; simp }
  refine ⟨D, rfl, ?_, fun i => ha (e i)⟩
  ext x
  change x ∈ (∅ : Finset X) ∪ Finset.univ.image (fun i => (d (e i)).center) ↔ x ∈ P
  simp only [Finset.empty_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    have hc : (d (e i)).center = (e i).val := hcenter (e i)
    exact hi ▸ (hc.symm ▸ (e i).property)
  · intro hx
    obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    exact ⟨i, by change (d (e i)).chart 0 = x; rw [hcenter, hi]⟩

/-- Reserve the same factor-two collar around every actual retained disk. -/
def FiniteRetainedBoundaryData.roundFamily
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    (D : FiniteRetainedBoundaryData R)
    (hA : ∀ i, IsAnalyticDiskNeighborhood R.toRiemannSurface (D.disks i)) :
    RoundDiskFamily R D.circleCount where
  chart i := (D.disks i).halfChart
  source i := (D.disks i).halfChart_source
  disjoint := by
    intro i j hij
    have hd : Disjoint (D.disks i).closedDisk (D.disks j).closedDisk := by
      simpa only [SmoothDiskNeighborhood.closedDisk_eq_closure_openDisk R] using D.disjoint_closures hij
    exact hd.mono (D.disks i).halfChart_target_subset (D.disks j).halfChart_target_subset
  analytic i c hc := (D.disks i).halfChart_analytic (hA i) c hc

end LowDimensionalTopology.Geometry.Surfaces
