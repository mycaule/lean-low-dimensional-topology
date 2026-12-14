module

public import LowDimensionalTopology.Geometry.Teichmuller.AxisTeichmullerComposition

/-! Local natural-coordinate directions determine global quadratic differentials. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC
universe u v
variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- Regularity is open for an actual holomorphic quadratic differential. -/
theorem holQuadDiff_eventually_regular {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {p : X} (hp : IsRegularPoint q p) : ∀ᶠ x in 𝓝 p, IsRegularPoint q x := by
  have hhol : IsDiffFamily 2 0 q ∧ ∀ x : X, DifferentiableOn ℂ (q x) (chartAt ℂ x).target := hq
  have hqc : ContinuousAt (q p) (chartAt ℂ p p) :=
    ((hhol.2 p).differentiableAt ((chartAt ℂ p).open_target.mem_nhds
      ((chartAt ℂ p).map_source (mem_chart_source ℂ p)))).continuousAt
  have hchart := ((chartAt ℂ p).continuousAt (mem_chart_source ℂ p)).tendsto
  filter_upwards [hchart.eventually (hqc.eventually_ne hp),
    (chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p)] with x hx hs
  have hr := (s26d_a_isRegularPoint_iff hq p ((chartAt ℂ p).map_source hs)).mpr hx
  simpa only [(chartAt ℂ p).left_inv hs] using hr

/-- A germ of equality in one preferred chart fixes the entire differential. -/
theorem holQuadDiff_eq_smul_of_chart_germ [ConnectedSpace X] [T1Space X]
    {q r : X → ℂ → ℂ} (hq : IsHolQuadDiff q) (hr : IsHolQuadDiff r)
    (p : X) (c : ℂ)
    (he : ∀ᶠ z in 𝓝 (chartAt ℂ p p), r p z = c * q p z) : r = c • q := by
  by_contra hne
  have hδ : IsHolQuadDiff (r - c • q) :=
    (holQuadDiffSubmodule X).sub_mem hr ((holQuadDiffSubmodule X).smul_mem c hq)
  have hδne : r - c • q ≠ 0 := sub_ne_zero.mpr hne
  have hchart := ((chartAt ℂ p).continuousAt (mem_chart_source ℂ p)).tendsto
  obtain ⟨x, hx, hxe, hxs⟩ := ((s26d_a_frequently_regular hδ hδne p).and_eventually
    ((hchart.eventually he).and ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p)))).exists
  have hzero : (r - c • q) p (chartAt ℂ p x) = 0 := by
    change r p (chartAt ℂ p x) - c * q p (chartAt ℂ p x) = 0
    exact sub_eq_zero.mpr hxe
  have hnonzero := (s26d_a_isRegularPoint_iff hδ p ((chartAt ℂ p).map_source hxs)).mp
    (by simpa only [(chartAt ℂ p).left_inv hxs] using hx)
  exact hnonzero hzero

/-- A point can simultaneously avoid the zeros of two source differentials and
the inverse image of the zeros of a target differential. -/
theorem exists_common_regular_point [T2Space X] [ConnectedSpace X]
    [T2Space Y] [ConnectedSpace Y]
    (f : X ≃ₜ Y) {q r : X → ℂ → ℂ} {s : Y → ℂ → ℂ}
    (hq : IsHolQuadDiff q) (hqne : q ≠ 0)
    (hr : IsHolQuadDiff r) (hrne : r ≠ 0)
    (hs : IsHolQuadDiff s) (hsne : s ≠ 0) :
    ∃ p : X, IsRegularPoint q p ∧ IsRegularPoint r p ∧ IsRegularPoint s (f p) := by
  obtain ⟨p₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨p, hp⟩ := (s26d_a_frequently_regular hq hqne p₀).exists
  have hback : Tendsto f.symm (𝓝 (f p)) (𝓝 p) := by
    simpa only [f.symm_apply_apply] using f.symm.continuous.continuousAt.tendsto (x := f p)
  obtain ⟨y, hy, hyp⟩ := ((s26d_a_frequently_regular hs hsne (f p)).and_eventually
    (hback.eventually (holQuadDiff_eventually_regular hq hp))).exists
  have hsback : IsRegularPoint s (f (f.symm y)) := by simpa only [f.apply_symm_apply] using hy
  have hforward : Tendsto f (𝓝 (f.symm y)) (𝓝 (f (f.symm y))) := f.continuous.continuousAt.tendsto
  obtain ⟨x, hxr, hxq, hxs⟩ := ((s26d_a_frequently_regular hr hrne (f.symm y)).and_eventually
    ((holQuadDiff_eventually_regular hq hyp).and
      (hforward.eventually (holQuadDiff_eventually_regular hs hsback)))).exists
  exact ⟨x, hxq, hxr, hxs⟩

end LowDimensionalTopology.Geometry.Teichmuller
