module

public import LowDimensionalTopology.Geometry.Teichmuller.RawMetricAreaDensity
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.Closed
public import Mathlib.Topology.Algebra.Support

/-!
# Compact localization in the same original metric charts

A smooth weight supported inside an actual chart makes its weighted coordinate
function smooth after extension by zero. Its support is controlled by the
compact image of the original support. The actual Gram area density is smooth
on that chart target.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreen

open Surfaces
universe u
variable {X : Type u} [TopologicalSpace X]

open scoped Classical in
/-- The weighted coordinate function, extended by zero beyond its actual chart. -/
def chartLocalize (e : OpenPartialHomeomorph X ℂ) (P : X → ℝ) (f : ℂ → ℝ)
    (z : ℂ) : ℝ :=
  if z ∈ e.target then P (e.symm z) * f z else 0

theorem chartLocalize_eq (e : OpenPartialHomeomorph X ℂ) (P : X → ℝ)
    (f : ℂ → ℝ) {z : ℂ} (hz : z ∈ e.target) :
    chartLocalize e P f z = P (e.symm z) * f z := by
  classical
  simp only [chartLocalize, ite_eq_left hz]

theorem chartLocalize_eq_zero (e : OpenPartialHomeomorph X ℂ) (P : X → ℝ)
    (f : ℂ → ℝ) {z : ℂ} (hz : z ∉ e.target) :
    chartLocalize e P f z = 0 := by
  classical
  simp only [chartLocalize, ite_eq_right hz]

theorem chartLocalize_tsupport_subset [CompactSpace X]
    (e : OpenPartialHomeomorph X ℂ) (P : X → ℝ) (f : ℂ → ℝ)
    (hP : tsupport P ⊆ e.source) :
    tsupport (chartLocalize e P f) ⊆ e '' tsupport P := by
  have hK : IsCompact (e '' tsupport P) :=
    (isClosed_tsupport P).isCompact.image_of_continuousOn (e.continuousOn.mono hP)
  apply closure_minimal _ hK.isClosed
  intro z hz
  have ht : z ∈ e.target := by
    by_contra ht
    exact hz (chartLocalize_eq_zero e P f ht)
  have hp : P (e.symm z) ≠ 0 := by
    intro hp
    exact hz (by rw [chartLocalize_eq e P f ht, hp, zero_mul])
  exact ⟨e.symm z, subset_tsupport P hp, e.right_inv ht⟩

theorem chartLocalize_hasCompactSupport [CompactSpace X]
    (e : OpenPartialHomeomorph X ℂ) (P : X → ℝ) (f : ℂ → ℝ)
    (hP : tsupport P ⊆ e.source) : HasCompactSupport (chartLocalize e P f) := by
  have hK : IsCompact (e '' tsupport P) :=
    (isClosed_tsupport P).isCompact.image_of_continuousOn (e.continuousOn.mono hP)
  exact hK.of_isClosed_subset (isClosed_tsupport _)
    (chartLocalize_tsupport_subset e P f hP)

/-- Compact support inside the original chart makes extension by zero smooth. -/
theorem chartLocalize_contDiff [CompactSpace X]
    (e : OpenPartialHomeomorph X ℂ) (P : X → ℝ) (f : ℂ → ℝ)
    (hP : tsupport P ⊆ e.source)
    (hf : ContDiffOn ℝ ∞ (fun z => P (e.symm z) * f z) e.target) :
    ContDiff ℝ ∞ (chartLocalize e P f) := by
  classical
  have hK : IsCompact (e '' tsupport P) :=
    (isClosed_tsupport P).isCompact.image_of_continuousOn (e.continuousOn.mono hP)
  have hsupport := chartLocalize_tsupport_subset e P f hP
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ e.target
  · apply (hf.contDiffAt (e.open_target.mem_nhds hz)).congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hz] with w hw
    exact chartLocalize_eq e P f hw
  · have hzK : z ∉ e '' tsupport P := by
      rintro ⟨x, hx, rfl⟩
      exact hz (e.map_source (hP hx))
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with w hw
    apply image_eq_zero_of_notMem_tsupport
    exact fun hs => hw (hsupport hs)

/-- Native smooth scalar functions remain smooth in an original chart. -/
theorem contDiffOn_scalar_in_chart (R : RiemannSurface X)
    (e : OriginalComplexChart R) :
    let := R.toRiemannAtlas.toChartedSpace
    ∀ {P : X → ℝ}, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ P →
      ContDiffOn ℝ ∞ (fun z => P (e.val.symm z)) e.val.target := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  dsimp only
  intro P hP
  have he : e.val ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ X :=
    IsManifold.subset_maximalAtlas e.property
  exact (hP.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn

/-- The positive original Gram density is smooth on every actual chart target. -/
theorem metricAreaDensity_contDiffOn (R : RiemannSurface X)
    (g : SmoothSurfaceMetric R) (e : OriginalComplexChart R) :
    ContDiffOn ℝ ∞ (metricAreaDensity g e) e.val.target := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  have he : e.val ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ X :=
    IsManifold.subset_maximalAtlas e.property
  have hB : ContDiffOn ℝ ∞ (fun z => metricGramInChart g e (e.val.symm z))
      e.val.target :=
    ((metricGramInChart_contMDiffOn g e).comp
      (contMDiffOn_symm_of_mem_maximalAtlas he)
      (fun z hz => e.val.map_target hz)).contDiffOn
  have hc (a b : ℂ) : ContDiffOn ℝ ∞
      (fun z => metricGramInChart g e (e.val.symm z) a b) e.val.target :=
    (hB.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  apply (((hc 1 1).mul (hc Complex.I Complex.I)).sub ((hc 1 Complex.I).pow 2)).sqrt
  intro z hz
  rw [metricGramInChart_eq g e _ (e.val.map_target hz)]
  exact (metricGram_positive g e _ (e.val.map_target hz)).2.2.ne'

end LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreen
