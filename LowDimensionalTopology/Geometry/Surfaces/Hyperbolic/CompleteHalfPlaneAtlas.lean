module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.RiemannManifold
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.RiemannManifoldEquivalences
public import LowDimensionalTopology.External.LiZhongQC.Ch06.S22_RiemannSurfaces
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

/-! # Complete analytic metric atlases with actual H charts

These are the local geometric data used by development. The original
boundaryless metric constructs every field below; no global developing map,
hyperbolic quotient, or metric identification is a field.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane Manifold ContDiff ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces

/-- A complete original metric with genuine analytic H charts. -/
structure CompleteHalfPlaneAtlas (S : Type) [tS : TopologicalSpace S]
    extends RiemannSurface S where
  metric : MetricSpace S
  topology_eq : tS = metric.toUniformSpace.toTopologicalSpace
  complete : @CompleteSpace S metric.toUniformSpace
  index : Type
  halfChart : index → OpenPartialHomeomorph S ℍ
  halfChart_cover : ∀ x : S, ∃ i, x ∈ (halfChart i).source
  halfChart_contMDiffAt :
    letI := toRiemannAtlas.toChartedSpace
    ∀ i, ∀ x ∈ (halfChart i).source,
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (halfChart i) x
  halfChart_locally_isometric :
    letI := metric.replaceTopology topology_eq
    ∀ i, ∀ x ∈ (halfChart i).source,
      ∃ r : ℝ, 0 < r ∧ ∀ u ∈ Metric.ball x r, ∀ v ∈ Metric.ball x r,
        dist (halfChart i u) (halfChart i v) = dist u v

namespace CompleteHalfPlaneAtlas

variable {S : Type} [TopologicalSpace S] (D : CompleteHalfPlaneAtlas S)

def ChartDomain (i : D.index) : TopologicalSpace.Opens S :=
  ⟨(D.halfChart i).source, (D.halfChart i).open_source⟩

def ChartRange (i : D.index) : TopologicalSpace.Opens ℍ :=
  ⟨(D.halfChart i).target, (D.halfChart i).open_target⟩

def chartHomeomorph (i : D.index) : D.ChartDomain i ≃ₜ D.ChartRange i :=
  (D.halfChart i).toHomeomorphSourceTarget

set_option backward.isDefEq.respectTransparency false in
/-- Raw chart analyticity gives the genuine source-target homeomorphism. -/
theorem chartHomeomorph_analytic (i : D.index) :
    letI := D.toRiemannAtlas.toChartedSpace
    letI := D.toRiemannAtlas.isManifold
    RiemannAnalyticMap (RiemannAtlas.ofManifold (D.ChartDomain i))
      (RiemannAtlas.ofManifold (D.ChartRange i)) (D.chartHomeomorph i) := by
  let := D.toRiemannAtlas.toChartedSpace
  let := D.toRiemannAtlas.isManifold
  let V := D.ChartDomain i
  let W := D.ChartRange i
  let E : V ≃ₜ W := D.chartHomeomorph i
  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun v : V => D.halfChart i v.val) := by
    intro v
    exact ((D.halfChart_contMDiffAt i v.val v.property).mdifferentiableAt (by simp)).comp v
      ((contMDiff_subtype_val (I := 𝓘(ℂ)) (n := ω)).mdifferentiable (by simp) v)
  have hc : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun v : V => (E v).val) :=
    (LiZhongQC.k22u_mdifferentiable_contMDiff hmd).of_le (by simp)
  have hE : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) E :=
    ((ContMDiff.subtypeVal_comp_iff W E).mp hc).mdifferentiable (by simp)
  exact riemannAnalyticMap_of_contMDiff_ofManifold
    (LiZhongQC.k22u_mdifferentiable_contMDiff hE)

/-- Analyticity of the actual inverse follows from the genuine homeomorphism. -/
theorem chartHomeomorph_symm_analytic (i : D.index) :
    letI := D.toRiemannAtlas.toChartedSpace
    letI := D.toRiemannAtlas.isManifold
    RiemannAnalyticMap (RiemannAtlas.ofManifold (D.ChartRange i))
      (RiemannAtlas.ofManifold (D.ChartDomain i)) (D.chartHomeomorph i).symm := by
  let := D.toRiemannAtlas.toChartedSpace
  let := D.toRiemannAtlas.isManifold
  exact riemannAnalyticMap_homeomorph_symm _ (D.chartHomeomorph_analytic i)

set_option backward.isDefEq.respectTransparency false in
/-- The actual inverse raw chart is analytic at every point of its open target. -/
theorem halfChart_symm_contMDiffAt (i : D.index) (z : ℍ) (hz : z ∈ (D.halfChart i).target) :
    letI := D.toRiemannAtlas.toChartedSpace
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (D.halfChart i).symm z := by
  let := D.toRiemannAtlas.toChartedSpace
  let := D.toRiemannAtlas.isManifold
  have hE := (D.chartHomeomorph_symm_analytic i).contMDiff_ofManifold
  have h := (contMDiff_subtype_val (I := 𝓘(ℂ)) (n := ω) (U := D.ChartDomain i)).comp hE
  have hp := h.contMDiffAt (x := (⟨z, hz⟩ : D.ChartRange i))
  exact contMDiffAt_subtype_iff.mp hp

/-- This is the actual transition of the given H charts. -/
def transition (i j : D.index) : OpenPartialHomeomorph ℍ ℍ :=
  (D.halfChart i).symm.trans (D.halfChart j)

set_option backward.isDefEq.respectTransparency false in
/-- Actual chart and inverse analyticity supplies the genuine transition germ. -/
theorem transition_contMDiffAt (i j : D.index) (z : ℍ)
    (hz : z ∈ (D.transition i j).source) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (D.transition i j) z := by
  let := D.toRiemannAtlas.toChartedSpace
  let := D.toRiemannAtlas.isManifold
  exact (D.halfChart_contMDiffAt j _ hz.2).comp z (D.halfChart_symm_contMDiffAt i z hz.1)

end CompleteHalfPlaneAtlas

end LowDimensionalTopology.Geometry.Surfaces
