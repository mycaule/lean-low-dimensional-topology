module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreenLocalization
public import LowDimensionalTopology.Geometry.Teichmuller.MetricDualSmoothVectorField

/-!
# Native vector coordinates for the original metric Green identity

The flux is the original tensor with one index raised, applied to the given
native vector field. Its smoothness follows from the already proved native
metric-dual construction. The chart coefficients use the actual differential.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Bundle Set Filter Topology
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreen

open Surfaces
universe u
variable {X : Type u} [TopologicalSpace X]

/-- Applying a metric-raised smooth symmetric tensor to a native smooth vector
field gives a native smooth vector field on the unchanged original surface. -/
theorem exists_raised_vectorField (R : ClosedRiemannSurface X)
    (g : SmoothSurfaceMetric R.toRiemannSurface) (h : SmoothSymmetricTwoTensor R) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X),
      ∃ W : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X),
        ∀ x, W.toFun x = metricRaisedTensor R g h x (V.toFun x) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  dsimp only
  intro V
  let δ : ContMDiffSection 𝓘(ℝ, ℂ) (ℂ →L[ℝ] ℝ) ∞
      (fun x : X => TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℝ) :=
    ⟨fun x => h.val.toFun x (V.toFun x),
      fun x => (h.val.contMDiff x).clm_bundle_apply (V.contMDiff x)⟩
  obtain ⟨W, hW⟩ := exists_original_metric_dual_smoothVectorField R g δ
  refine ⟨W, fun x => ?_⟩
  apply sub_eq_zero.mp
  apply (metricForm_nondegenerate R g x).1
  intro v
  change g.inner x (W.toFun x - metricRaisedTensor R g h x (V.toFun x)) v = 0
  rw [map_sub, sub_apply, hW, metricRaisedTensor_spec]
  exact sub_self _

open scoped Classical in
/-- Coordinates of the same native vector field, totalized only off the chart. -/
def vectorCoordinates (R : RiemannSurface X) (e : OriginalComplexChart R) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X) → ℂ → ℂ :=
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  fun V z => if hz : z ∈ e.val.target then
    SmoothSurfaceEquiv.originalChartDifferentialEquiv e (e.val.symm z)
      (e.val.map_target hz) (V.toFun (e.val.symm z)) else 0

/-- Smoothness of native vector coordinates is read in the chart's own
tangent trivialization, independently of the reference metric. -/
theorem vectorCoordinates_contDiffOn (R : RiemannSurface X)
    (e : OriginalComplexChart R) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X),
      ContDiffOn ℝ ∞ (vectorCoordinates R e V) e.val.target := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  dsimp only
  intro V
  let t : Trivialization ℂ
      (TotalSpace.proj : TotalSpace ℂ
        (fun y : X => TangentSpace 𝓘(ℝ, ℂ) y) → X) :=
    (tangentBundleCore 𝓘(ℝ, ℂ) X).localTriv ⟨e.val, e.property⟩
  let : MemTrivializationAtlas t := ⟨⟨⟨e.val, e.property⟩, rfl⟩⟩
  have ht (y : X) (hy : y ∈ e.val.source) :
      t.continuousLinearMapAt ℝ y = originalChartDifferential R e y := by
    have hyt : y ∈ t.baseSet := hy
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.val : X → ℂ) y :=
      mdifferentiableAt_atlas (I := 𝓘(ℝ, ℂ)) e.property hy
    change
      ((tangentBundleCore 𝓘(ℝ, ℂ) X).localTriv ⟨e.val, e.property⟩).continuousLinearMapAt
        ℝ y = mvfderiv 𝓘(ℝ, ℂ) (e.val : X → ℂ) y
    rw [(tangentBundleCore 𝓘(ℝ, ℂ) X).localTriv_continuousLinearMapAt hyt, hd.mvfderiv]
    simp only [tangentBundleCore_coordChange, writtenInExtChartAt,
      extChartAt_self_eq, extChartAt_coe, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id]
    ext v
    rfl
  have hcoords : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun y => (t ⟨y, V.toFun y⟩).2) e.val.source :=
    (t.contMDiffOn_section_baseSet_iff (IB := 𝓘(ℝ, ℂ)) (n := ∞)).mp V.contMDiff.contMDiffOn
  have he : e.val ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ X :=
    IsManifold.subset_maximalAtlas e.property
  have hcomp := (hcoords.comp (contMDiffOn_symm_of_mem_maximalAtlas he)
    (fun z hz => e.val.map_target hz)).contDiffOn
  apply hcomp.congr
  intro z hz
  simp only [vectorCoordinates, dite_eq_left hz]
  change originalChartDifferential R e (e.val.symm z) (V.toFun (e.val.symm z)) = _
  rw [← ht _ (e.val.map_target hz)]
  exact t.continuousLinearMapAt_apply_of_mem ℝ (e.val.map_target hz) _

end LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreen
