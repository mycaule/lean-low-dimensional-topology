module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricDivergenceOverlap

/-!
# Gluing the original local divergence covectors

The local positive-divergence coefficients define actual covectors on the
original tangent fibres. Their overlap law identifies the pointwise choice
of chart with each fixed local chart. The existing cotangent trivialization
then gives smoothness from the proved smooth local coefficients.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Bundle Set Filter Topology
open scoped Manifold ContDiff BigOperators

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces
universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)

/-- The local divergence coefficients applied to the actual original chart
differential, as a covector on the same native tangent fibre. -/
def metricDivergenceLocalCovector
    (g : SmoothSurfaceMetric R.toRiemannSurface) (h : SmoothSymmetricTwoTensor R)
    (e : OriginalComplexChart R.toRiemannSurface) (x : X) :
    RealSurfaceTangent R.toRiemannSurface x →L[ℝ] ℝ :=
  (metricTensorDivergenceLocalCoefficient R g h e 0 (e.val x) • Complex.reCLM +
    metricTensorDivergenceLocalCoefficient R g h e 1 (e.val x) • Complex.imCLM).comp
      (originalChartDifferential R.toRiemannSurface e x)

/-- The local covector has exactly the full original coordinate contraction. -/
theorem metricDivergenceLocalCovector_apply
    (g : SmoothSurfaceMetric R.toRiemannSurface) (h : SmoothSymmetricTwoTensor R)
    (e : OriginalComplexChart R.toRiemannSurface) (x : X) (hx : x ∈ e.val.source)
    (v : RealSurfaceTangent R.toRiemannSurface x) :
    metricDivergenceLocalCovector R g h e x v =
      ∑ i : Fin 2, metricTensorDivergenceLocalCoefficient R g h e i (e.val x) *
        Complex.basisOneI.repr
          (SmoothSurfaceEquiv.originalChartDifferentialEquiv e x hx v) i := by
  simp only [metricDivergenceLocalCovector, ContinuousLinearMap.comp_apply,
    add_apply, smul_apply, smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply,
    SmoothSurfaceEquiv.originalChartDifferentialEquiv_apply, Fin.sum_univ_two,
    Complex.coe_basisOneI_repr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]

/-- The pointwise covector uses the original preferred chart at that point. -/
def metricDivergenceRaw
    (g : SmoothSurfaceMetric R.toRiemannSurface) (h : SmoothSymmetricTwoTensor R)
    (x : X) : RealSurfaceTangent R.toRiemannSurface x →L[ℝ] ℝ := by
  let := R.toRiemannAtlas.toChartedSpace
  exact metricDivergenceLocalCovector R g h ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ x

/-- The preferred-chart choice equals the same local covector on every
valid original chart. -/
theorem metricDivergenceRaw_eq_local
    (g : SmoothSurfaceMetric R.toRiemannSurface) (h : SmoothSymmetricTwoTensor R)
    (e : OriginalComplexChart R.toRiemannSurface) (x : X) (hx : x ∈ e.val.source) :
    metricDivergenceRaw R g h x = metricDivergenceLocalCovector R g h e x := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  let a : OriginalComplexChart R.toRiemannSurface :=
    ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩
  have ha : x ∈ a.val.source := mem_chart_source ℂ x
  ext v
  change metricDivergenceLocalCovector R g h a x v = _
  rw [metricDivergenceLocalCovector_apply R g h a x ha,
    metricDivergenceLocalCovector_apply R g h e x hx]
  exact metricTensorDivergenceLocalCoefficient_pairing_overlap R g h a e x ha hx v

/-- The glued covector is smooth in the existing original cotangent bundle. -/
theorem metricDivergenceRaw_contMDiff
    (g : SmoothSurfaceMetric R.toRiemannSurface) (h : SmoothSymmetricTwoTensor R) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (ℂ →L[ℝ] ℝ)
        (E := fun y : X => TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] ℝ)
        x (metricDivergenceRaw R g h x)) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  let : NormedAddCommGroup (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  dsimp only
  intro x₀
  let e : OriginalComplexChart R.toRiemannSurface :=
    ⟨chartAt ℂ x₀, chart_mem_atlas ℂ x₀⟩
  let t := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x₀
  let c := trivializationAt ℝ (fun _ : X => ℝ) x₀
  let T := t.continuousLinearMap (RingHom.id ℝ) c
  have he : x₀ ∈ e.val.source := mem_chart_source ℂ x₀
  have hc (y : X) : y ∈ c.baseSet := by
    have hy := mem_baseSet_trivializationAt ℝ (fun _ : X => ℝ) y
    simpa only [c, Bundle.Trivial.fiberBundle_trivializationAt'] using hy
  have ht (y : X) (hy : y ∈ e.val.source) : y ∈ t.baseSet := by
    simpa only [t, TangentBundle.trivializationAt_baseSet] using hy
  have hT₀ : x₀ ∈ T.baseSet := ⟨ht x₀ he, hc x₀⟩
  have heAt : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.val x₀ :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas e.property) he
  have hcoeff (i : Fin 2) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞
      (fun y => metricTensorDivergenceLocalCoefficient R g h e i (e.val y)) x₀ :=
    ((metricTensorDivergenceLocalCoefficient_contDiffOn R g h e i).contDiffAt
      (e.val.open_target.mem_nhds (e.val.map_source he))).comp_contMDiffAt heAt
  have hmodel : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℝ) ∞
      (fun y => metricTensorDivergenceLocalCoefficient R g h e 0 (e.val y) • Complex.reCLM +
        metricTensorDivergenceLocalCoefficient R g h e 1 (e.val y) • Complex.imCLM) x₀ :=
    ((hcoeff 0).smul contMDiffAt_const).add ((hcoeff 1).smul contMDiffAt_const)
  apply (T.contMDiffAt_section_iff hT₀).mpr
  apply hmodel.congr_of_eventuallyEq
  filter_upwards [e.val.open_source.mem_nhds he] with y hy
  rw [metricDivergenceRaw_eq_local R g h e y hy]
  rw [Trivialization.continuousLinearMap_apply]
  have hD : t.continuousLinearMapAt ℝ y =
      originalChartDifferential R.toRiemannSurface e y := by
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x₀ : X → ℂ) y :=
      mdifferentiableAt_atlas (I := 𝓘(ℝ, ℂ)) (chart_mem_atlas ℂ x₀) hy
    change (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x₀).continuousLinearMapAt ℝ y =
      mvfderiv 𝓘(ℝ, ℂ) (chartAt ℂ x₀ : X → ℂ) y
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy,
      tangentBundleCore_coordChange_achart, hd.mvfderiv]
    simp only [writtenInExtChartAt, extChartAt_self_eq, extChartAt_coe,
      modelWithCornersSelf_coe, Function.id_comp]
    ext a
    rfl
  ext a
  change c.continuousLinearMapAt ℝ y
    (metricDivergenceLocalCovector R g h e y (t.symmL ℝ y a)) = _
  simp only [c, Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
  change (metricTensorDivergenceLocalCoefficient R g h e 0 (e.val y) • Complex.reCLM +
    metricTensorDivergenceLocalCoefficient R g h e 1 (e.val y) • Complex.imCLM)
      (originalChartDifferential R.toRiemannSurface e y (t.symmL ℝ y a)) = _
  rw [← hD, t.continuousLinearMapAt_symmL (ht y hy)]

/-- The literal original divergence coordinate law has a unique native
smooth covector for the same metric and tensor. -/
theorem existsUnique_original_metricTensorDivergence
    (g : SmoothSurfaceMetric R.toRiemannSurface) (h : SmoothSymmetricTwoTensor R) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∃! delta : ContMDiffSection 𝓘(ℝ, ℂ) (ℂ →L[ℝ] ℝ) ∞
        (fun x : X => TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℝ),
      HasMetricTensorDivergenceCoordinates R g h delta := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  dsimp only
  let delta : ContMDiffSection 𝓘(ℝ, ℂ) (ℂ →L[ℝ] ℝ) ∞
      (fun x : X => TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℝ) :=
    ⟨metricDivergenceRaw R g h, metricDivergenceRaw_contMDiff R g h⟩
  have hdelta : HasMetricTensorDivergenceCoordinates R g h delta := by
    rw [hasMetricTensorDivergenceCoordinates_iff_localCoefficient R g h delta]
    intro e z hz i
    let D := SmoothSurfaceEquiv.originalChartDifferentialEquiv e (e.val.symm z)
      (e.val.map_target hz)
    change metricDivergenceRaw R g h (e.val.symm z) (D.symm (Complex.basisOneI i)) = _
    rw [metricDivergenceRaw_eq_local R g h e _ (e.val.map_target hz),
      metricDivergenceLocalCovector_apply R g h e _ (e.val.map_target hz),
      D.apply_symm_apply, e.val.right_inv hz]
    rw [Complex.basisOneI.repr_self i]
    simp only [Finsupp.single_apply, mul_ite, mul_one, mul_zero]
    exact Fintype.sum_ite_eq i
      (fun j : Fin 2 => metricTensorDivergenceLocalCoefficient R g h e j z)
  exact ⟨delta, hdelta, fun eta heta =>
    hasMetricTensorDivergenceCoordinates_unique R g h eta delta heta hdelta⟩

end LowDimensionalTopology.Geometry.Teichmuller
