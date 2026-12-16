module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Projective.PureTrace
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.SinyukovIntegrability
public import LowDimensionalTopology.External.DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import LowDimensionalTopology.External.DifferentialGeometry.Geometry.Operator.Gradient.Regularity
public import LowDimensionalTopology.External.DifferentialGeometry.Bundle.ContinuousLinearMapSection.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Sinyukov reduction for two actual smooth Riemannian metrics

The projective one-form and its potential are explicit inputs in this file.
No determinant potential, geodesic reduction, Kähler input, or rigidity
conclusion is assumed or proved here.
-/

noncomputable section

open Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology BigOperators

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.SinyukovReduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The unscaled metric comparison `h⁻¹g`, as an actual fiber equivalence. -/
def comparisonEquiv (g h : SmoothRiemannianMetric I M) (x : M) :
    TangentSpace I x ≃ₗ[ℝ] TangentSpace I x :=
  (metricFlatMap g x).trans (metricFlatMap h x).symm

/-- The unscaled metric comparison as a continuous linear map. -/
def comparison (g h : SmoothRiemannianMetric I M) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  (comparisonEquiv g h x).toLinearMap.toContinuousLinearMap

@[simp] theorem inner_comparison (g h : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    h.inner x (comparison g h x v) w = g.inner x v w := by
  exact metricFlatMap_apply_symm h x (metricFlatMap g x v) w

/-- The metric comparison is self-adjoint for the source metric. -/
theorem comparison_selfAdjoint (g h : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    g.inner x (comparison g h x v) w =
      g.inner x v (comparison g h x w) := by
  rw [g.symm x (comparison g h x v) w,
    ← inner_comparison g h x w (comparison g h x v),
    h.symm x (comparison g h x w) (comparison g h x v),
    inner_comparison]

/-- The exponential scale in the Sinyukov comparison. -/
def scale (φ : M → ℝ) (x : M) : ℝ := Real.exp (2 * φ x)

/-- The genuine Sinyukov endomorphism `L = exp(2φ) h⁻¹g`. -/
def sinyukovL (g h : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  scale φ x • comparison g h x

/-- The same Sinyukov comparison is invertible, since its exponential
factor is nonzero and both metric dualities are equivalences. -/
def sinyukovEquiv (g h : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (x : M) : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x :=
  (comparisonEquiv g h x).trans
    (LinearEquiv.smulOfNeZero ℝ (TangentSpace I x) (scale φ x)
      (Real.exp_ne_zero _))

@[simp] theorem sinyukovEquiv_apply (g h : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (x : M) (v : TangentSpace I x) :
    sinyukovEquiv g h φ x v = sinyukovL g h φ x v := rfl

@[simp] theorem inner_sinyukovL (g h : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (x : M) (v w : TangentSpace I x) :
    h.inner x (sinyukovL g h φ x v) w = scale φ x * g.inner x v w := by
  simp [sinyukovL, map_smul, smul_apply, smul_eq_mul]

theorem sinyukovL_selfAdjoint (g h : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (x : M) (v w : TangentSpace I x) :
    g.inner x (sinyukovL g h φ x v) w =
      g.inner x v (sinyukovL g h φ x w) := by
  simp only [sinyukovL, smul_apply, map_smul, smul_eq_mul]
  rw [comparison_selfAdjoint]

/-- The source-metric dual of the projective one-form. -/
def projectiveGradient
    (g : SmoothRiemannianMetric I M)
    (ψ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) (x : M) : TangentSpace I x :=
  metricSharp g x (ψ x)

/-- The vector `Λ = -L P` of the Sinyukov equation. -/
def sinyukovLambda (g h : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (ψ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ)
    (x : M) : TangentSpace I x :=
  -(sinyukovL g h φ x (projectiveGradient g ψ x))

@[simp] theorem inner_lambda_target (g h : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (ψ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ)
    (x : M) (v : TangentSpace I x) :
    h.inner x (sinyukovLambda g h φ ψ x) v = -scale φ x * ψ x v := by
  simp only [sinyukovLambda, map_neg, neg_apply, inner_sinyukovL]
  rw [projectiveGradient, inner_metricSharp]
  ring

theorem psi_sinyukovL (g h : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (ψ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ)
    (x : M) (v : TangentSpace I x) :
    ψ x (sinyukovL g h φ x v) =
      -g.inner x (sinyukovLambda g h φ ψ x) v := by
  rw [← inner_metricSharp g x (ψ x) (sinyukovL g h φ x v),
    ← sinyukovL_selfAdjoint]
  simp [sinyukovLambda, projectiveGradient]

/-- Since `L` and the metric duality are invertible, `Λ = 0` forces the
projective one-form itself to vanish. -/
theorem psi_eq_zero_of_lambda_eq_zero (g h : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (ψ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ)
    (x : M) (hΛ : sinyukovLambda g h φ ψ x = 0) : ψ x = 0 := by
  have hLP : sinyukovL g h φ x (projectiveGradient g ψ x) = 0 :=
    neg_eq_zero.mp hΛ
  have hP : projectiveGradient g ψ x = 0 := by
    apply (sinyukovEquiv g h φ x).injective
    simpa only [sinyukovEquiv_apply, map_zero] using hLP
  apply (metricFlatMap g x).symm.injective
  change projectiveGradient g ψ x = (metricFlatMap g x).symm 0
  rw [map_zero]
  exact hP

omit [FiniteDimensional ℝ E] in
/-- Evaluation of a genuine smooth metric on locally smooth fields is smooth. -/
theorem metric_inner_contMDiffAt (g : SmoothRiemannianMetric I M)
    {Y Z : (y : M) → TangentSpace I y} {x : M}
    (hY : CMDiffAt ∞ (T% Y) x) (hZ : CMDiffAt ∞ (T% Z) x) :
    CMDiffAt ∞ (fun y => g.inner y (Y y) (Z y)) x := by
  have hg := g.contMDiff.contMDiffAt (x := x)
  have htotal : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun y => (⟨y, g.inner y (Y y) (Z y)⟩ :
        TotalSpace ℝ (Bundle.Trivial M ℝ))) x :=
    ContMDiffAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E) hg hY hZ
  exact (contMDiffAt_totalSpace_iff.mp htotal).2

/-- Applying `h⁻¹g` to a locally smooth field produces a locally smooth field.
The proof uses the actual smooth inverse metric coefficients in a coordinate
frame; no regularity of the comparison is added as an assumption. -/
theorem comparison_apply_contMDiffAt (g h : SmoothRiemannianMetric I M)
    {Y : (y : M) → TangentSpace I y} {x : M}
    (hY : CMDiffAt ∞ (T% Y) x) :
    CMDiffAt ∞ (T% (fun y => comparison g h y (Y y))) x := by
  classical
  let frame := coordinateFrameAt_isLocalFrame (I := I) x
  refine frame.contMDiffAt_of_coeff_aux ?_ (coordinateFrameSet_open (I := I) x)
    (coordinateFrameAt_mem (I := I) x)
  intro k
  let rhs : M → ℝ := fun y =>
    ∑ l : CoordinateIdx (𝕜 := ℝ) E,
      inverseMetricFlatModelInChartComponent (I := I) h x k l (extChartAt I x y) *
        g.inner y (Y y) (coordinateFrameAt (I := I) x l y)
  have hrhs : CMDiffAt ∞ rhs x := by
    refine ContMDiffAt.sum fun l _ => ?_
    have hframe : CMDiffAt ∞ (T% (coordinateFrameAt (I := I) x l)) x :=
      frame.contMDiffAt (coordinateFrameSet_open (I := I) x)
        (coordinateFrameAt_mem (I := I) x) l
    exact (gInvComp_contMDiffAt (I := I) h x k l).mul
      (metric_inner_contMDiffAt g hY hframe)
  refine hrhs.congr_of_eventuallyEq ?_
  filter_upwards [(coordinateFrameSet_open (I := I) x).mem_nhds
      (coordinateFrameAt_mem (I := I) x)] with y hy
  let b : Module.Basis (CoordinateIdx (𝕜 := ℝ) E) ℝ (TangentSpace I y) :=
    frame.toBasisAt hy
  let hinv : CoordinateIdx (𝕜 := ℝ) E → CoordinateIdx (𝕜 := ℝ) E → ℝ :=
    fun a c => inverseMetricFlatModelInChartComponent (I := I) h x a c (extChartAt I x y)
  have hb : b = coordinateFrameAtBasis (I := I) x hy := rfl
  have hhinv : MetricInverseInBasis (I := I) h y b hinv := by
    simpa [b, hb, hinv] using gInvBasisAt (I := I) h x (x := y) hy
  change frame.coeff k y (comparison g h y (Y y)) = rhs y
  rw [frame.coeff_apply_of_mem hy (fun y => comparison g h y (Y y)) k]
  change b.coord k (comparison g h y (Y y)) = _
  rw [coord_eq_sum_inverseMetric_mul_inner (I := I) h y b hinv hhinv k]
  apply Finset.sum_congr rfl
  intro l _
  have hbl : b l = coordinateFrameAt (I := I) x l y := frame.toBasisAt_coe hy l
  rw [h.symm y (b l) (comparison g h y (Y y)), inner_comparison, hbl]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem scale_contMDiffAt {φ : M → ℝ} {x : M} (hφ : CMDiffAt ∞ φ x) :
    CMDiffAt ∞ (scale φ) x := by
  have hF : ContDiff ℝ ∞ (fun r : ℝ => Real.exp (2 * r)) :=
    (contDiff_const.mul contDiff_id).exp
  exact hF.comp_contMDiffAt hφ

/-- The actual Sinyukov endomorphism maps locally smooth fields to locally
smooth fields. -/
theorem sinyukovL_apply_contMDiffAt (g h : SmoothRiemannianMetric I M)
    {φ : M → ℝ} {Y : (y : M) → TangentSpace I y} {x : M}
    (hφ : CMDiffAt ∞ φ x) (hY : CMDiffAt ∞ (T% Y) x) :
    CMDiffAt ∞ (T% (fun y => sinyukovL g h φ y (Y y))) x := by
  have hs : CMDiffAt ∞ (scale φ) x := scale_contMDiffAt hφ
  exact hs.smul_section (comparison_apply_contMDiffAt g h hY)

/-- For a smooth potential the constructed Sinyukov endomorphism is a
smooth section of the actual tangent endomorphism bundle. -/
theorem sinyukovL_contMDiff [T2Space M] (g h : SmoothRiemannianMetric I M)
    {φ : M → ℝ} (hφ : CMDiff ∞ φ) :
    CMDiff ∞ (fun y => TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y)
      y (sinyukovL g h φ y)) := by
  apply contMDiff_continuousLinearMap_section_of_apply
  intro Y x
  exact sinyukovL_apply_contMDiffAt g h (hφ x) (Y.contMDiff x)

/-- A potential identifies the constructed metric dual with the actual
gradient, giving its smoothness from the proved gradient API. -/
theorem projectiveGradient_contMDiff (g : SmoothRiemannianMetric I M)
    {φ : M → ℝ} (ψ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ)
    (hφ : CMDiff ∞ φ)
    (hpotential : ∀ (x : M) (v : TangentSpace I x), mvfderiv I φ x v = ψ x v) :
    CMDiff ∞ (T% (projectiveGradient g ψ)) := by
  have hfield : projectiveGradient g ψ = gradientFun g φ := by
    funext x
    apply congrArg (metricSharp g x)
    ext v
    exact (hpotential x v).symm
  rw [hfield]
  intro x
  exact gradientFun_contMDiffAt g (hφ x)

/-- The Sinyukov vector is an actual smooth tangent field when the
potential is smooth and its differential is the projective one-form. -/
theorem sinyukovLambda_contMDiff [T2Space M] (g h : SmoothRiemannianMetric I M)
    {φ : M → ℝ} (ψ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ)
    (hφ : CMDiff ∞ φ)
    (hpotential : ∀ (x : M) (v : TangentSpace I x), mvfderiv I φ x v = ψ x v) :
    CMDiff ∞ (T% (sinyukovLambda g h φ ψ)) := by
  exact ((sinyukovL_contMDiff g h hφ).clm_bundle_apply
    (projectiveGradient_contMDiff g ψ hφ hpotential)).neg_section

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The exponential factor is differentiated using the actual manifold
derivative and the real exponential chain rule. -/
theorem mvfderiv_scale {φ : M → ℝ} {x : M}
    (hφ : MDiffAt φ x) (v : TangentSpace I x) :
    mvfderiv I (scale φ) x v = 2 * scale φ x * mvfderiv I φ x v := by
  let F : ℝ → ℝ := fun r => Real.exp (2 * r)
  have hF : HasDerivAt F (Real.exp (2 * φ x) * 2) (φ x) := by
    simpa [F] using ((hasDerivAt_id (φ x)).const_mul (2 : ℝ)).exp
  change mvfderiv I (F ∘ φ) x v = _
  rw [mvfderiv_comp_apply x hF.differentiableAt.mdifferentiableAt hφ,
    mvfderiv_eq_fderiv, hF.hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  change mvfderiv I φ x v * (Real.exp (2 * φ x) * 2) = _
  unfold scale
  ring

variable [CompleteSpace E]

/-- The actual Levi-Civita connection difference is pure trace.
This is imposed on differentiable vector fields, not on an independent
algebraic replacement for a connection. -/
def HasPureTraceDifference (g h : SmoothRiemannianMetric I M)
    (ψ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) : Prop :=
  ∀ ⦃Y : (x : M) → TangentSpace I x⦄ ⦃x : M⦄,
    MDiffAt (T% Y) x → ∀ v : TangentSpace I x,
      metricCov h Y x v = metricCov g Y x v +
        LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Projective.pureTrace (ψ x) v (Y x)

/-- The first Sinyukov equation for the actual Levi-Civita connection of
`g`, given pure trace connection difference and a potential `dφ = ψ`.

The derivative of the endomorphism is written in its standard action on
locally smooth fields, `∇_v(LY) - L(∇_vY)`. All metric and endomorphism
fields are explicitly constructed above. -/
theorem sinyukov_first_equation
    (g h : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (ψ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ)
    (htrace : HasPureTraceDifference g h ψ)
    {Y : (y : M) → TangentSpace I y} {x : M}
    (hφ : CMDiffAt ∞ φ x) (hY : CMDiffAt ∞ (T% Y) x)
    (hpotential : ∀ v : TangentSpace I x, mvfderiv I φ x v = ψ x v)
    (v : TangentSpace I x) :
    metricCov g (fun y => sinyukovL g h φ y (Y y)) x v -
        sinyukovL g h φ x (metricCov g Y x v) =
      g.inner x v (Y x) • sinyukovLambda g h φ ψ x +
        g.inner x (sinyukovLambda g h φ ψ x) (Y x) • v := by
  have hYmd := hY.mdifferentiableAt (by simp)
  have hLY := sinyukovL_apply_contMDiffAt g h hφ hY
  have hLYmd := hLY.mdifferentiableAt (by simp)
  have hgc : IsMetricCompatible (metricCov g) g := by
    exact leviCivitaConnectionOfMetric_isMetricCompatible g
  have hhc : IsMetricCompatible (metricCov h) h := by
    exact leviCivitaConnectionOfMetric_isMetricCompatible h
  apply SmoothRiemannianMetric.eq_of_inner_eq h
  intro z
  let Z : (y : M) → TangentSpace I y := FiberBundle.extend E (x := x) z
  have hZ : CMDiffAt ∞ (T% Z) x := FiberBundle.contMDiffAt_extend ..
  have hZmd := hZ.mdifferentiableAt (by simp)
  have hZx : Z x = z := FiberBundle.extend_apply_self ..
  have hgpair := (metric_inner_contMDiffAt g hY hZ).mdifferentiableAt (by simp)
  have hsmooth : CMDiffAt ∞ (scale φ) x := scale_contMDiffAt hφ
  have hprod := congrArg (fun d : TangentSpace I x →L[ℝ] ℝ => d v)
    (_root_.mvfderiv_mul (hsmooth.mdifferentiableAt (by simp)) hgpair)
  change mvfderiv I (fun y => scale φ y * g.inner y (Y y) (Z y)) x v = _ at hprod
  simp only [add_apply, smul_apply, smul_eq_mul] at hprod
  rw [mvfderiv_scale (hφ.mdifferentiableAt (by simp)), hpotential,
    hgc.mvfderiv_inner v hYmd hZmd] at hprod
  have hmetricfun :
      (fun y => h.inner y (sinyukovL g h φ y (Y y)) (Z y)) =
        (fun y => scale φ y * g.inner y (Y y) (Z y)) := by
    funext y
    exact inner_sinyukovL g h φ y (Y y) (Z y)
  have hcompat := hhc.mvfderiv_inner v hLYmd hZmd
  rw [hmetricfun, htrace hLYmd v, htrace hZmd v] at hcompat
  simp only [LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Projective.pureTrace_apply, map_add, add_apply,
    map_smul, smul_apply, smul_eq_mul] at hcompat
  simp only [inner_sinyukovL] at hcompat
  rw [psi_sinyukovL, hprod, hZx] at hcompat
  simp only [map_sub, sub_apply, map_add, add_apply, map_smul,
    smul_apply, smul_eq_mul, inner_sinyukovL, inner_lambda_target]
  rw [g.symm x (Y x) v] at hcompat
  ring_nf at hcompat ⊢
  linarith only [hcompat]

/-- The constructed metric comparison and Sinyukov vector satisfy the
actual PDE interface used by the geometric integrability theorem. -/
theorem satisfiesSinyukovEquation
    (g h : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (ψ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ)
    (htrace : HasPureTraceDifference g h ψ)
    (hφ : CMDiff ∞ φ)
    (hpotential : ∀ (x : M) (v : TangentSpace I x), mvfderiv I φ x v = ψ x v) :
    LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.SatisfiesSinyukovEquation
      (metricCov g) g (sinyukovL g h φ) (sinyukovLambda g h φ ψ) := by
  intro Y hY x v
  have heq := sinyukov_first_equation g h φ ψ htrace (hφ x) (hY x) (hpotential x) v
  exact (sub_eq_iff_eq_add.mp heq).trans (by module)

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.SinyukovReduction
