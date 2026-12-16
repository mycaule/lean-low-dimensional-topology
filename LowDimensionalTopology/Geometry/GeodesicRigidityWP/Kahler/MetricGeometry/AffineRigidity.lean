module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.MetricComparison
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.Kahler
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Rigidity.ParallelComparison
public import LowDimensionalTopology.External.DifferentialGeometry.Geometry.Curvature.Riemann.Basic.Field

@[expose] public section

/-!
# Rigidity of actual affinely equivalent metrics in negative curvature

The source metric and its actual Levi-Civita curvature determine the
curvature hypothesis. The comparison endomorphism is constructed from the
two metrics, and parallelness follows from equality of their connections.
-/

noncomputable section

open Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual sectional-curvature quotient, with the Levi-Civita curvature
and the Gram determinant of the given metric. -/
def sectionalCurvatureAt (g : SmoothRiemannianMetric I M) (p : M)
    (x y : TangentSpace I p) : ℝ :=
  g.inner p (riemannAt g p x y y) x /
    (g.inner p x x * g.inner p y y - (g.inner p x y) ^ 2)

/-- Strict negativity of sectional curvature, tested on nonzero orthogonal
vectors representing the two-plane. -/
def HasStrictlyNegativeCurvature (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ (p : M) (x y : TangentSpace I p),
    x ≠ 0 → y ≠ 0 → g.inner p x y = 0 →
    sectionalCurvatureAt g p x y < 0

/-- Strict negativity of the actual sectional-curvature numerator on
nonzero orthogonal pairs. The equivalence below identifies this with the
sectional-curvature quotient formulation. -/
def HasStrictlyNegativeSectionalCurvature (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ (p : M) (x y : TangentSpace I p),
    x ≠ 0 → y ≠ 0 → g.inner p x y = 0 →
    g.inner p (riemannAt g p x y y) x < 0

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] in
/-- The Gram determinant is strictly positive on nonzero orthogonal
vectors, so their sectional-curvature numerator has the same sign. -/
theorem sectionalCurvature_denominator_pos_of_orthogonal
    (g : SmoothRiemannianMetric I M) (p : M) (x y : TangentSpace I p)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : g.inner p x y = 0) :
    0 < g.inner p x x * g.inner p y y - (g.inner p x y) ^ 2 := by
  simpa only [hxy, zero_pow (by decide : 2 ≠ 0), sub_zero] using
    mul_pos (g.pos p x hx) (g.pos p y hy)

omit [T2Space M] in
/-- Strictly negative sectional curvature implies strict negativity of the
actual curvature numerator on every nonzero orthogonal pair. -/
theorem HasStrictlyNegativeCurvature.numerator_neg
    {g : SmoothRiemannianMetric I M} (hneg : HasStrictlyNegativeCurvature g)
    (p : M) (x y : TangentSpace I p) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : g.inner p x y = 0) :
    g.inner p (riemannAt g p x y y) x < 0 := by
  have hK := hneg p x y hx hy hxy
  change g.inner p (riemannAt g p x y y) x /
    (g.inner p x x * g.inner p y y - (g.inner p x y) ^ 2) < 0 at hK
  have hden := sectionalCurvature_denominator_pos_of_orthogonal g p x y hx hy hxy
  simpa only [zero_mul] using (div_lt_iff₀ hden).mp hK

omit [T2Space M] in
/-- The quotient and numerator formulations of negative sectional
curvature agree because the Gram determinant is strictly positive. -/
theorem hasStrictlyNegativeCurvature_iff
    (g : SmoothRiemannianMetric I M) :
    HasStrictlyNegativeCurvature g ↔ HasStrictlyNegativeSectionalCurvature g := by
  constructor
  · intro hneg p x y hx hy hxy
    exact hneg.numerator_neg p x y hx hy hxy
  · intro hneg p x y hx hy hxy
    change g.inner p (riemannAt g p x y y) x /
      (g.inner p x x * g.inner p y y - (g.inner p x y) ^ 2) < 0
    have hden := sectionalCurvature_denominator_pos_of_orthogonal g p x y hx hy hxy
    apply (div_lt_iff₀ hden).mpr
    simpa only [zero_mul] using hneg p x y hx hy hxy

/-- Actual metrics with the same Levi-Civita connection and strictly
negative source curvature are pointwise positive multiples of one another.
No scalar comparison operator or parallelness is assumed independently. -/
theorem metric_pointwise_proportional_of_common_compatible_negative
    (g h : SmoothRiemannianMetric I M) (hneg : HasStrictlyNegativeSectionalCurvature g)
    (hh : IsMetricCompatible (metricCov g) h) (p : M) :
    ∃ c : ℝ, 0 < c ∧ ∀ v w : TangentSpace I p,
      h.inner p v w = c * g.inner p v w := by
  classical
  let core := metricInnerProductCore g p
  let : InnerProductSpace.Core ℝ (TangentSpace I p) := core
  let : NormedAddCommGroup (TangentSpace I p) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ (TangentSpace I p) :=
    @InnerProductSpace.ofCore ℝ (TangentSpace I p) _ _ _ core.toCore
  let B := (metricComparison g h p).toLinearMap
  have hB : B.IsSymmetric := by
    intro v w
    change g.inner p (metricComparison g h p v) w =
      g.inner p v (metricComparison g h p w)
    exact metricComparison_self_adjoint g h p v w
  have hpos : ∀ v : TangentSpace I p, v ≠ 0 → 0 < inner ℝ (B v) v := by
    intro v hv
    change 0 < g.inner p (metricComparison g h p v) v
    exact metricComparison_pos g h p v hv
  have hparallel := metricComparison_isParallel_of_metricCompatible g h
    (metricCov g) (leviCivitaConnectionOfMetric_isMetricCompatible g) hh
  have hcomm : ∀ x y z, B (riemannAtLinear g p x y z) =
      riemannAtLinear g p x y (B z) := by
    intro x y z
    exact (riemannAtLinear_parallelEndomorphism hparallel p x y z).symm
  have hnegative : ∀ x y : TangentSpace I p, x ≠ 0 → y ≠ 0 → inner ℝ x y = 0 →
      inner ℝ (riemannAtLinear g p x y y) x < 0 := by
    intro x y hx hy hxy
    change g.inner p (riemannAt g p x y y) x < 0
    exact hneg p x y hx hy hxy
  obtain ⟨c, hcpos, hBc⟩ :=
    LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Rigidity.comparison_eq_pos_smul_id_of_negative_curvature
      B hB hpos (riemannAtLinear g p) hcomm hnegative
  refine ⟨c, hcpos, ?_⟩
  intro v w
  have hBv : metricComparison g h p v = c • v :=
    congrArg (fun A : TangentSpace I p →ₗ[ℝ] TangentSpace I p => A v) hBc
  rw [← metricComparison_inner g h p v w, hBv, map_smul, smul_apply, smul_eq_mul]

/-- Equal Levi-Civita connections imply the common compatibility used in
the more general pointwise statement. -/
theorem metric_pointwise_proportional_of_affine_negative
    (g h : SmoothRiemannianMetric I M) (hneg : HasStrictlyNegativeSectionalCurvature g)
    (hc : metricCov g = metricCov h) (p : M) :
    ∃ c : ℝ, 0 < c ∧ ∀ v w : TangentSpace I p,
      h.inner p v w = c * g.inner p v w := by
  apply metric_pointwise_proportional_of_common_compatible_negative g h hneg
  rw [hc]
  exact leviCivitaConnectionOfMetric_isMetricCompatible h

variable [Nontrivial E]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] in
theorem scalarMetric_mdifferentiable
    (g h : SmoothRiemannianMetric I M) (c : M → ℝ)
    (hc : ∀ (p : M) (v w : TangentSpace I p),
      h.inner p v w = c p * g.inner p v w) :
    MDifferentiable I 𝓘(ℝ, ℝ) c := by
  intro p
  let : Nontrivial (TangentSpace I p) :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) p).toEquiv.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace I p)
  let W : (q : M) → TangentSpace I q := FiberBundle.extend E v
  have hWp : W p = v := FiberBundle.extend_apply_self E v
  have hW : CMDiffAt ∞ (T% W) p := FiberBundle.contMDiffAt_extend I E v
  have hG : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun q => g.inner q (W q) (W q)) p :=
    (DifferentialGeometry.Geometry.Curvature.CovariantDerivative.metric_inner_contMDiffAt
      g hW hW le_rfl).mdifferentiableAt (by simp)
  have hH : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun q => h.inner q (W q) (W q)) p :=
    (DifferentialGeometry.Geometry.Curvature.CovariantDerivative.metric_inner_contMDiffAt
      h hW hW le_rfl).mdifferentiableAt (by simp)
  have hG0 : g.inner p (W p) (W p) ≠ 0 := by
    rw [hWp]
    exact ne_of_gt (g.pos p v hv)
  refine (hH.div hG hG0).congr_of_eventuallyEq ?_
  filter_upwards [hG.continuousAt.eventually_ne hG0] with q hq
  exact (eq_div_iff hq).2 (hc q (W q) (W q)).symm

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] in
theorem scalarMetric_mvfderiv_zero
    (g h : SmoothRiemannianMetric I M) (c : M → ℝ)
    (hc : ∀ (p : M) (v w : TangentSpace I p),
      h.inner p v w = c p * g.inner p v w)
    (cov : CovariantDerivative I E (fun p : M => TangentSpace I p))
    (hg : IsMetricCompatible cov g) (hh : IsMetricCompatible cov h)
    (p : M) (a : TangentSpace I p) :
    mvfderiv I c p a = 0 := by
  let : Nontrivial (TangentSpace I p) :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) p).toEquiv.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace I p)
  let W : (q : M) → TangentSpace I q := FiberBundle.extend E v
  have hWp : W p = v := FiberBundle.extend_apply_self E v
  have hW : CMDiffAt ∞ (T% W) p := FiberBundle.contMDiffAt_extend I E v
  have hWd : MDiffAt (T% W) p := hW.mdifferentiableAt (by simp)
  have hG : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun q => g.inner q (W q) (W q)) p :=
    (DifferentialGeometry.Geometry.Curvature.CovariantDerivative.metric_inner_contMDiffAt
      g hW hW le_rfl).mdifferentiableAt (by simp)
  have hG0 : g.inner p (W p) (W p) ≠ 0 := by
    rw [hWp]
    exact ne_of_gt (g.pos p v hv)
  have hFun : (fun q => h.inner q (W q) (W q)) =
      (fun q => c q * g.inner q (W q) (W q)) :=
    funext fun q => hc q (W q) (W q)
  have hprod : mvfderiv I (fun q => c q * g.inner q (W q) (W q)) p a =
      c p * mvfderiv I (fun q => g.inner q (W q) (W q)) p a +
        g.inner p (W p) (W p) * mvfderiv I c p a := by
    change mvfderiv I (c * fun q => g.inner q (W q) (W q)) p a = _
    simpa only [Pi.mul_apply, add_apply,
      smul_apply, smul_eq_mul] using
      congrArg (fun L : TangentSpace I p →L[ℝ] ℝ => L a)
        (_root_.mvfderiv_mul (scalarMetric_mdifferentiable g h c hc p) hG)
  have hgder := hg.mvfderiv_inner a hWd hWd
  have hhder := hh.mvfderiv_inner a hWd hWd
  rw [hFun, hprod, hgder,
    hc p (cov W p a) (W p), hc p (W p) (cov W p a)] at hhder
  have hmul : g.inner p (W p) (W p) * mvfderiv I c p a = 0 := by
    nlinarith [hhder]
  exact (mul_eq_zero.mp hmul).resolve_left hG0

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] in
theorem scalarMetric_constant_of_common_compatible
    [I.Boundaryless] [ConnectedSpace M]
    (g h : SmoothRiemannianMetric I M) (c : M → ℝ)
    (hc : ∀ (p : M) (v w : TangentSpace I p),
      h.inner p v w = c p * g.inner p v w)
    (cov : CovariantDerivative I E (fun p : M => TangentSpace I p))
    (hg : IsMetricCompatible cov g) (hh : IsMetricCompatible cov h) :
    ∃ a : ℝ, 0 < a ∧ ∀ p, c p = a := by
  have hdiff := scalarMetric_mdifferentiable g h c hc
  have hzero : ∀ p, mfderiv I 𝓘(ℝ, ℝ) c p = 0 := by
    intro p
    ext a
    exact scalarMetric_mvfderiv_zero g h c hc cov hg hh p a
  have hloc : IsLocallyConstant c :=
    DifferentialGeometry.isLocallyConstant_of_mfderiv_eq_zero hdiff hzero
  obtain ⟨a, ha⟩ := hloc.exists_eq_const
  have hca : ∀ p, c p = a := fun p => congrFun ha p
  refine ⟨a, ?_, hca⟩
  let p : M := Classical.arbitrary M
  let : Nontrivial (TangentSpace I p) :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) p).toEquiv.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace I p)
  have hpos := h.pos p v hv
  rw [hc p v v, hca p] at hpos
  exact (mul_pos_iff.mp hpos).resolve_right (by
    intro hneg
    exact (not_lt_of_ge (g.pos p v hv).le) hneg.2) |>.1


/-- A source metric with strictly negative sectional curvature is rigid
among actual metrics sharing its Levi-Civita connection: the proportionality
factor is one global positive real constant. Neither completeness nor
compactness of the manifold is assumed. -/
theorem affine_negative_rigidity
    [I.Boundaryless] [ConnectedSpace M]
    (g h : SmoothRiemannianMetric I M) (hneg : HasStrictlyNegativeSectionalCurvature g)
    (hc : metricCov g = metricCov h) :
    ∃ a : ℝ, 0 < a ∧ ∀ (p : M) (v w : TangentSpace I p),
      h.inner p v w = a * g.inner p v w := by
  classical
  choose c _hcpos hinner using metric_pointwise_proportional_of_affine_negative g h hneg hc
  have hg : IsMetricCompatible (metricCov g) g :=
    leviCivitaConnectionOfMetric_isMetricCompatible g
  have hh : IsMetricCompatible (metricCov g) h := by
    rw [hc]
    exact leviCivitaConnectionOfMetric_isMetricCompatible h
  obtain ⟨a, ha, hca⟩ := scalarMetric_constant_of_common_compatible g h c hinner
    (metricCov g) hg hh
  refine ⟨a, ha, ?_⟩
  intro p v w
  rw [hinner p v w, hca p]

/-- The intrinsic affine hypothesis is agreement on differentiable
fields, equivalently common metric compatibility; arbitrary values on
nondifferentiable fields need not agree as unbundled functions. -/
theorem affine_negative_rigidity_of_common_compatible
    [I.Boundaryless] [ConnectedSpace M]
    (g h : SmoothRiemannianMetric I M) (hneg : HasStrictlyNegativeSectionalCurvature g)
    (hh : IsMetricCompatible (metricCov g) h) :
    ∃ a : ℝ, 0 < a ∧ ∀ (p : M) (v w : TangentSpace I p),
      h.inner p v w = a * g.inner p v w := by
  classical
  choose c _hcpos hinner using
    metric_pointwise_proportional_of_common_compatible_negative g h hneg hh
  obtain ⟨a, ha, hca⟩ := scalarMetric_constant_of_common_compatible g h c hinner
    (metricCov g) (leviCivitaConnectionOfMetric_isMetricCompatible g) hh
  refine ⟨a, ha, ?_⟩
  intro p v w
  rw [hinner p v w, hca p]

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry
