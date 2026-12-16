module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.ParallelEndomorphism
public import LowDimensionalTopology.External.DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import LowDimensionalTopology.External.DifferentialGeometry.Geometry.Metric.Duality
public import LowDimensionalTopology.External.DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.MetricFlatBasis
public import LowDimensionalTopology.External.DifferentialGeometry.Geometry.Metric.MetricFiberData.Defs

@[expose] public section

/-!
# Comparing two actual smooth Riemannian metrics

The comparison endomorphism is constructed as `g♯ ∘ h♭` from the
nondegenerate bilinear forms of the two explicit metrics. Its algebraic
properties and differential consequences are proved from those metrics.
-/

noncomputable section

open Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The positive-definite inner product core of the given metric on one
actual tangent space. This preserves its original algebraic structures,
allowing the finite-dimensional spectral API to use the metric `g`. -/
@[reducible] def metricInnerProductCore (g : SmoothRiemannianMetric I M) (p : M) :
    InnerProductSpace.Core ℝ (TangentSpace I p) :=
  (show DifferentialGeometry.Tensor0SBundle.MetricFiberData (TangentSpace I p) from
    { flat := metricFlatMap g p
      symm := g.symm p
      nonneg := metric_inner_self_nonneg g p }).toCore

/-- The constructed inner-product core evaluates to the actual metric. -/
theorem metricInnerProductCore_inner
    (g : SmoothRiemannianMetric I M) (p : M) (v w : TangentSpace I p) :
    (metricInnerProductCore g p).inner v w = g.inner p v w := rfl

/-- The comparison endomorphism `B = g♯ ∘ h♭` of two positive-definite
smooth metrics on the same actual tangent bundle. -/
def metricComparison (g h : SmoothRiemannianMetric I M) (p : M) :
    TangentSpace I p →L[ℝ] TangentSpace I p :=
  LinearMap.toContinuousLinearMap
    (((metricFlatMap h p).trans (metricFlatMap g p).symm).toLinearMap)

@[simp] theorem metricComparison_apply
    (g h : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) :
    metricComparison g h p v = metricSharp g p (metricFlatMap h p v) := rfl

/-- The defining metric comparison identity, with no independently
postulated comparison operator. -/
theorem metricComparison_inner
    (g h : SmoothRiemannianMetric I M) (p : M) (v w : TangentSpace I p) :
    g.inner p (metricComparison g h p v) w = h.inner p v w := by
  rw [metricComparison_apply, inner_metricSharp, metricFlatMap_apply]

/-- The comparison operator is self-adjoint for the source metric. -/
theorem metricComparison_self_adjoint
    (g h : SmoothRiemannianMetric I M) (p : M) (v w : TangentSpace I p) :
    g.inner p (metricComparison g h p v) w =
      g.inner p v (metricComparison g h p w) := by
  rw [metricComparison_inner, g.symm p v, metricComparison_inner, h.symm p w]

/-- Positive-definiteness is inherited from the target metric. -/
theorem metricComparison_pos
    (g h : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p)
    (hv : v ≠ 0) : 0 < g.inner p (metricComparison g h p v) v := by
  rw [metricComparison_inner]
  exact h.pos p v hv

/-- The comparison endomorphism is injective, since each metric's flat
map is a linear equivalence. -/
theorem metricComparison_injective
    (g h : SmoothRiemannianMetric I M) (p : M) :
    Function.Injective (metricComparison g h p) :=
  (metricFlatMap g p).symm.injective.comp (metricFlatMap h p).injective

/-- A scalar comparison endomorphism gives the corresponding scalar
metric identity. -/
theorem metricComparison_scalar_inner
    (g h : SmoothRiemannianMetric I M) (p : M) (c : ℝ)
    (hc : metricComparison g h p = c • ContinuousLinearMap.id ℝ (TangentSpace I p))
    (v w : TangentSpace I p) : h.inner p v w = c * g.inner p v w := by
  rw [← metricComparison_inner g h p v w, hc]
  simp only [smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]

/-- The metric comparison identity itself forces a hom-bundle field to be
smooth: in local coordinates it is the inverse source metric matrix times
the target metric matrix. -/
theorem endomorphism_contMDiff_of_metricComparison_identity
    (g h : SmoothRiemannianMetric I M)
    (B : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p)
    (hB : ∀ (p : M) (v w : TangentSpace I p),
      g.inner p (B p v) w = h.inner p v w) :
    CMDiff ∞ (fun p => TotalSpace.mk' (E →L[ℝ] E)
      (E := fun p : M => TangentSpace I p →L[ℝ] TangentSpace I p) p (B p)) := by
  classical
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  intro x
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let b := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := by simp [e]
  let eHom := e.continuousLinearMap (RingHom.id ℝ) e
  have hhom : x ∈ eHom.baseSet := by simp [eHom, hx]
  apply (eHom.contMDiffAt_section_iff (s := B) hhom).mpr
  have hflatg := DifferentialGeometry.Geometry.Connection.localMetricFlatBasis_contMDiffAt
    (I := I) e b g hx
  have hflath := DifferentialGeometry.Geometry.Connection.localMetricFlatBasis_contMDiffAt
    (I := I) e b h hx
  have hinv := DifferentialGeometry.Geometry.Connection.localMetricFlatBasis_isInvertible
    (I := I) e b g hx
  have hismooth : ContMDiffAt I 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] E) ∞
      (fun p : M =>
        (DifferentialGeometry.Geometry.Connection.localMetricFlatBasis (I := I) e b g p).inverse)
      x := by
    simpa [Function.comp_def] using
      (hinv.contDiffAt_map_inverse (n := ∞)).contMDiffAt.comp x hflatg
  have hs := hismooth.clm_comp hflath
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  change (eHom ⟨y, B y⟩).2 =
    (DifferentialGeometry.Geometry.Connection.localMetricFlatBasis (I := I) e b g y).inverse.comp
      (DifferentialGeometry.Geometry.Connection.localMetricFlatBasis (I := I) e b h y)
  ext v
  change e.continuousLinearMapAt ℝ y (B y (e.symmL ℝ y v)) =
    (DifferentialGeometry.Geometry.Connection.localMetricFlatBasis (I := I) e b g y).inverse
      (DifferentialGeometry.Geometry.Connection.localMetricFlatBasis (I := I) e b h y v)
  symm
  apply (DifferentialGeometry.Geometry.Connection.localMetricFlatBasis_isInvertible
    (I := I) e b g hy).inverse_apply_eq.mpr
  ext w
  rw [DifferentialGeometry.Geometry.Connection.localMetricFlatBasis_eq_inner (I := I) e b h hy,
    DifferentialGeometry.Geometry.Connection.localMetricFlatBasis_eq_inner (I := I) e b g hy,
    e.symmL_continuousLinearMapAt (R := ℝ) hy]
  exact (hB y (e.symmL ℝ y v) (e.symmL ℝ y w)).symm

/-- The comparison endomorphism of two smooth metrics is a smooth section
of the actual hom bundle. -/
theorem metricComparison_contMDiff
    (g h : SmoothRiemannianMetric I M) :
    CMDiff ∞ (fun p => TotalSpace.mk' (E →L[ℝ] E)
      (E := fun p : M => TangentSpace I p →L[ℝ] TangentSpace I p)
      p (metricComparison g h p)) :=
  endomorphism_contMDiff_of_metricComparison_identity g h (metricComparison g h)
    (metricComparison_inner g h)

/-- A connection compatible with both metrics preserves their actual
comparison endomorphism. This follows by differentiating its metric
identity, rather than by assuming the endomorphism is parallel. -/
theorem metricComparison_isParallel_of_metricCompatible
    (g h : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (fun p : M => TangentSpace I p))
    (hg : DifferentialGeometry.Geometry.Connection.IsMetricCompatible cov g)
    (hh : DifferentialGeometry.Geometry.Connection.IsMetricCompatible cov h) :
    IsParallelEndomorphism cov (metricComparison g h) := by
  refine ⟨metricComparison_contMDiff g h, ?_⟩
  intro X Z _hX hZ
  have hBZ : CMDiff ∞ (T% (fun p => metricComparison g h p (Z p))) :=
    (metricComparison_contMDiff g h).clm_bundle_apply hZ
  ext p
  apply (metricFlatMap g p).injective
  ext w
  change g.inner p (cov (fun q => metricComparison g h q (Z q)) p (X p)) w =
    g.inner p (metricComparison g h p (cov Z p (X p))) w
  let W : (q : M) → TangentSpace I q := FiberBundle.extend E w
  have hWp : W p = w := FiberBundle.extend_apply_self E w
  have hW : MDiffAt (T% W) p := FiberBundle.mdifferentiableAt_extend I E w
  have hZp := hZ.mdifferentiable (by simp) p
  have hBZp := hBZ.mdifferentiable (by simp) p
  have hgder := hg.apply hBZp hW (X p)
  have hhder := hh.apply hZp hW (X p)
  have hfun :
      (fun q => g.inner q (metricComparison g h q (Z q)) (W q)) =
      (fun q => h.inner q (Z q) (W q)) := by
    funext q
    exact metricComparison_inner g h q (Z q) (W q)
  rw [hfun] at hgder
  have hder := hgder.symm.trans hhder
  rw [metricComparison_inner g h p (Z p) (cov W p (X p))] at hder
  have hinner :
      g.inner p (cov (fun q => metricComparison g h q (Z q)) p (X p)) (W p) =
      h.inner p (cov Z p (X p)) (W p) := add_right_cancel hder
  rw [hWp] at hinner
  exact hinner.trans (metricComparison_inner g h p (cov Z p (X p)) w).symm

/-- Equality of the two actual Levi-Civita connections implies parallelness
of the metric comparison endomorphism. -/
theorem metricComparison_isParallel_of_metricCov_eq
    (g h : SmoothRiemannianMetric I M)
    (hc : DifferentialGeometry.Geometry.Curvature.metricCov g =
      DifferentialGeometry.Geometry.Curvature.metricCov h) :
    IsParallelEndomorphism (DifferentialGeometry.Geometry.Curvature.metricCov g)
      (metricComparison g h) := by
  apply metricComparison_isParallel_of_metricCompatible g h
  · exact DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_isMetricCompatible g
  · rw [hc]
    exact DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_isMetricCompatible h

omit [FiniteDimensional ℝ E] in
/-- A scalar field occurring as a pointwise multiple of the metric pairing
with a smooth endomorphism field is automatically differentiable. No
self-adjointness, positivity of the endomorphism, or prior regularity of
the scalar field is assumed. -/
theorem mdifferentiable_of_pointwise_metric_ratio [Nontrivial E]
    (g : SmoothRiemannianMetric I M)
    (B : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p)
    (hB : CMDiff ∞ (fun p => TotalSpace.mk' (E →L[ℝ] E)
      (E := fun p : M => TangentSpace I p →L[ℝ] TangentSpace I p) p (B p)))
    (c : M → ℝ)
    (hc : ∀ (p : M) (v w : TangentSpace I p),
      g.inner p (B p v) w = c p * g.inner p v w) :
    MDifferentiable I 𝓘(ℝ, ℝ) c := by
  intro p
  let : Nontrivial (TangentSpace I p) :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) p).toEquiv.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace I p)
  let W : (q : M) → TangentSpace I q := FiberBundle.extend E v
  have hWp : W p = v := FiberBundle.extend_apply_self E v
  have hW : CMDiffAt ∞ (T% W) p := FiberBundle.contMDiffAt_extend I E v
  have hBW : CMDiffAt ∞ (T% (fun q => B q (W q))) p :=
    (hB p).clm_bundle_apply hW
  have hG : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun q => g.inner q (W q) (W q)) p :=
    (DifferentialGeometry.Geometry.Curvature.CovariantDerivative.metric_inner_contMDiffAt
      g hW hW le_rfl).mdifferentiableAt (by simp)
  have hH : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun q => g.inner q (B q (W q)) (W q)) p :=
    (DifferentialGeometry.Geometry.Curvature.CovariantDerivative.metric_inner_contMDiffAt
      g hBW hW le_rfl).mdifferentiableAt (by simp)
  have hG0 : g.inner p (W p) (W p) ≠ 0 := by
    rw [hWp]
    exact ne_of_gt (g.pos p v hv)
  refine (hH.div hG hG0).congr_of_eventuallyEq ?_
  filter_upwards [hG.continuousAt.eventually_ne hG0] with q hq
  exact (eq_div_iff hq).2 (hc q (W q) (W q)).symm

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry
