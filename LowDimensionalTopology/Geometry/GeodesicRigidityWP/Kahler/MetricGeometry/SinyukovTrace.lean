module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.Kahler
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.SinyukovIntegrability

@[expose] public section

/-!
# Self-adjointness from the actual Sinyukov equation

The first-order Sinyukov PDE implies its curvature commutator equation.
Taking the endomorphism trace in the remaining vector argument proves
that `v ↦ ∇_v Λ` is self-adjoint for the actual Riemannian metric.
Indeed, a commutator has zero trace, while the four rank-one terms have
trace `2 (g(Hx,y) - g(x,Hy))`. No Hessian symmetry or closedness of a
one-form is an added hypothesis in the final theorem.
-/

noncomputable section

open Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [CompleteSpace E] in
/-- Tracing a four-term integrability commutator forces the endomorphism
in that tensor to be self-adjoint for the given metric. -/
theorem metric_symmetric_of_integrability_commutator
    (g : SmoothRiemannianMetric I M) (p : M)
    (L A : TangentSpace I p →ₗ[ℝ] TangentSpace I p)
    (R : TangentSpace I p → TangentSpace I p →
      TangentSpace I p →ₗ[ℝ] TangentSpace I p)
    (hint : ∀ x y z, R x y (L z) - L (R x y z) =
      g.inner p y z • A x + g.inner p (A x) z • y -
        g.inner p x z • A y - g.inner p (A y) z • x) :
    ∀ x y, g.inner p (A x) y = g.inner p x (A y) := by
  intro x y
  let T : TangentSpace I p →ₗ[ℝ] TangentSpace I p :=
    (g.inner p y).toLinearMap.smulRight (A x) +
      (g.inner p (A x)).toLinearMap.smulRight y -
      (g.inner p x).toLinearMap.smulRight (A y) -
      (g.inner p (A y)).toLinearMap.smulRight x
  have hmap : (R x y).comp L - L.comp (R x y) = T := by
    ext z
    exact hint x y z
  have htrace := congrArg (LinearMap.trace ℝ (TangentSpace I p)) hmap
  simp only [T, map_add, map_sub, LinearMap.trace_smulRight] at htrace
  rw [LinearMap.trace_comp_comm' L (R x y), sub_self] at htrace
  change 0 = g.inner p y (A x) + g.inner p (A x) y -
    g.inner p x (A y) - g.inner p (A y) x at htrace
  rw [g.symm p y (A x), g.symm p (A y) x] at htrace
  linarith

section Hausdorff

variable [T2Space M]

/-- The Sinyukov PDE gives its integrability equation for the actual
pointwise Levi–Civita curvature, on arbitrary tangent vectors. -/
theorem sinyukov_integrability_at
    (g : SmoothRiemannianMetric I M)
    (L : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p)
    (hL : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun p : M => TangentSpace I p →L[ℝ] TangentSpace I p) p (L p)))
    (Λ : (p : M) → TangentSpace I p)
    (hΛ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Λ))
    (hSin : SatisfiesSinyukovEquation (metricCov g) g L Λ)
    (p : M) (x y z : TangentSpace I p) :
    riemannAt g p x y (L p z) - L p (riemannAt g p x y z) =
      g.inner p y z • metricCov g Λ p x +
        g.inner p (metricCov g Λ p x) z • y -
        g.inner p x z • metricCov g Λ p y -
        g.inner p (metricCov g Λ p y) z • x := by
  let : (metricCov g).ContMDiffCovariantDerivative ∞ := by
    simpa only [metricCov] using
      leviCivitaConnectionOfMetric_contMDiffCovariantDerivative g
  have htor : (metricCov g).torsion = 0 := by
    funext q
    exact leviCivitaConnectionOfMetric_isTorsionFree g q
  have hmetric : IsMetricCompatible (metricCov g) g :=
    leviCivitaConnectionOfMetric_isMetricCompatible g
  obtain ⟨X, _, hXp⟩ :=
    CovariantDerivative.exists_contMDiffSection_eventuallyEq_tangentConstAt (I := I) p x
  obtain ⟨Y, _, hYp⟩ :=
    CovariantDerivative.exists_contMDiffSection_eventuallyEq_tangentConstAt (I := I) p y
  obtain ⟨Z, _, hZp⟩ :=
    CovariantDerivative.exists_contMDiffSection_eventuallyEq_tangentConstAt (I := I) p z
  let LZ : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    ⟨endomorphismApply L (fun q => Z q), fun q => (hL q).clm_bundle_apply (Z.contMDiff q)⟩
  have h := sinyukov_integrability (metricCov g) htor g hmetric L hL
    Λ (fun q => X q) (fun q => Y q) (fun q => Z q)
    hΛ X.contMDiff Y.contMDiff Z.contMDiff hSin p
  have hleft := riemannAt_apply_smooth g X Y LZ p
  have hright := riemannAt_apply_smooth g X Y Z p
  change riemannAt g p (X p) (Y p) (L p (Z p)) =
    curvatureOnFields (metricCov g) (fun q => X q) (fun q => Y q)
      (endomorphismApply L (fun q => Z q)) p at hleft
  rw [← hleft, ← hright, hXp, hYp, hZp] at h
  exact h

/-- The actual first-order Sinyukov equation forces `∇Λ` to be
self-adjoint for the actual metric. This closes the symmetry prerequisite
of the pointwise Mikeš contraction without assuming the conclusion. -/
theorem sinyukov_covariantDerivative_symmetric
    (g : SmoothRiemannianMetric I M)
    (L : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p)
    (hL : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun p : M => TangentSpace I p →L[ℝ] TangentSpace I p) p (L p)))
    (Λ : (p : M) → TangentSpace I p)
    (hΛ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Λ))
    (hSin : SatisfiesSinyukovEquation (metricCov g) g L Λ)
    (p : M) (x y : TangentSpace I p) :
    g.inner p (metricCov g Λ p x) y = g.inner p x (metricCov g Λ p y) := by
  exact metric_symmetric_of_integrability_commutator g p (L p).toLinearMap
    (metricCov g Λ p).toLinearMap (riemannAtLinear g p)
    (sinyukov_integrability_at g L hL Λ hΛ hSin p) x y

end Hausdorff

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry
