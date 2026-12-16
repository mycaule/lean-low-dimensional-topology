module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.SinyukovReduction
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.KahlerScalar

@[expose] public section

/-!
# Projective rigidity from a pure trace connection difference and its potential

This is the differential-geometric reduction of the projective rigidity
argument. The two metrics, Kähler structure, curvature, and Levi-Civita
connections are the actual geometric objects. The pure trace difference
and the smooth potential are explicit inputs; deriving those inputs from
preservation of unparameterized geodesics is a separate step.
-/

noncomputable section

open Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry

open SinyukovReduction

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] in
/-- If the actual pure trace connection difference vanishes, the source
connection preserves both actual metrics. Equality is only needed on
differentiable fields, as required by metric compatibility. -/
theorem metricCompatible_of_pureTrace_zero
    (g h : SmoothRiemannianMetric I M)
    (ψ : (p : M) → TangentSpace I p →ₗ[ℝ] ℝ)
    (htrace : HasPureTraceDifference g h ψ)
    (hψ : ∀ p, ψ p = 0) : IsMetricCompatible (metricCov g) h := by
  intro Y Z p hY hZ _hp v
  have hYeq : metricCov h Y p v = metricCov g Y p v := by
    simpa only [hψ p, Projective.pureTrace_apply, LinearMap.zero_apply,
      zero_smul, add_zero] using htrace hY v
  have hZeq : metricCov h Z p v = metricCov g Z p v := by
    simpa only [hψ p, Projective.pureTrace_apply, LinearMap.zero_apply,
      zero_smul, add_zero] using htrace hZ v
  rw [← hYeq, ← hZeq]
  exact (leviCivitaConnectionOfMetric_isMetricCompatible h).apply hY hZ v

/-- In real dimension greater than two, strict negative Kähler curvature
forces the projective one-form to vanish. Every Sinyukov input in this
proof is constructed from the two metrics and the supplied potential. -/
theorem psi_eq_zero_of_pureTrace_and_potential
    (g h : SmoothRiemannianMetric I M)
    (hdim : 2 < Module.finrank ℝ E)
    (J : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p)
    (hJ : IsKahlerMetric g J)
    (hneg : HasStrictlyNegativeSectionalCurvature g)
    (φ : M → ℝ) (ψ : (p : M) → TangentSpace I p →ₗ[ℝ] ℝ)
    (htrace : HasPureTraceDifference g h ψ)
    (hφ : CMDiff ∞ φ)
    (hpotential : ∀ (p : M) (v : TangentSpace I p), mvfderiv I φ p v = ψ p v) :
    ∀ p, ψ p = 0 := by
  let L := sinyukovL g h φ
  let Λ := sinyukovLambda g h φ ψ
  have hL := sinyukovL_contMDiff g h hφ
  have hΛ := sinyukovLambda_contMDiff g h ψ hφ hpotential
  have hSin := satisfiesSinyukovEquation g h φ ψ htrace hφ hpotential
  let Λs : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    ⟨Λ, hΛ⟩
  have hscalar : ∀ p, metricCov g (fun q => Λs q) p =
      sinyukovScalar g Λ p • ContinuousLinearMap.id ℝ (TangentSpace I p) := by
    intro p
    exact sinyukov_covariantDerivative_eq_scalar g hdim J hJ L hL Λ hΛ hSin p
  intro p
  have hzero : Λ p = 0 :=
    eq_zero_of_kahler_scalar_covariantDerivative_negative
      hdim g hJ hneg Λs (sinyukovScalar g Λ) hscalar p
  exact psi_eq_zero_of_lambda_eq_zero g h φ ψ p hzero

/-- A negatively curved Kähler metric of real dimension greater than two
is globally homothetic to every actual smooth Riemannian metric whose
connection differs by the supplied pure trace form with smooth potential.

The pure trace and potential inputs remain explicit. In particular this
theorem does not yet assert that geodesic preservation supplies them. -/
theorem homothetic_of_pureTrace_and_potential
    [I.Boundaryless] [ConnectedSpace M]
    (g h : SmoothRiemannianMetric I M)
    (hdim : 2 < Module.finrank ℝ E)
    (J : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p)
    (hJ : IsKahlerMetric g J)
    (hneg : HasStrictlyNegativeSectionalCurvature g)
    (φ : M → ℝ) (ψ : (p : M) → TangentSpace I p →ₗ[ℝ] ℝ)
    (htrace : HasPureTraceDifference g h ψ)
    (hφ : CMDiff ∞ φ)
    (hpotential : ∀ (p : M) (v : TangentSpace I p), mvfderiv I φ p v = ψ p v) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : M) (v w : TangentSpace I p),
      h.inner p v w = c * g.inner p v w := by
  let : Nontrivial E := Module.finrank_pos_iff.mp (lt_trans (by norm_num) hdim)
  have hψ := psi_eq_zero_of_pureTrace_and_potential
    g h hdim J hJ hneg φ ψ htrace hφ hpotential
  exact affine_negative_rigidity_of_common_compatible g h hneg
    (metricCompatible_of_pureTrace_zero g h ψ htrace hψ)

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry
