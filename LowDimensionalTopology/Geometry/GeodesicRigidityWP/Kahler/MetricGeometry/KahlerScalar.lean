module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.KahlerHessian
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.AffineRigidity
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Rigidity.KahlerCurvature
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Rigidity.CurvatureNullity

@[expose] public section

/-!
# Scalar covariant derivatives on a Kähler manifold

The scalar in `∇Λ = μ Id` is automatically differentiable. Actual curvature
and the Kähler symmetry then force its differential to vanish. This closes
the differential part following the pointwise Sinyukov contraction.
-/

noncomputable section

open Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Regularity of a scalar covariant derivative follows from the smooth
connection and smooth vector field; it is not an additional assumption. -/
theorem mdifferentiable_scalar_covariantDerivative [Nontrivial E]
    (g : SmoothRiemannianMetric I M)
    (Λ : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (μ : M → ℝ)
    (hΛ : ∀ p, metricCov g (fun q => Λ q) p =
      μ p • ContinuousLinearMap.id ℝ (TangentSpace I p)) :
    MDifferentiable I 𝓘(ℝ, ℝ) μ := by
  let hcov : (metricCov g).ContMDiffCovariantDerivative ∞ := by
    simpa only [metricCov] using
      DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_contMDiffCovariantDerivative g
  have hA := hcov.contMDiff.contMDiff (σ := fun q => Λ q)
    (by simpa using Λ.contMDiff.contMDiffOn)
  apply mdifferentiable_of_pointwise_metric_ratio g
    (fun p => metricCov g (fun q => Λ q) p)
    (by simpa only [contMDiffOn_univ] using hA) μ
  intro p v w
  rw [hΛ]
  simp only [smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]

section Hausdorff

variable [T2Space M]

/-- The scalar covariant-derivative equation gives an actual curvature
identity at each point, by using smooth extensions of the two tangent
vectors. -/
theorem riemannAt_of_scalar_covariantDerivative
    (g : SmoothRiemannianMetric I M)
    (Λ : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (μ : M → ℝ) (hμ : MDifferentiable I 𝓘(ℝ, ℝ) μ)
    (hΛ : ∀ p, metricCov g (fun q => Λ q) p =
      μ p • ContinuousLinearMap.id ℝ (TangentSpace I p))
    (p : M) (x y : TangentSpace I p) :
    riemannAt g p x y (Λ p) =
      mvfderiv I μ p x • y - mvfderiv I μ p y • x := by
  obtain ⟨X, _, hXp⟩ :=
    CovariantDerivative.exists_contMDiffSection_eventuallyEq_tangentConstAt (I := I) p x
  obtain ⟨Y, _, hYp⟩ :=
    CovariantDerivative.exists_contMDiffSection_eventuallyEq_tangentConstAt (I := I) p y
  have hT : (metricCov g).torsion = 0 := by
    funext q
    exact DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_isTorsionFree g q
  have hc := curvatureOnFields_of_scalar_covariantDerivative
    (metricCov g) hT μ (fun q => Λ q) hΛ
    (fun q => X q) (fun q => Y q) p X.mdifferentiableAt Y.mdifferentiableAt (hμ p)
  rw [← riemannAt_apply_smooth g X Y Λ p, hXp, hYp] at hc
  exact hc

/-- In real dimension greater than two the Kähler first-pair symmetry
forces the differential of the scalar covariant derivative to vanish. -/
theorem mvfderiv_eq_zero_of_kahler_scalar_covariantDerivative
    (hdim : 2 < Module.finrank ℝ E)
    (g : SmoothRiemannianMetric I M)
    {J : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p}
    (hJ : IsKahlerMetric g J)
    (Λ : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (μ : M → ℝ)
    (hΛ : ∀ p, metricCov g (fun q => Λ q) p =
      μ p • ContinuousLinearMap.id ℝ (TangentSpace I p))
    (p : M) : mvfderiv I μ p = 0 := by
  let : Nontrivial E := Module.finrank_pos_iff.mp (lt_trans (by norm_num) hdim)
  have hμ := mdifferentiable_scalar_covariantDerivative g Λ μ hΛ
  let core := metricInnerProductCore g p
  let : InnerProductSpace.Core ℝ (TangentSpace I p) := core
  let : NormedAddCommGroup (TangentSpace I p) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ (TangentSpace I p) :=
    @InnerProductSpace.ofCore ℝ (TangentSpace I p) _ _ _ core.toCore
  let j := isometryEquivOfSquareNegId (J p).toLinearMap (hJ.square p) (hJ.metric p)
  have hdim' : 2 < Module.finrank ℝ (TangentSpace I p) := hdim
  have hwedge (x y : TangentSpace I p) :
      mvfderiv I μ p x • y - mvfderiv I μ p y • x =
      mvfderiv I μ p (j x) • j y - mvfderiv I μ p (j y) • j x := by
    rw [← riemannAt_of_scalar_covariantDerivative g Λ μ hμ hΛ,
      ← riemannAt_of_scalar_covariantDerivative g Λ μ hμ hΛ]
    exact (hJ.riemannAt_firstPair p x y (Λ p)).symm
  have hzero := Rigidity.oneForm_eq_zero_of_complexStructure_wedge_identity
    hdim' j (hJ.square p) (mvfderiv I μ p).toLinearMap hwedge
  ext x
  exact congrArg (fun f : TangentSpace I p →ₗ[ℝ] ℝ => f x) hzero

/-- Strict negative curvature eliminates the vector field in the scalar
covariant-derivative equation. Neither constancy of `μ` nor connectedness
is assumed: its differential vanishes by the Kähler identity above. -/
theorem eq_zero_of_kahler_scalar_covariantDerivative_negative
    (hdim : 2 < Module.finrank ℝ E)
    (g : SmoothRiemannianMetric I M)
    {J : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p}
    (hJ : IsKahlerMetric g J) (hneg : HasStrictlyNegativeSectionalCurvature g)
    (Λ : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (μ : M → ℝ)
    (hΛ : ∀ p, metricCov g (fun q => Λ q) p =
      μ p • ContinuousLinearMap.id ℝ (TangentSpace I p))
    (p : M) : Λ p = 0 := by
  let : Nontrivial E := Module.finrank_pos_iff.mp (lt_trans (by norm_num) hdim)
  have hμ := mdifferentiable_scalar_covariantDerivative g Λ μ hΛ
  have hdμ := mvfderiv_eq_zero_of_kahler_scalar_covariantDerivative hdim g hJ Λ μ hΛ p
  have hnull (x y : TangentSpace I p) : riemannAt g p x y (Λ p) = 0 := by
    rw [riemannAt_of_scalar_covariantDerivative g Λ μ hμ hΛ, hdμ]
    simp
  let core := metricInnerProductCore g p
  let : InnerProductSpace.Core ℝ (TangentSpace I p) := core
  let : NormedAddCommGroup (TangentSpace I p) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ (TangentSpace I p) :=
    @InnerProductSpace.ofCore ℝ (TangentSpace I p) _ _ _ core.toCore
  apply LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Rigidity.eq_zero_of_curvature_nullity
    (E := TangentSpace I p) (Nat.le_of_lt hdim) (riemannAtLinear g p)
  · exact hneg p
  · exact hnull

/-- The scalar covariant derivative is one global constant on a connected
boundaryless Kähler manifold. The scalar's regularity is derived above. -/
theorem exists_constant_kahler_scalar_covariantDerivative
    [I.Boundaryless] [ConnectedSpace M]
    (hdim : 2 < Module.finrank ℝ E)
    (g : SmoothRiemannianMetric I M)
    {J : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p}
    (hJ : IsKahlerMetric g J)
    (Λ : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (μ : M → ℝ)
    (hΛ : ∀ p, metricCov g (fun q => Λ q) p =
      μ p • ContinuousLinearMap.id ℝ (TangentSpace I p)) :
    ∃ a : ℝ, ∀ p, metricCov g (fun q => Λ q) p =
      a • ContinuousLinearMap.id ℝ (TangentSpace I p) := by
  let : Nontrivial E := Module.finrank_pos_iff.mp (lt_trans (by norm_num) hdim)
  have hμ := mdifferentiable_scalar_covariantDerivative g Λ μ hΛ
  have hzero : ∀ p, mfderiv I 𝓘(ℝ, ℝ) μ p = 0 := by
    intro p
    ext v
    exact congrArg (fun f : TangentSpace I p →L[ℝ] ℝ => f v)
      (mvfderiv_eq_zero_of_kahler_scalar_covariantDerivative hdim g hJ Λ μ hΛ p)
  obtain ⟨a, ha⟩ :=
    (DifferentialGeometry.isLocallyConstant_of_mfderiv_eq_zero hμ hzero).exists_eq_const
  refine ⟨a, fun p => ?_⟩
  rw [hΛ, congrFun ha p]
  rfl

/-- The complete constant-scalar input follows from the genuine Sinyukov
PDE. No external Mikeš theorem, Hessian symmetry, or integrability identity
is assumed. Curvature negativity is not required for this input. -/
theorem sinyukov_covariantDerivative_eq_constant
    [I.Boundaryless] [ConnectedSpace M]
    (hdim : 2 < Module.finrank ℝ E)
    (g : SmoothRiemannianMetric I M)
    {J : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p}
    (hJ : IsKahlerMetric g J)
    (L : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p)
    (hL : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun p : M => TangentSpace I p →L[ℝ] TangentSpace I p) p (L p)))
    (Λ : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (hSin : SatisfiesSinyukovEquation (metricCov g) g L (fun p => Λ p)) :
    ∃ a : ℝ, ∀ p, metricCov g (fun q => Λ q) p =
      a • ContinuousLinearMap.id ℝ (TangentSpace I p) :=
  exists_constant_kahler_scalar_covariantDerivative hdim g hJ Λ
    (sinyukovScalar g (fun p => Λ p))
    (sinyukov_covariantDerivative_eq_scalar g hdim J hJ L hL
      (fun p => Λ p) Λ.contMDiff hSin)

end Hausdorff

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry
