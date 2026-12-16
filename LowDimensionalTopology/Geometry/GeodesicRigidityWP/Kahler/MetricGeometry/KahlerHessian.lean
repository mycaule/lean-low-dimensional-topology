module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.MetricComparison
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.SinyukovTrace
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Rigidity.KahlerIntegrability

@[expose] public section

/-!
# The scalar covariant derivative in the Kähler Sinyukov equation

The pointwise bridge below equips a tangent space with the actual metric's
inner product, preserving its original additive and scalar structures.
The manifold theorem then obtains both self-adjointness and the
integrability tensor's Kähler invariance from the actual Sinyukov PDE.
-/

noncomputable section

open Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry

section ComplexStructure

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A linear square root of `-Id` is an equivalence with inverse `-J`.
This construction does not involve norms or a Riemannian metric. -/
def linearEquivOfSquareNegId (J : V →ₗ[ℝ] V) (hJ : ∀ x, J (J x) = -x) :
    V ≃ₗ[ℝ] V :=
  { J with
    invFun := fun x => -(J x)
    left_inv := by
      intro x
      change -(J (J x)) = x
      rw [hJ, neg_neg]
    right_inv := by
      intro x
      change J (-(J x)) = x
      rw [map_neg, hJ, neg_neg] }

@[simp] theorem linearEquivOfSquareNegId_apply
    (J : V →ₗ[ℝ] V) (hJ : ∀ x, J (J x) = -x) (x : V) :
    linearEquivOfSquareNegId J hJ x = J x := rfl

end ComplexStructure

/-- A complex structure preserving the given inner product is a linear
isometric equivalence. This works with a locally installed metric core. -/
def isometryEquivOfSquareNegId {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (J : V →ₗ[ℝ] V)
    (hJ : ∀ x, J (J x) = -x)
    (hinner : ∀ x y, inner ℝ (J x) (J y) = inner ℝ x y) : V ≃ₗᵢ[ℝ] V :=
  (linearEquivOfSquareNegId J hJ).isometryOfInner hinner

@[simp] theorem isometryEquivOfSquareNegId_apply
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (J : V →ₗ[ℝ] V) (hJ : ∀ x, J (J x) = -x)
    (hinner : ∀ x y, inner ℝ (J x) (J y) = inner ℝ x y) (x : V) :
    isometryEquivOfSquareNegId J hJ hinner x = J x := rfl

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The four-term integrability expression evaluated with the explicitly
given metric, rather than an unrelated tangent-space inner product. -/
def metricIntegrabilityTensor (g : SmoothRiemannianMetric I M) (p : M)
    (A : TangentSpace I p →ₗ[ℝ] TangentSpace I p)
    (x y z : TangentSpace I p) : TangentSpace I p :=
  g.inner p y z • A x + g.inner p (A x) z • y -
    g.inner p x z • A y - g.inner p (A y) z • x

/-- Pointwise transfer of the proved contraction theorem to an actual
metric tangent space. This is a metric/inner-product API bridge; the
manifold theorem below supplies its two tensor hypotheses from the PDE. -/
theorem metric_scalar_of_integrability
    (g : SmoothRiemannianMetric I M) (p : M)
    (hdim : 2 < Module.finrank ℝ E)
    (J A : TangentSpace I p →ₗ[ℝ] TangentSpace I p)
    (hJsquare : ∀ x, J (J x) = -x)
    (hJmetric : ∀ x y, g.inner p (J x) (J y) = g.inner p x y)
    (hA : ∀ x y, g.inner p (A x) y = g.inner p x (A y))
    (hinv : ∀ x y z,
      metricIntegrabilityTensor g p A (J x) (J y) z =
        metricIntegrabilityTensor g p A x y z) :
    A = (LinearMap.trace ℝ (TangentSpace I p) A /
      (Module.finrank ℝ E : ℝ)) • LinearMap.id := by
  let core := metricInnerProductCore g p
  let : InnerProductSpace.Core ℝ (TangentSpace I p) := core
  let : NormedAddCommGroup (TangentSpace I p) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ (TangentSpace I p) :=
    @InnerProductSpace.ofCore ℝ (TangentSpace I p) _ _ _ core.toCore
  have hinner (v w : TangentSpace I p) :
      inner ℝ v w = g.inner p v w := rfl
  let Ji : TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace I p :=
    isometryEquivOfSquareNegId J hJsquare hJmetric
  have hJi (x : TangentSpace I p) : Ji (Ji x) = -x := hJsquare x
  have hAsym : A.IsSymmetric := hA
  have hInv : ∀ x y z,
      Rigidity.KahlerIntegrability.integrabilityTensor A (Ji x) (Ji y) z =
        Rigidity.KahlerIntegrability.integrabilityTensor A x y z := by
    intro x y z
    exact hinv x y z
  exact Rigidity.KahlerIntegrability.scalar_of_integrability hdim Ji hJi A hAsym hInv

section Manifold

variable [CompleteSpace E] [T2Space M]

/-- The scalar is canonically the normalized trace of the actual
covariant derivative. Its smoothness and constancy are proved separately. -/
def sinyukovScalar (g : SmoothRiemannianMetric I M)
    (Λ : (p : M) → TangentSpace I p) (p : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I p) (metricCov g Λ p).toLinearMap /
    (Module.finrank ℝ E : ℝ)

/-- The actual Sinyukov PDE on a Kähler metric of real dimension greater
than two forces the covariant derivative of `Λ` to be a scalar multiple
of the identity at each point.

Self-adjointness comes from the trace of the actual integrability
commutator; first-pair invariance comes from the proved Levi-Civita
Kähler curvature identity. Neither is an added hypothesis here.
-/
theorem sinyukov_covariantDerivative_eq_scalar
    (g : SmoothRiemannianMetric I M)
    (hdim : 2 < Module.finrank ℝ E)
    (J : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p)
    (hJ : IsKahlerMetric g J)
    (L : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p)
    (hL : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun p : M => TangentSpace I p →L[ℝ] TangentSpace I p) p (L p)))
    (Λ : (p : M) → TangentSpace I p)
    (hΛ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Λ))
    (hSin : SatisfiesSinyukovEquation (metricCov g) g L Λ) (p : M) :
    metricCov g Λ p =
      sinyukovScalar g Λ p • ContinuousLinearMap.id ℝ (TangentSpace I p) := by
  let A := (metricCov g Λ p).toLinearMap
  have hA : ∀ x y, g.inner p (A x) y = g.inner p x (A y) :=
    sinyukov_covariantDerivative_symmetric g L hL Λ hΛ hSin p
  have hint (x y z : TangentSpace I p) :
      riemannAt g p x y (L p z) - L p (riemannAt g p x y z) =
        metricIntegrabilityTensor g p A x y z :=
    sinyukov_integrability_at g L hL Λ hΛ hSin p x y z
  have hinv (x y z : TangentSpace I p) :
      metricIntegrabilityTensor g p A (J p x) (J p y) z =
        metricIntegrabilityTensor g p A x y z := by
    calc
      _ = riemannAt g p (J p x) (J p y) (L p z) -
          L p (riemannAt g p (J p x) (J p y) z) := (hint _ _ _).symm
      _ = riemannAt g p x y (L p z) - L p (riemannAt g p x y z) := by
        rw [hJ.riemannAt_firstPair p x y (L p z), hJ.riemannAt_firstPair p x y z]
      _ = _ := hint x y z
  have hscalar := metric_scalar_of_integrability g p hdim (J p).toLinearMap A
    (hJ.square p) (hJ.metric p) hA hinv
  ext v
  exact LinearMap.congr_fun hscalar v

/-- Existential function form of the scalar Hessian conclusion. No
constancy or regularity of the scalar is included in this statement. -/
theorem exists_sinyukov_scalar
    (g : SmoothRiemannianMetric I M)
    (hdim : 2 < Module.finrank ℝ E)
    (J : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p)
    (hJ : IsKahlerMetric g J)
    (L : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p)
    (hL : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun p : M => TangentSpace I p →L[ℝ] TangentSpace I p) p (L p)))
    (Λ : (p : M) → TangentSpace I p)
    (hΛ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Λ))
    (hSin : SatisfiesSinyukovEquation (metricCov g) g L Λ) :
    ∃ μ : M → ℝ, ∀ p, metricCov g Λ p =
      μ p • ContinuousLinearMap.id ℝ (TangentSpace I p) :=
  ⟨sinyukovScalar g Λ, sinyukov_covariantDerivative_eq_scalar g hdim J hJ L hL Λ hΛ hSin⟩

end Manifold

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry
