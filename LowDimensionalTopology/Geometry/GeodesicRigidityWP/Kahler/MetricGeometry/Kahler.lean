module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.ParallelEndomorphism
public import LowDimensionalTopology.External.DifferentialGeometry.Geometry.Curvature.Metric.Defs

@[expose] public section

/-!
# Kähler metrics and the actual Levi–Civita curvature

The Kähler interface consists of a smooth parallel tangent endomorphism,
its square identity, and preservation of the given smooth Riemannian
metric. The curvature identities below follow from the actual covariant
derivative commutator and the proved Levi–Civita pair exchange identity.
Neither curvature commutation nor first-pair invariance is a structure
field or an additional geometric assumption.
-/

noncomputable section

open Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A differential-geometric Kähler structure for the actual metric:
an orthogonal complex structure parallel for its Levi–Civita connection.
Smoothness of `J` is included in `parallel.contMDiff`. -/
structure IsKahlerMetric (g : SmoothRiemannianMetric I M)
    (J : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p) : Prop where
  square : ∀ p v, J p (J p v) = -v
  metric : ∀ p v w, g.inner p (J p v) (J p w) = g.inner p v w
  parallel : IsParallelEndomorphism (metricCov g) J

/-- The actual curvature vector at a point, evaluated on local constant
extensions in a tangent-bundle trivialization. -/
def riemannAt (g : SmoothRiemannianMetric I M) (p : M)
    (x y z : TangentSpace I p) : TangentSpace I p :=
  connectionRiemannCurvatureField (metricCov g)
    (CovariantDerivative.tangentConstAt (I := I) p x)
    (CovariantDerivative.tangentConstAt (I := I) p y)
    (CovariantDerivative.tangentConstAt (I := I) p z) p

/-- The vector-valued curvature and the vendor's genuine covariant
four-tensor use the same ordering of arguments. -/
theorem metricRm04StandardAt_eq_inner_riemannAt
    (g : SmoothRiemannianMetric I M) (p : M) (x y z w : TangentSpace I p) :
    metricRm04StandardAt g p x y z w = g.inner p w (riemannAt g p x y z) := by
  exact CovariantDerivative.riemannCurvature04At_apply_const
    g (metricCov g) (metricCov_smooth g) x y z w

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- Nondegeneracy of the given metric, without introducing an unrelated
inner product instance on the tangent space. -/
theorem eq_of_metric_inner_right (g : SmoothRiemannianMetric I M) (p : M)
    {a b : TangentSpace I p} (h : ∀ w, g.inner p w a = g.inner p w b) : a = b := by
  apply metricFlatLinear_injective g p
  ext w
  change g.inner p a w = g.inner p b w
  rw [g.symm p a w, g.symm p b w]
  exact h w

/-- Additivity in the third curvature argument follows from the proved
multilinearity of the realized covariant curvature tensor. -/
theorem riemannAt_add_third (g : SmoothRiemannianMetric I M) (p : M)
    (x y z z' : TangentSpace I p) :
    riemannAt g p x y (z + z') = riemannAt g p x y z + riemannAt g p x y z' := by
  apply eq_of_metric_inner_right g p
  intro w
  rw [map_add]
  rw [← metricRm04StandardAt_eq_inner_riemannAt,
    ← metricRm04StandardAt_eq_inner_riemannAt, ← metricRm04StandardAt_eq_inner_riemannAt]
  have h := (metricRm04At g p).map_update_add (vec4 x y 0 w) (2 : Fin 4) z z'
  have hupdate (v : TangentSpace I p) :
      Function.update (vec4 x y 0 w) (2 : Fin 4) v = vec4 x y v w := by
    funext i
    fin_cases i <;> rfl
  rw [hupdate, hupdate, hupdate] at h
  exact h

/-- Homogeneity in the third curvature argument comes from the same
realized multilinear tensor. -/
theorem riemannAt_smul_third (g : SmoothRiemannianMetric I M) (p : M)
    (x y z : TangentSpace I p) (c : ℝ) :
    riemannAt g p x y (c • z) = c • riemannAt g p x y z := by
  apply eq_of_metric_inner_right g p
  intro w
  rw [map_smul]
  rw [← metricRm04StandardAt_eq_inner_riemannAt, ← metricRm04StandardAt_eq_inner_riemannAt]
  have h := (metricRm04At g p).map_update_smul (vec4 x y 0 w) (2 : Fin 4) c z
  have hupdate (v : TangentSpace I p) :
      Function.update (vec4 x y 0 w) (2 : Fin 4) v = vec4 x y v w := by
    funext i
    fin_cases i <;> rfl
  rw [hupdate, hupdate] at h
  change (metricRm04At g p) (vec4 x y (c • z) w) =
    c • (metricRm04At g p) (vec4 x y z w)
  simpa only [smul_eq_mul] using h

/-- The actual pointwise curvature, bundled linearly in its third argument
for use in the pointwise algebraic rigidity lemmas. -/
def riemannAtLinear (g : SmoothRiemannianMetric I M) (p : M)
    (x y : TangentSpace I p) : TangentSpace I p →ₗ[ℝ] TangentSpace I p where
  toFun := riemannAt g p x y
  map_add' := riemannAt_add_third g p x y
  map_smul' c z := riemannAt_smul_third g p x y z c

@[simp] theorem riemannAtLinear_apply (g : SmoothRiemannianMetric I M) (p : M)
    (x y z : TangentSpace I p) : riemannAtLinear g p x y z = riemannAt g p x y z := rfl

section Hausdorff

variable [T2Space M]

/-- The local-constant definition agrees with curvature on any smooth
extensions, using the already proved tensoriality of the vendor tensor. -/
theorem riemannAt_apply_smooth (g : SmoothRiemannianMetric I M)
    (X Y Z : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (p : M) :
    riemannAt g p (X p) (Y p) (Z p) =
      curvatureOnFields (metricCov g) (fun q => X q) (fun q => Y q) (fun q => Z q) p := by
  apply metricFlatLinear_injective g p
  ext w
  change g.inner p (riemannAt g p (X p) (Y p) (Z p)) w =
    g.inner p (curvatureOnFields (metricCov g) (fun q => X q)
      (fun q => Y q) (fun q => Z q) p) w
  rw [g.symm p (riemannAt g p (X p) (Y p) (Z p)) w,
    ← metricRm04StandardAt_eq_inner_riemannAt]
  obtain ⟨W, _, hWp⟩ :=
    CovariantDerivative.exists_contMDiffSection_eventuallyEq_tangentConstAt (I := I) p w
  have h := CovariantDerivative.riemannCurvature04At_apply_smooth
    g (metricCov g) (metricCov_smooth g) X Y Z W p
  rw [hWp] at h
  change metricRm04StandardAt g p (X p) (Y p) (Z p) w =
    g.inner p w (curvatureOnFields (metricCov g) (fun q => X q)
      (fun q => Y q) (fun q => Z q) p) at h
  rw [g.symm p (curvatureOnFields (metricCov g) (fun q => X q)
    (fun q => Y q) (fun q => Z q) p) w]
  exact h

/-- Every actual smooth parallel endomorphism commutes with the actual
pointwise Levi–Civita curvature. -/
theorem riemannAt_parallelEndomorphism
    {g : SmoothRiemannianMetric I M}
    {J : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p}
    (hJ : IsParallelEndomorphism (metricCov g) J)
    (p : M) (x y z : TangentSpace I p) :
    riemannAt g p x y (J p z) = J p (riemannAt g p x y z) := by
  let : (metricCov g).ContMDiffCovariantDerivative ∞ := by
    simpa only [metricCov] using
      DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_contMDiffCovariantDerivative g
  obtain ⟨X, _, hXp⟩ :=
    CovariantDerivative.exists_contMDiffSection_eventuallyEq_tangentConstAt (I := I) p x
  obtain ⟨Y, _, hYp⟩ :=
    CovariantDerivative.exists_contMDiffSection_eventuallyEq_tangentConstAt (I := I) p y
  obtain ⟨Z, _, hZp⟩ :=
    CovariantDerivative.exists_contMDiffSection_eventuallyEq_tangentConstAt (I := I) p z
  let JZ : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    ⟨fun q => J q (Z q), hJ.contMDiff_apply Z.contMDiff⟩
  have hcurv := congrFun
    (curvatureOnFields_parallelEndomorphism (metricCov g) J hJ
      X.contMDiff Y.contMDiff Z.contMDiff) p
  have hleft := riemannAt_apply_smooth g X Y JZ p
  have hright := riemannAt_apply_smooth g X Y Z p
  rw [hXp, hYp, hZp] at hright
  have hJZp : JZ p = J p z := by change J p (Z p) = _; rw [hZp]
  rw [hXp, hYp, hJZp] at hleft
  exact hleft.trans (hcurv.trans (congrArg (J p) hright.symm))

/-- The same commutation statement with curvature bundled linearly in its
third argument. -/
theorem riemannAtLinear_parallelEndomorphism
    {g : SmoothRiemannianMetric I M}
    {B : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p}
    (hB : IsParallelEndomorphism (metricCov g) B)
    (p : M) (x y z : TangentSpace I p) :
    riemannAtLinear g p x y (B p z) = B p (riemannAtLinear g p x y z) :=
  riemannAt_parallelEndomorphism hB p x y z

/-- Parallelness of the actual smooth complex structure implies
commutation with the actual pointwise Levi–Civita curvature. -/
theorem IsKahlerMetric.riemannAt_comm
    {g : SmoothRiemannianMetric I M}
    {J : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p}
    (hJ : IsKahlerMetric g J) (p : M) (x y z : TangentSpace I p) :
    riemannAt g p x y (J p z) = J p (riemannAt g p x y z) :=
  riemannAt_parallelEndomorphism hJ.parallel p x y z

/-- The actual Levi–Civita curvature has pair exchange, obtained from the
vendor's realized curvature section rather than an assumed symmetry. -/
theorem riemannAt_pairExchange (g : SmoothRiemannianMetric I M)
    (p : M) (x y z w : TangentSpace I p) :
    g.inner p (riemannAt g p x y z) w = g.inner p (riemannAt g p z w x) y := by
  let K := metricCurvatureSections g
  have h := DifferentialGeometry.Geometry.Connection.rm04PairSymmAt_of_leviCivita_realizes
    g (metricRm04 g) K.rm04Realizes
      (x := p) x y z w
  change metricRm04StandardAt g p x y z w = metricRm04StandardAt g p z w x y at h
  rw [metricRm04StandardAt_eq_inner_riemannAt,
    metricRm04StandardAt_eq_inner_riemannAt] at h
  simpa only [g.symm p] using h

/-- The Kähler symmetry in the first curvature pair is a consequence of
parallelness, metric preservation, and the actual pair exchange theorem. -/
theorem IsKahlerMetric.riemannAt_firstPair
    {g : SmoothRiemannianMetric I M}
    {J : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p}
    (hJ : IsKahlerMetric g J) (p : M) (x y z : TangentSpace I p) :
    riemannAt g p (J p x) (J p y) z = riemannAt g p x y z := by
  apply metricFlatLinear_injective g p
  ext w
  change g.inner p (riemannAt g p (J p x) (J p y) z) w =
    g.inner p (riemannAt g p x y z) w
  calc
    _ = g.inner p (riemannAt g p z w (J p x)) (J p y) :=
      riemannAt_pairExchange g p _ _ _ _
    _ = g.inner p (J p (riemannAt g p z w x)) (J p y) := by rw [hJ.riemannAt_comm]
    _ = g.inner p (riemannAt g p z w x) y := hJ.metric p _ _
    _ = _ := (riemannAt_pairExchange g p x y z w).symm

/-- First-pair Kähler invariance as an equality of actual curvature
endomorphisms. -/
theorem IsKahlerMetric.riemannAtLinear_firstPair
    {g : SmoothRiemannianMetric I M}
    {J : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p}
    (hJ : IsKahlerMetric g J) (p : M) (x y : TangentSpace I p) :
    riemannAtLinear g p (J p x) (J p y) = riemannAtLinear g p x y := by
  ext z
  exact hJ.riemannAt_firstPair p x y z

end Hausdorff

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry
