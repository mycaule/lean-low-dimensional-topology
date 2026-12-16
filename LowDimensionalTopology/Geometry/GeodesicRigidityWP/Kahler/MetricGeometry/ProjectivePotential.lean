module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.MetricComparison
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.SinyukovReduction
public import LowDimensionalTopology.External.DifferentialGeometry.Analysis.Integration.Measure.Jacobian.Derivative
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-!
# The global determinant potential of two actual Riemannian metrics

The comparison endomorphism is constructed from the metric dualities.
Its determinant is positive and smooth on the manifold. Consequently its
logarithm defines a global smooth scalar function without choosing charts
or an orientation. When the actual Levi–Civita connection difference is
pure trace, metric compatibility and Jacobi's formula prove that the
differential of the normalized logarithm is precisely the projective
one-form. Its exactness is a conclusion, not an additional assumption.
-/

noncomputable section

open Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology BigOperators

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.ProjectivePotential

section Determinant

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The determinant of a continuous endomorphism is smooth, by its finite
matrix polynomial in an arbitrary basis. -/
theorem contDiff_det_continuousLinearMap {n : ℕ∞ω} :
    ContDiff ℝ n (fun A : F →L[ℝ] F => LinearMap.det A.toLinearMap) := by
  classical
  let b := Module.finBasis ℝ F
  have heq : (fun A : F →L[ℝ] F => LinearMap.det A.toLinearMap) =
      fun A => ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ F)),
        (Equiv.Perm.sign σ : ℝ) * ∏ i, b.coord (σ i) (A (b i)) := by
    funext A
    rw [← LinearMap.det_toMatrix b, Matrix.det_apply]
    simp [LinearMap.toMatrix_apply, Module.Basis.coord_apply, Units.smul_def]
  rw [heq]
  apply ContDiff.sum
  intro σ _
  apply ContDiff.mul contDiff_const
  apply contDiff_prod
  intro i _
  exact (b.coord (σ i)).toContinuousLinearMap.contDiff.comp
    (contDiff_id.clm_apply contDiff_const)

end Determinant

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Jacobi's determinant derivative for an actual matrix of scalar
functions on a manifold, proved by the manifold product and sum rules. -/
theorem mvfderiv_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : M → Matrix ι ι ℝ) {p : M}
    (hG : ∀ i j, MDiffAt (fun q => G q i j) p) (v : TangentSpace I p) :
    mvfderiv I (fun q => (G q).det) p v =
      Matrix.trace ((G p).adjugate *
        Matrix.of (fun i j => mvfderiv I (fun q => G q i j) p v)) := by
  classical
  have hprod (σ : Equiv.Perm ι) := HasMFDerivAt.prod
    (t := Finset.univ) (fun i _ => (hG (σ i) i).hasMFDerivAt)
  have hterm (σ : Equiv.Perm ι) := (hprod σ).const_smul
    (((Equiv.Perm.sign σ : ℤ) : ℝ))
  have hsum := HasMFDerivAt.sum (t := Finset.univ) (fun σ _ => hterm σ)
  have heq : (fun q => (G q).det) = fun q =>
      ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, G q (σ i) i := by
    funext q
    rw [Matrix.det_apply]
    simp [Units.smul_def]
  rw [heq]
  have h := congrArg (fun A => A v) hsum.mfderiv
  have hfun :
      (∑ σ : Equiv.Perm ι, (((Equiv.Perm.sign σ : ℤ) : ℝ)) •
        ∏ i, (fun q : M => G q (σ i) i)) =
      fun q => ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, G q (σ i) i := by
    ext q
    simp only [Finset.sum_apply, Pi.smul_apply, Finset.prod_apply, smul_eq_mul]
  rw [hfun] at h
  simp only [sum_apply, smul_apply, smul_eq_mul] at h
  change (mfderiv I 𝓘(ℝ) (fun q =>
      ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, G q (σ i) i) p) v = _
  rw [h]
  exact DifferentialGeometry.Integral.Measure.perm_sum_eq_trace_adjugate_mul
    (n := ι) (G p) (Matrix.of fun i j => mvfderiv I (fun q => G q i j) p v)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Differentiability of the determinant follows from differentiability
of the finitely many scalar entries. -/
theorem mdifferentiableAt_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : M → Matrix ι ι ℝ) {p : M}
    (hG : ∀ i j, MDiffAt (fun q => G q i j) p) :
    MDiffAt (fun q => (G q).det) p := by
  have heq : (fun q => (G q).det) =
      ∑ σ : Equiv.Perm ι, (((Equiv.Perm.sign σ : ℤ) : ℝ)) •
        ∏ i, (fun q : M => G q (σ i) i) := by
    ext q
    simp [Matrix.det_apply, Finset.sum_apply, Finset.prod_apply, Units.smul_def,
      Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact MDifferentiableAt.sum fun σ _ =>
    (MDifferentiableAt.prod fun i _ => hG (σ i) i).const_smul _

/-- Determinants of smooth sections of the actual tangent endomorphism
bundle are smooth. Conjugation invariance removes the trivialization. -/
theorem contMDiffAt_endomorphism_det
    (A : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p) {p : M}
    {n : ℕ∞ω}
    (hA : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun q => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun q : M => TangentSpace I q →L[ℝ] TangentSpace I q) q (A q)) p) :
    ContMDiffAt I 𝓘(ℝ) n
      (fun q => LinearMap.det (A q).toLinearMap) p := by
  have hcoord := (contMDiffAt_hom_bundle
    (f := fun q => TotalSpace.mk' (E →L[ℝ] E)
      (E := fun q : M => TangentSpace I q →L[ℝ] TangentSpace I q) q (A q))).mp hA
  have hsmooth :=
    (contDiff_det_continuousLinearMap (F := E) (n := n)).comp_contMDiffAt hcoord.2
  apply hsmooth.congr_of_eventuallyEq
  have hxbase : p ∈ (trivializationAt E (TangentSpace I) p).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) p
  filter_upwards [hcoord.1.continuousAt
    ((trivializationAt E (TangentSpace I) p).open_baseSet.mem_nhds hxbase)] with q hq
  change LinearMap.det (A q).toLinearMap =
    LinearMap.det (ContinuousLinearMap.inCoordinates
      E (TangentSpace I) E (TangentSpace I) p q p q (A q)).toLinearMap
  rw [ContinuousLinearMap.inCoordinates_eq hq hq]
  let e := (trivializationAt E (TangentSpace I) p).continuousLinearEquivAt ℝ q hq
  exact (LinearMap.det_conj (A q).toLinearMap e.toLinearEquiv).symm

section Gram

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual metric Gram matrix in a tangent-space basis. -/
def gramMatrix (g : SmoothRiemannianMetric I M) (p : M)
    (b : Module.Basis ι ℝ (TangentSpace I p)) : Matrix ι ι ℝ :=
  Matrix.of fun i j => g.inner p (b i) (b j)

omit [FiniteDimensional ℝ E] in
theorem gramMatrix_mul_toMatrix (g : SmoothRiemannianMetric I M) (p : M)
    (b : Module.Basis ι ℝ (TangentSpace I p))
    (A : TangentSpace I p →ₗ[ℝ] TangentSpace I p) (i j : ι) :
    (gramMatrix g p b * LinearMap.toMatrix b b A) i j = g.inner p (b i) (A (b j)) := by
  calc
    _ = g.inner p (b i) (∑ k, b.repr (A (b j)) k • b k) := by
      simp only [gramMatrix, Matrix.of_apply, Matrix.mul_apply, LinearMap.toMatrix_apply,
        map_sum, map_smul, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [b.sum_repr]

omit [FiniteDimensional ℝ E] in
theorem transpose_toMatrix_mul_gramMatrix (g : SmoothRiemannianMetric I M) (p : M)
    (b : Module.Basis ι ℝ (TangentSpace I p))
    (A : TangentSpace I p →ₗ[ℝ] TangentSpace I p) (i j : ι) :
    ((LinearMap.toMatrix b b A).transpose * gramMatrix g p b) i j =
      g.inner p (A (b i)) (b j) := by
  calc
    _ = g.inner p (∑ k, b.repr (A (b i)) k • b k) (b j) := by
      simp only [gramMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
        LinearMap.toMatrix_apply, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    _ = _ := by rw [b.sum_repr]

/-- Determinants of the two actual Gram matrices differ by the intrinsic
comparison determinant. -/
theorem gramMatrix_det_comparison (g h : SmoothRiemannianMetric I M) (p : M)
    (b : Module.Basis ι ℝ (TangentSpace I p)) :
    (gramMatrix g p b).det * LinearMap.det (metricComparison g h p).toLinearMap =
      (gramMatrix h p b).det := by
  have hmul : gramMatrix g p b *
      LinearMap.toMatrix b b (metricComparison g h p).toLinearMap = gramMatrix h p b := by
    ext i j
    rw [gramMatrix_mul_toMatrix]
    change g.inner p (b i) (metricComparison g h p (b j)) = h.inner p (b i) (b j)
    rw [g.symm p (b i), metricComparison_inner, h.symm p (b j)]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, LinearMap.det_toMatrix] at hdet
  exact hdet

omit [FiniteDimensional ℝ E] in
/-- A Gram determinant of a positive-definite actual metric is positive
in every tangent-space basis. -/
theorem gramMatrix_det_pos (g : SmoothRiemannianMetric I M) (p : M)
    (b : Module.Basis ι ℝ (TangentSpace I p)) : 0 < (gramMatrix g p b).det := by
  let B : LinearMap.BilinForm ℝ (TangentSpace I p) :=
    DifferentialGeometry.Geometry.Operator.metricFlatLinear g p
  have hsymm : LinearMap.BilinForm.IsSymm B := ⟨fun v w => g.symm p v w⟩
  have hpos : (LinearMap.BilinMap.toQuadraticMap B).PosDef := by
    intro v hv
    exact g.pos p v hv
  have hmatrix := (LinearMap.BilinForm.posDef_toQuadraticMap_iff_matrix b B hsymm).mp hpos
  have heq : (LinearMap.BilinForm.toMatrix b B) = gramMatrix g p b := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  rw [← heq]
  exact hmatrix.det_pos

/-- The algebraic Jacobi contraction of a metric-compatible Gram
derivative is twice the determinant times the connection trace. -/
theorem trace_adjugate_gramDerivative (G A : Matrix ι ι ℝ) :
    Matrix.trace (G.adjugate * (A.transpose * G + G * A)) =
      2 * G.det * Matrix.trace A := by
  rw [Matrix.mul_add, Matrix.trace_add]
  have hfirst : Matrix.trace (G.adjugate * (A.transpose * G)) = G.det * Matrix.trace A := by
    rw [Matrix.trace_mul_cycle', ← Matrix.mul_assoc, Matrix.mul_adjugate,
      Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_transpose]
    rfl
  have hsecond : Matrix.trace (G.adjugate * (G * A)) = G.det * Matrix.trace A := by
    rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul]
    rfl
  rw [hfirst, hsecond]
  ring

end Gram

omit [FiniteDimensional ℝ E] in
/-- Evaluation of the actual smooth metric on differentiable tangent
fields is differentiable. -/
theorem metric_inner_mdifferentiableAt
    (g : SmoothRiemannianMetric I M)
    {X Y : (q : M) → TangentSpace I q} {p : M}
    (hX : MDiffAt (T% X) p) (hY : MDiffAt (T% Y) p) :
    MDiffAt (fun q => g.inner q (X q) (Y q)) p := by
  have hg := g.contMDiff.mdifferentiableAt (x := p) (by simp)
  have htotal : MDifferentiableAt I (I.prod 𝓘(ℝ, ℝ))
      (fun q => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q
        (g.inner q (X q) (Y q))) p :=
    MDifferentiableAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E) hg hX hY
  rw [mdifferentiableAt_totalSpace] at htotal
  exact htotal.2

omit [FiniteDimensional ℝ E] in
/-- The determinant of a metric Gram matrix in an actual differentiable
frame has derivative twice its determinant times the connection trace.
Both the frame derivative and metric derivative are the genuine manifold
and covariant derivatives. -/
theorem mvfderiv_frameGram_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hmetric : DifferentialGeometry.Geometry.Connection.IsMetricCompatible cov g)
    (Y : ι → (q : M) → TangentSpace I q) {p : M}
    (hY : ∀ i, MDiffAt (T% (Y i)) p)
    (b : Module.Basis ι ℝ (TangentSpace I p)) (hb : ∀ i, b i = Y i p)
    (v : TangentSpace I p) :
    mvfderiv I (fun q => (Matrix.of fun i j => g.inner q (Y i q) (Y j q)).det) p v =
      2 * (gramMatrix g p b).det *
        LinearMap.trace ℝ (TangentSpace I p) (b.constr ℝ fun i => cov (Y i) p v) := by
  let G : M → Matrix ι ι ℝ := fun q => Matrix.of fun i j => g.inner q (Y i q) (Y j q)
  let A : TangentSpace I p →ₗ[ℝ] TangentSpace I p := b.constr ℝ fun i => cov (Y i) p v
  have hA (i : ι) : A (b i) = cov (Y i) p v := by simp [A]
  have hG (i j : ι) : MDiffAt (fun q => G q i j) p :=
    metric_inner_mdifferentiableAt g (hY i) (hY j)
  have hGp : G p = gramMatrix g p b := by
    ext i j
    change g.inner p (Y i p) (Y j p) = g.inner p (b i) (b j)
    rw [hb, hb]
  have hD : (Matrix.of fun i j => mvfderiv I (fun q => G q i j) p v) =
      (LinearMap.toMatrix b b A).transpose * gramMatrix g p b +
        gramMatrix g p b * LinearMap.toMatrix b b A := by
    ext i j
    rw [Matrix.add_apply, transpose_toMatrix_mul_gramMatrix, gramMatrix_mul_toMatrix]
    change mvfderiv I (fun q => g.inner q (Y i q) (Y j q)) p v = _
    rw [hmetric.mvfderiv_inner v (hY i) (hY j), hA, hA, hb, hb]
  change mvfderiv I (fun q => (G q).det) p v = _
  rw [mvfderiv_matrix_det G hG v, hGp, hD, trace_adjugate_gramDerivative,
    ← LinearMap.trace_eq_matrix_trace ℝ b A]

/-- The intrinsic determinant of `g♯ ∘ h♭`. -/
def comparisonDeterminant (g h : SmoothRiemannianMetric I M) (p : M) : ℝ :=
  LinearMap.det (metricComparison g h p).toLinearMap

/-- Positive-definiteness of the two actual metrics makes every
eigenvalue of the comparison endomorphism strictly positive. -/
theorem comparisonDeterminant_pos (g h : SmoothRiemannianMetric I M) (p : M) :
    0 < comparisonDeterminant g h p := by
  classical
  let core := metricInnerProductCore g p
  let : InnerProductSpace.Core ℝ (TangentSpace I p) := core
  let : NormedAddCommGroup (TangentSpace I p) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ (TangentSpace I p) :=
    @InnerProductSpace.ofCore ℝ (TangentSpace I p) _ _ _ core.toCore
  let B := (metricComparison g h p).toLinearMap
  have hB : B.IsSymmetric := metricComparison_self_adjoint g h p
  let n := Module.finrank ℝ (TangentSpace I p)
  have heigen (i : Fin n) : 0 < hB.eigenvalues (n := n) rfl i := by
    let v := hB.eigenvectorBasis (n := n) rfl i
    have hv : v ≠ 0 := (hB.eigenvectorBasis rfl).orthonormal.ne_zero i
    have hpos : 0 < inner ℝ (B v) v := metricComparison_pos g h p v hv
    rw [hB.apply_eigenvectorBasis rfl i, real_inner_smul_left] at hpos
    exact (mul_pos_iff_of_pos_right (real_inner_self_pos.mpr hv)).mp hpos
  change 0 < LinearMap.det B
  rw [hB.det_eq_prod_eigenvalues (n := n) rfl]
  exact Finset.prod_pos fun i _ => heigen i

/-- The intrinsic positive determinant is a smooth global function. -/
theorem comparisonDeterminant_contMDiff (g h : SmoothRiemannianMetric I M) :
    CMDiff ∞ (comparisonDeterminant g h) := by
  intro p
  exact contMDiffAt_endomorphism_det (metricComparison g h) (metricComparison_contMDiff g h p)

/-- The globally defined determinant potential, with the normalization
corresponding to `∇ʰ = ∇ᵍ + ψ ⊗ Id + Id ⊗ ψ`. -/
def potential (g h : SmoothRiemannianMetric I M) (p : M) : ℝ :=
  Real.log (comparisonDeterminant g h p) / (2 * ((Module.finrank ℝ E : ℝ) + 1))

/-- The determinant potential is actually smooth on the whole manifold.
This assertion has no unproved determinant regularity input. -/
theorem potential_contMDiff (g h : SmoothRiemannianMetric I M) :
    CMDiff ∞ (potential g h) := by
  intro p
  have hlog : CMDiffAt ∞ (fun q => Real.log (comparisonDeterminant g h q)) p :=
    (Real.contDiffAt_log.mpr (ne_of_gt (comparisonDeterminant_pos g h p))).contMDiffAt.comp p
      (comparisonDeterminant_contMDiff g h p)
  change CMDiffAt ∞ (fun q =>
    Real.log (comparisonDeterminant g h q) / (2 * ((Module.finrank ℝ E : ℝ) + 1))) p
  simp only [div_eq_mul_inv]
  exact hlog.mul contMDiffAt_const

variable [CompleteSpace E]

/-- The genuine connection difference formula determines the logarithmic
derivative of the actual metric comparison determinant. -/
theorem comparisonDeterminant_mvfderiv
    (g h : SmoothRiemannianMetric I M)
    (ψ : (p : M) → TangentSpace I p →ₗ[ℝ] ℝ)
    (htrace : SinyukovReduction.HasPureTraceDifference g h ψ)
    (p : M) (v : TangentSpace I p) :
    mvfderiv I (comparisonDeterminant g h) p v =
      2 * ((Module.finrank ℝ E : ℝ) + 1) * ψ p v * comparisonDeterminant g h p := by
  classical
  let e := trivializationAt E (TangentSpace I) p
  let b₀ := Module.finBasis ℝ E
  let frame := e.isLocalFrameOn_localFrame_baseSet I (∞ : WithTop ℕ∞) b₀
  have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) p
  let b := frame.toBasisAt hp
  let Y := e.localFrame b₀
  have hb (i : Fin (Module.finrank ℝ E)) : b i = Y i p := frame.toBasisAt_coe hp i
  have hY (i : Fin (Module.finrank ℝ E)) : MDiffAt (T% (Y i)) p :=
    (frame.contMDiffAt e.open_baseSet hp i).mdifferentiableAt (by simp)
  let Fg : M → ℝ := fun q => (Matrix.of fun i j => g.inner q (Y i q) (Y j q)).det
  let Fh : M → ℝ := fun q => (Matrix.of fun i j => h.inner q (Y i q) (Y j q)).det
  have hFg : MDiffAt Fg p := mdifferentiableAt_matrix_det _ fun i j =>
    metric_inner_mdifferentiableAt g (hY i) (hY j)
  have hDet : MDiffAt (comparisonDeterminant g h) p :=
    (comparisonDeterminant_contMDiff g h p).mdifferentiableAt (by simp)
  have hGval : Fg p = (gramMatrix g p b).det := by
    change (Matrix.of fun i j => g.inner p (Y i p) (Y j p)).det = _
    apply congrArg Matrix.det
    ext i j
    change g.inner p (Y i p) (Y j p) = g.inner p (b i) (b j)
    rw [hb, hb]
  have hHval : Fh p = (gramMatrix h p b).det := by
    change (Matrix.of fun i j => h.inner p (Y i p) (Y j p)).det = _
    apply congrArg Matrix.det
    ext i j
    change h.inner p (Y i p) (Y j p) = h.inner p (b i) (b j)
    rw [hb, hb]
  have hprod : (fun q => Fg q * comparisonDeterminant g h q) =ᶠ[𝓝 p] Fh := by
    filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
    have hd := gramMatrix_det_comparison g h q (frame.toBasisAt hq)
    simpa only [gramMatrix, IsLocalFrameOn.toBasisAt_coe, comparisonDeterminant, Fg, Fh, Y]
      using hd
  have hprodp : Fg p * comparisonDeterminant g h p = Fh p := hprod.eq_of_nhds
  let Ag : TangentSpace I p →ₗ[ℝ] TangentSpace I p :=
    b.constr ℝ fun i => metricCov g (Y i) p v
  let Ah : TangentSpace I p →ₗ[ℝ] TangentSpace I p :=
    b.constr ℝ fun i => metricCov h (Y i) p v
  have hAg (i : Fin (Module.finrank ℝ E)) : Ag (b i) = metricCov g (Y i) p v := by
    simp [Ag]
  have hAh (i : Fin (Module.finrank ℝ E)) : Ah (b i) = metricCov h (Y i) p v := by
    simp [Ah]
  have hdiff : Ah - Ag = LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Projective.pureTrace (ψ p) v := by
    apply b.ext
    intro i
    rw [LinearMap.sub_apply, hAh, hAg]
    have ht := htrace (hY i) v
    rw [ht, ← hb i]
    abel
  have htr := congrArg (LinearMap.trace ℝ (TangentSpace I p)) hdiff
  rw [map_sub, LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Projective.trace_pureTrace] at htr
  change LinearMap.trace ℝ (TangentSpace I p) Ah -
      LinearMap.trace ℝ (TangentSpace I p) Ag =
    ((Module.finrank ℝ E : ℝ) + 1) * ψ p v at htr
  have htrAh : LinearMap.trace ℝ (TangentSpace I p) Ah =
      LinearMap.trace ℝ (TangentSpace I p) Ag +
        ((Module.finrank ℝ E : ℝ) + 1) * ψ p v := by linarith
  have hmetricg : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (metricCov g) g :=
    DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_isMetricCompatible g
  have hmetrich : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (metricCov h) h :=
    DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_isMetricCompatible h
  have hdg := mvfderiv_frameGram_det g (metricCov g) hmetricg Y hY b hb v
  have hdh := mvfderiv_frameGram_det h (metricCov h) hmetrich Y hY b hb v
  change mvfderiv I Fg p v = 2 * (gramMatrix g p b).det *
    LinearMap.trace ℝ (TangentSpace I p) Ag at hdg
  change mvfderiv I Fh p v = 2 * (gramMatrix h p b).det *
    LinearMap.trace ℝ (TangentSpace I p) Ah at hdh
  rw [← hGval] at hdg
  rw [← hHval] at hdh
  have hmf := Filter.EventuallyEq.mfderiv_eq (I := I) (I' := 𝓘(ℝ)) hprod
  rw [hprodp] at hmf
  have hd := congrArg (fun A => A v) hmf
  change mvfderiv I (fun q => Fg q * comparisonDeterminant g h q) p v =
    mvfderiv I Fh p v at hd
  rw [mvfderiv_mul_at v hFg hDet, hdg, hdh, htrAh, ← hprodp] at hd
  have hz : Fg p * (mvfderiv I (comparisonDeterminant g h) p v -
      2 * ((Module.finrank ℝ E : ℝ) + 1) * ψ p v * comparisonDeterminant g h p) = 0 := by
    calc
      _ = (Fg p * mvfderiv I (comparisonDeterminant g h) p v +
          comparisonDeterminant g h p *
            (2 * Fg p * LinearMap.trace ℝ (TangentSpace I p) Ag)) -
          2 * (Fg p * comparisonDeterminant g h p) *
            (LinearMap.trace ℝ (TangentSpace I p) Ag +
              ((Module.finrank ℝ E : ℝ) + 1) * ψ p v) := by ring
      _ = 0 := sub_eq_zero.mpr hd
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt (hGval ▸ gramMatrix_det_pos g p b))

/-- The global smooth determinant potential has precisely the projective
one-form as its actual manifold differential. -/
theorem potential_mvfderiv
    (g h : SmoothRiemannianMetric I M)
    (ψ : (p : M) → TangentSpace I p →ₗ[ℝ] ℝ)
    (htrace : SinyukovReduction.HasPureTraceDifference g h ψ)
    (p : M) (v : TangentSpace I p) :
    mvfderiv I (potential g h) p v = ψ p v := by
  have hdet := (comparisonDeterminant_contMDiff g h p).mdifferentiableAt (by simp)
  have hnonzero := ne_of_gt (comparisonDeterminant_pos g h p)
  have hlog := Real.hasDerivAt_log hnonzero
  have hcomp : mvfderiv I (fun q => Real.log (comparisonDeterminant g h q)) p v =
      (comparisonDeterminant g h p)⁻¹ * mvfderiv I (comparisonDeterminant g h) p v := by
    change mvfderiv I (Real.log ∘ comparisonDeterminant g h) p v = _
    rw [mvfderiv_comp_apply p hlog.differentiableAt.mdifferentiableAt hdet,
      mvfderiv_eq_fderiv, hlog.hasFDerivAt.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul]
    change mvfderiv I (comparisonDeterminant g h) p v *
      (comparisonDeterminant g h p)⁻¹ = _
    ring
  have hlogdiff : MDiffAt (fun q => Real.log (comparisonDeterminant g h q)) p :=
    hlog.differentiableAt.mdifferentiableAt.comp p hdet
  change mvfderiv I (fun q => Real.log (comparisonDeterminant g h q) /
    (2 * ((Module.finrank ℝ E : ℝ) + 1))) p v = _
  simp only [div_eq_mul_inv]
  rw [mvfderiv_mul_at v hlogdiff mdifferentiableAt_const, mvfderiv_const]
  rw [hcomp, comparisonDeterminant_mvfderiv g h ψ htrace p v]
  have hn : ((Module.finrank ℝ E : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hn, hnonzero]
  simp only [zero_apply, mul_zero, zero_add]

/-- Existence of a genuine global smooth potential for the one-form
arising from a pure-trace difference of the two metric connections. -/
theorem exists_smooth_potential
    (g h : SmoothRiemannianMetric I M)
    (ψ : (p : M) → TangentSpace I p →ₗ[ℝ] ℝ)
    (htrace : SinyukovReduction.HasPureTraceDifference g h ψ) :
    ∃ φ : M → ℝ, CMDiff ∞ φ ∧ ∀ p v, mvfderiv I φ p v = ψ p v :=
  ⟨potential g h, potential_contMDiff g h, potential_mvfderiv g h ψ htrace⟩

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.ProjectivePotential
