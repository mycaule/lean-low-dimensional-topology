module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Projective.ConnectionDifference
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.Upstream
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.GeodesicInitialValue
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.SinyukovReduction
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section


/-!
# Reparametrized geodesics

The preservation predicate in this file refers to genuine local geodesic
equations and smooth changes of parameter with nonzero derivative. In
particular, diagonal collinearity of a connection difference is a conclusion,
not part of the definition of preservation.
-/

noncomputable section

open Bundle FiberBundle Manifold Filter DifferentialGeometry
open scoped Manifold Topology ContDiff

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Projective

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The second derivative chain rule, including the tangential term caused
by a nonaffine change of parameter. -/
theorem hasDerivAt_deriv_comp_of_second_derivatives
    {f : ℝ → E} {θ : ℝ → ℝ} {t r s : ℝ} {v a : E}
    (hf : HasDerivAt f v (θ t))
    (hf_near : ∀ᶠ x in 𝓝 (θ t), HasDerivAt f (deriv f x) x)
    (hff : HasDerivAt (deriv f) a (θ t))
    (hθ : HasDerivAt θ r t)
    (hθ_near : ∀ᶠ x in 𝓝 t, HasDerivAt θ (deriv θ x) x)
    (hθθ : HasDerivAt (deriv θ) s t) :
    HasDerivAt (deriv (f ∘ θ)) (s • v + (r * r) • a) t := by
  have hchain : deriv (f ∘ θ) =ᶠ[𝓝 t]
      (fun x => deriv θ x • deriv f (θ x)) := by
    filter_upwards [hθ.continuousAt.tendsto.eventually hf_near, hθ_near] with x hfx hθx
    exact (hfx.scomp x hθx).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ hchain
  have hinner : HasDerivAt (fun x => deriv f (θ x)) (r • a) t :=
    hff.scomp t hθ
  have hprod := hθθ.smul hinner
  change HasDerivAt (fun x => deriv θ x • deriv f (θ x)) _ t at hprod
  simpa only [hf.deriv, hθ.deriv, smul_smul, add_comm] using hprod

/-- A `C²` change of parameter supplies the local differentiability needed
by the second derivative chain rule. -/
theorem hasDerivAt_deriv_comp_of_contDiffAt
    {f : ℝ → E} {θ : ℝ → ℝ} {t : ℝ} {v a : E}
    (hf : HasDerivAt f v (θ t))
    (hf_near : ∀ᶠ x in 𝓝 (θ t), HasDerivAt f (deriv f x) x)
    (hff : HasDerivAt (deriv f) a (θ t))
    (hθ : ContDiffAt ℝ 2 θ t) :
    HasDerivAt (deriv (f ∘ θ))
      (deriv (deriv θ) t • v + (deriv θ t * deriv θ t) • a) t := by
  apply hasDerivAt_deriv_comp_of_second_derivatives hf hf_near hff
    (hθ.differentiableAt (by norm_num)).hasDerivAt
  · filter_upwards [hθ.eventually (by norm_num)] with x hx
    exact (hx.differentiableAt (by norm_num)).hasDerivAt
  · exact ((hθ.derivWithin (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasDerivAt

end Calculus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Geodesic

/-- Local one-way preservation of nonconstant affine geodesics on the same
manifold. A reparametrization fixes the time in question, is smooth near it,
and has nonzero derivative there. Both geodesic conditions hold on a
neighborhood, so this predicate concerns geodesic germs. -/
def PreservesUnparameterizedGeodesics
    (g h : SmoothRiemannianMetric I M) : Prop :=
  ∀ (γ : ℝ → M) (t : ℝ),
    (∀ᶠ x in 𝓝 t, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ x) →
    (∀ᶠ x in 𝓝 t, HasGeodesicEquationAt g γ x) →
    deriv (chartLocalCurve (I := I) γ t) t ≠ 0 →
    ∃ θ : ℝ → ℝ,
      θ t = t ∧ (∀ᶠ x in 𝓝 t, ContDiffAt ℝ ∞ θ x) ∧ deriv θ t ≠ 0 ∧
      ∀ᶠ x in 𝓝 t, HasGeodesicEquationAt h (γ ∘ θ) x

/-- Reparametrization changes geodesic acceleration by a scalar multiple of
the velocity. This is the coordinate calculation for actual metric
Christoffel symbols, without a projective-change assumption. -/
theorem chartChristoffelDifference_collinear_of_reparametrized_geodesic
    (g h : SmoothRiemannianMetric I M)
    {γ : ℝ → M} {θ : ℝ → ℝ} {t : ℝ}
    (hγ : HasGeodesicEquationAt g γ (θ t))
    (hθ : ContDiffAt ℝ 2 θ t) (hθ' : deriv θ t ≠ 0)
    (hγθ : HasGeodesicEquationAt h (γ ∘ θ) t) :
    ∃ c : ℝ,
      chartChristoffelContraction h (γ (θ t))
          (deriv (chartLocalCurve (I := I) γ (θ t)) (θ t))
          (deriv (chartLocalCurve (I := I) γ (θ t)) (θ t))
          (extChartAt I (γ (θ t)) (γ (θ t))) -
        chartChristoffelContraction g (γ (θ t))
          (deriv (chartLocalCurve (I := I) γ (θ t)) (θ t))
          (deriv (chartLocalCurve (I := I) γ (θ t)) (θ t))
          (extChartAt I (γ (θ t)) (γ (θ t))) =
        c • deriv (chartLocalCurve (I := I) γ (θ t)) (θ t) := by
  obtain ⟨v, a, hv, hf_near, ha, hgeo⟩ := hγ
  obtain ⟨w, b, hw, _, hb, hgeo'⟩ := hγθ
  let f := chartLocalCurve (I := I) γ (θ t)
  have heq : chartLocalCurve (I := I) (γ ∘ θ) t = f ∘ θ := rfl
  have hcomp : HasDerivAt (f ∘ θ) (deriv θ t • v) t :=
    hv.scomp t (hθ.differentiableAt (by norm_num)).hasDerivAt
  have hw_eq : w = deriv θ t • v := by
    rw [heq] at hw
    exact hw.unique hcomp
  have hcomp2 := hasDerivAt_deriv_comp_of_contDiffAt hv hf_near ha hθ
  have hb_eq : b = deriv (deriv θ) t • v + (deriv θ t * deriv θ t) • a := by
    rw [heq] at hb
    exact hb.unique hcomp2
  rw [hw_eq, hb_eq] at hgeo'
  change deriv (deriv θ) t • v + (deriv θ t * deriv θ t) • a +
    chartChristoffelContraction h (γ (θ t)) (deriv θ t • v) (deriv θ t • v)
      (extChartAt I (γ (θ t)) (γ (θ t))) = 0 at hgeo'
  rw [chartChristoffelContraction_smul_smul] at hgeo'
  have hacc : a = -chartChristoffelContraction g (γ (θ t)) v v
      (extChartAt I (γ (θ t)) (γ (θ t))) := eq_neg_of_add_eq_zero_left hgeo
  rw [hacc] at hgeo'
  rw [hv.deriv]
  refine ⟨-(deriv (deriv θ) t / (deriv θ t * deriv θ t)), ?_⟩
  have hsq : deriv θ t * deriv θ t ≠ 0 := mul_ne_zero hθ' hθ'
  apply (smul_right_injective _ hsq)
  dsimp only
  have hr : (deriv θ t * deriv θ t) *
      -(deriv (deriv θ) t / (deriv θ t * deriv θ t)) = -deriv (deriv θ) t := by
    field_simp
  rw [smul_smul, hr, neg_smul, smul_sub]
  simp only [smul_neg] at hgeo'
  apply eq_neg_iff_add_eq_zero.mpr
  convert hgeo' using 1; abel

open DifferentialGeometry.Geometry.Connection

omit [FiniteDimensional ℝ E] in
/-- The usual coordinate velocity is the tangent velocity transported by
the actual tangent-bundle trivialization. -/
theorem deriv_chartLocalCurve_eq_trivToE_mfderiv
    {γ : ℝ → M} {t : ℝ} (hγ : MDiffAt γ t) :
    deriv (chartLocalCurve (I := I) γ t) t =
      trivToE I (γ t) (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) := by
  have ht : γ t ∈ (chartAt H (γ t)).source := mem_chart_source H (γ t)
  change deriv ((extChartAt I (γ t)) ∘ γ) t =
    (trivializationAt E (TangentSpace I) (γ t)).continuousLinearMapAt ℝ (γ t)
      (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (I := I)
    (x₀ := γ t) (x := γ t) ht]
  have hchart := mdifferentiableAt_extChartAt (I := I) (x := γ t) ht
  have hc := mfderiv_comp t hchart hγ
  have hv := congrArg (fun A =>
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt I (γ t) (γ t))
      (A ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1))) hc
  rw [mfderiv_eq_fderiv] at hv
  change fderiv ℝ ((extChartAt I (γ t)) ∘ γ) t (1 : ℝ) =
    mfderiv I 𝓘(ℝ, E) (extChartAt I (γ t)) (γ t)
      (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) at hv
  rw [fderiv_apply_one_eq_deriv] at hv
  exact hv

/-- The coordinate correction used to construct the Levi–Civita connection
is exactly the Christoffel contraction in the geodesic equation. -/
theorem christoffelCorrection_eq_chartChristoffelContraction
    (g : SmoothRiemannianMetric I M) (p : M) (u v : TangentSpace I p) :
    christoffelCorrection g p p (trivToE I p p v) u =
      chartChristoffelContraction g p (trivToE I p p u) (trivToE I p p v)
        (extChartAt I p p) := by
  classical
  rw [christoffelCorrection_apply, chartChristoffelContraction]
  simp only [chartCoord, Finset.sum_smul]
  calc
    _ = ∑ i, ∑ k, ∑ j,
        (((Tensor.Coordinates.chartModelBasis E).repr (trivToE I p p u)) i *
          ((Tensor.Coordinates.chartModelBasis E).repr (trivToE I p p v)) j *
          DifferentialGeometry.Geometry.Operator.chartChristoffel g p i j k
            (extChartAt I p p)) • Tensor.Coordinates.chartModelBasis E k := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ k, ∑ i, ∑ j,
        (((Tensor.Coordinates.chartModelBasis E).repr (trivToE I p p u)) i *
          ((Tensor.Coordinates.chartModelBasis E).repr (trivToE I p p v)) j *
          DifferentialGeometry.Geometry.Operator.chartChristoffel g p i j k
            (extChartAt I p p)) • Tensor.Coordinates.chartModelBasis E k :=
      Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ =>
        Finset.sum_congr rfl (fun j _ => ?_)))
      congr 1
      ring

/-- The difference of the actual Levi–Civita connections is the coordinate
Christoffel difference, transported back by the tangent trivialization.
The derivative of a local extension cancels between the two connections. -/
theorem connectionDifference_leviCivita_eq_chartChristoffelDifference
    [T2Space M] [BoundarylessManifold I M]
    (g h : SmoothRiemannianMetric I M) (p : M) (u v : TangentSpace I p) :
    connectionDifference (LeviCivita h) (LeviCivita g) p u v =
      trivFromE I p p
        (chartChristoffelContraction h p (trivToE I p p u) (trivToE I p p v)
            (extChartAt I p p) -
          chartChristoffelContraction g p (trivToE I p p u) (trivToE I p p v)
            (extChartAt I p p)) := by
  have hY : MDiffAt (T% (extend E v)) p := mdifferentiableAt_extend ..
  have hD := connectionDifference_apply (LeviCivita h) (LeviCivita g)
    (X := fun _ => u) hY
  simp only [extend_apply_self] at hD
  rw [hD]
  have hp := self_mem_chartLeviCivitaGoodSet (I := I) (α := p)
  rw [LeviCivita_chart_apply h p hp hY, LeviCivita_chart_apply g p hp hY,
    chartLeviCivita_apply h p _ hp, chartLeviCivita_apply g p _ hp,
    ← map_sub, add_sub_add_left_eq_sub]
  simp only [chartE_section_repr_eq_trivToE, extend_apply_self,
    christoffelCorrection_eq_chartChristoffelContraction]

/-- For a source geodesic with specified chart velocity, a target affine
reparametrization forces diagonal collinearity of the genuine connection
difference at that tangent vector. -/
theorem connectionDifference_diagonal_collinear_of_reparametrized_geodesic
    [T2Space M] [BoundarylessManifold I M]
    (g h : SmoothRiemannianMetric I M)
    {γ : ℝ → M} {θ : ℝ → ℝ} {t : ℝ}
    (hθt : θ t = t) (hγ : HasGeodesicEquationAt g γ t)
    (hθ : ContDiffAt ℝ 2 θ t) (hθ' : deriv θ t ≠ 0)
    (hγθ : HasGeodesicEquationAt h (γ ∘ θ) t)
    (v : TangentSpace I (γ t))
    (hv : deriv (chartLocalCurve (I := I) γ t) t = trivToE I (γ t) (γ t) v) :
    ∃ c : ℝ, connectionDifference (LeviCivita h) (LeviCivita g) (γ t) v v = c • v := by
  have hγ' : HasGeodesicEquationAt g γ (θ t) := hθt.symm ▸ hγ
  obtain ⟨c, hc⟩ := chartChristoffelDifference_collinear_of_reparametrized_geodesic
    g h hγ' hθ hθ' hγθ
  rw [hθt, hv] at hc
  refine ⟨c, ?_⟩
  rw [connectionDifference_leviCivita_eq_chartChristoffelDifference, hc, map_smul]
  congr 1
  exact trivFromE_trivToE I _ (FiberBundle.mem_baseSet_trivializationAt' _) v

/-- Apply actual local geodesic preservation to one nonzero initial
velocity. The only additional data are an affine source geodesic germ and
its initial derivative; arbitrary-initial-data existence is separate. -/
theorem PreservesUnparameterizedGeodesics.connectionDifference_diagonal_collinear
    [T2Space M] [BoundarylessManifold I M]
    {g h : SmoothRiemannianMetric I M} (hpres : PreservesUnparameterizedGeodesics g h)
    {γ : ℝ → M} {t : ℝ}
    (hsmooth : ∀ᶠ x in 𝓝 t, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ x)
    (hγ : ∀ᶠ x in 𝓝 t, HasGeodesicEquationAt g γ x)
    (v : TangentSpace I (γ t)) (hv0 : v ≠ 0)
    (hv : deriv (chartLocalCurve (I := I) γ t) t = trivToE I (γ t) (γ t) v) :
    ∃ c : ℝ, connectionDifference (LeviCivita h) (LeviCivita g) (γ t) v v = c • v := by
  have hvel : deriv (chartLocalCurve (I := I) γ t) t ≠ 0 := by
    rw [hv]
    intro hzero
    apply hv0
    have hh := congrArg (trivFromE I (γ t) (γ t)) hzero
    rw [trivFromE_trivToE I _ (FiberBundle.mem_baseSet_trivializationAt' _), map_zero] at hh
    exact hh
  obtain ⟨θ, hθt, hθ, hθ', htarget⟩ := hpres γ t hsmooth hγ hvel
  exact connectionDifference_diagonal_collinear_of_reparametrized_geodesic
    g h hθt hγ.self_of_nhds (hθ.self_of_nhds.of_le (by norm_num)) hθ' htarget.self_of_nhds v hv

/-- Actual local geodesic existence supplies every nonzero initial
velocity. Hence preservation of geodesic germs implies diagonal
collinearity at every point; the zero velocity follows by bilinearity. -/
theorem PreservesUnparameterizedGeodesics.connectionDifference_diagonal_collinear_at
    [T2Space M] [I.Boundaryless]
    {g h : SmoothRiemannianMetric I M} (hpres : PreservesUnparameterizedGeodesics g h)
    (p : M) (v : TangentSpace I p) :
    ∃ c : ℝ, connectionDifference (LeviCivita h) (LeviCivita g) p v v = c • v := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  by_cases hv0 : v = 0
  · subst v
    exact ⟨0, by simp only [map_zero, smul_zero]⟩
  obtain ⟨γ, hγzero, hmdiff, hvelocity, _hgeo0, hgeonear, hsmoothnear⟩ :=
    LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.exists_geodesic_initial_data g p v
  subst p
  have hvc : deriv (chartLocalCurve (I := I) γ 0) 0 =
      trivToE I (γ 0) (γ 0) v := by
    exact (deriv_chartLocalCurve_eq_trivToE_mfderiv hmdiff).trans
      (congrArg (trivToE I (γ 0) (γ 0)) hvelocity)
  exact hpres.connectionDifference_diagonal_collinear hsmoothnear hgeonear v hv0 hvc

/-- Preservation of actual geodesic germs gives the unique pure-trace
expression for the actual Levi–Civita connection difference. -/
theorem PreservesUnparameterizedGeodesics.existsUnique_pureTrace
    [T2Space M] [I.Boundaryless]
    {g h : SmoothRiemannianMetric I M} (hpres : PreservesUnparameterizedGeodesics g h)
    (p : M) :
    ∃! ψ : TangentSpace I p →ₗ[ℝ] ℝ, ∀ u v,
      connectionDifference (LeviCivita h) (LeviCivita g) p u v = ψ u • v + ψ v • u := by
  apply existsUnique_pureTrace_connectionDifference (LeviCivita h) (LeviCivita g)
  · rw [LeviCivita_torsion_eq_zero, LeviCivita_torsion_eq_zero]
  · exact hpres.connectionDifference_diagonal_collinear_at p

/-- The projective change formula on arbitrary differentiable fields,
deduced from actual geodesic preservation and local existence. -/
theorem PreservesUnparameterizedGeodesics.covariantDerivative_eq_add_projectiveOneForm
    [T2Space M] [I.Boundaryless]
    {g h : SmoothRiemannianMetric I M} (hpres : PreservesUnparameterizedGeodesics g h)
    {Y : (p : M) → TangentSpace I p} {p : M} (hY : MDiffAt (T% Y) p)
    (u : TangentSpace I p) :
    LeviCivita h Y p u = LeviCivita g Y p u +
      projectiveOneForm (LeviCivita h) (LeviCivita g) p u • Y p +
      projectiveOneForm (LeviCivita h) (LeviCivita g) p (Y p) • u := by
  apply Projective.covariantDerivative_eq_add_projectiveOneForm
  · rw [LeviCivita_torsion_eq_zero, LeviCivita_torsion_eq_zero]
  · exact hpres.connectionDifference_diagonal_collinear_at p
  · exact hY

/-- The canonical one-form gives the pure-trace interface used by the
Sinyukov reduction. No geometric connection-change formula is assumed. -/
theorem PreservesUnparameterizedGeodesics.hasPureTraceDifference
    [CompleteSpace E] [T2Space M] [I.Boundaryless]
    {g h : SmoothRiemannianMetric I M} (hpres : PreservesUnparameterizedGeodesics g h) :
    MetricGeometry.SinyukovReduction.HasPureTraceDifference g h
      (projectiveOneForm (LeviCivita h) (LeviCivita g)) := by
  intro Y p hY u
  change LeviCivita h Y p u = LeviCivita g Y p u +
    pureTrace (projectiveOneForm (LeviCivita h) (LeviCivita g) p) u (Y p)
  rw [pureTrace_apply]
  simpa only [add_assoc] using hpres.covariantDerivative_eq_add_projectiveOneForm hY u

/-- A convenient existential form of the genuine geodesic-to-connection
reduction, with all local existence and reparametrization steps proved. -/
theorem PreservesUnparameterizedGeodesics.exists_pureTrace
    [CompleteSpace E] [T2Space M] [I.Boundaryless]
    {g h : SmoothRiemannianMetric I M} (hpres : PreservesUnparameterizedGeodesics g h) :
    ∃ ψ : (p : M) → TangentSpace I p →ₗ[ℝ] ℝ,
      MetricGeometry.SinyukovReduction.HasPureTraceDifference g h ψ :=
  ⟨_, hpres.hasPureTraceDifference⟩

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Projective
