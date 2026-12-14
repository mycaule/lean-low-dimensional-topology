module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalHarmonicFirstJets
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicSpatialControl
public import LowDimensionalTopology.Geometry.Quasiconformal.NormalizedVariationContinuity
public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.HalfPlaneVariation

/-!
# The normalized variation primitive for the original harmonic coefficient

The source harmonic convention differs by the factor `-2`. The original
global differential therefore gives the source coefficient `-q / 2`, and
the normalized primitive is `-2 * varPhi` of the literal original coefficient.
The family identification uses the same normalized solution constant.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Complex
open scoped UpperHalfPlane ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation

open Surfaces QuadraticBergman LiZhongQC TakhtajanTeo
universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X) (p : ℍ → X)

/-- The reflected zero extension used by the antiholomorphic parameter variation. -/
def sourceReflectionCoefficient (μ : ℂ → ℂ) (z : ℂ) : ℂ :=
  conj ((upperHalf.indicator μ) (conj z))

theorem sourceReflectionCoefficient_bounded
    {μ : ℂ → ℂ} {k : ℝ} (hk : 0 ≤ k)
    (hμ : IsBeltramiCoeff μ upperHalf k) :
    IsBeltramiCoeff (sourceReflectionCoefficient μ) univ k := by
  have ha := vf_zero_extension_coeff hk hμ
  have hm : AEStronglyMeasurable (upperHalf.indicator μ) volume := by
    simpa only [Measure.restrict_univ] using ha.1
  have hb : ∀ᵐ z : ℂ, ‖(upperHalf.indicator μ) z‖ ≤ k := by
    simpa only [Measure.restrict_univ] using ha.2
  constructor
  · rw [Measure.restrict_univ]
    exact Complex.continuous_conj.comp_aestronglyMeasurable
      (hm.comp_quasiMeasurePreserving gzE_conj_measurePreserving.quasiMeasurePreserving)
  · rw [Measure.restrict_univ]
    filter_upwards [gzE_conj_measurePreserving.quasiMeasurePreserving.ae hb] with z hz
    simpa only [sourceReflectionCoefficient, Complex.norm_conj] using hz

/-- The source antiholomorphic variation is the actual normalized integral
of the reflected upper coefficient. -/
theorem sourceVarPhi_eq_ahVar
    {μ : ℂ → ℂ} {k : ℝ} (hk : 0 ≤ k)
    (hμ : IsBeltramiCoeff μ upperHalf k) :
    varPhi μ = ahVar (sourceReflectionCoefficient μ) := by
  funext z
  rw [(eq_1_22_of_bounded hk hμ z).2, ahVar]
  congr 1
  calc
    ∫ u in upperHalf, kernelRU z (conj u) * conj (μ u) =
        ∫ u, upperHalf.indicator
          (fun u => kernelRU z (conj u) * conj (μ u)) u :=
      (integral_indicator isOpen_upperHalf.measurableSet).symm
    _ = ∫ u, sourceReflectionCoefficient μ (conj u) * ahKer z (conj u) := by
      apply integral_congr_ae
      filter_upwards with u
      by_cases hu : u ∈ upperHalf
      · simp only [indicator_of_mem hu, sourceReflectionCoefficient,
          Complex.conj_conj]
        unfold kernelRU ahKer
        ring
      · simp [sourceReflectionCoefficient, indicator_of_notMem hu]
    _ = ∫ u, sourceReflectionCoefficient μ u * ahKer z u :=
      gzE_conj_measurePreserving.integral_comp Complex.conjLIE.toHomeomorph.measurableEmbedding
        (fun u : ℂ => sourceReflectionCoefficient μ u * ahKer z u)

/-- The literal original harmonic function meets the source harmonic convention. -/
theorem harmonicPlane_isHarmonicU
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    IsHarmonicU (harmonicPlane R p q)
      (fun z => (-1 / 2 : ℂ) * uniformizedQuadratic R p q z) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  have hQ : DifferentiableOn ℂ (uniformizedQuadratic R p q) upperHalf :=
    utm_liftQD_differentiableOn q.property hp
  obtain ⟨M, _hM, hb⟩ := uniformizedQuadratic_weightedBound R p hp q
  refine ⟨hQ.const_mul _, ⟨‖(-1 / 2 : ℂ)‖ * M, ?_⟩, ?_⟩
  · intro z hz
    calc
      ‖(z.im : ℂ) ^ 2 * ((-1 / 2 : ℂ) * uniformizedQuadratic R p q z)‖ =
          ‖(-1 / 2 : ℂ)‖ * (‖uniformizedQuadratic R p q z‖ * z.im ^ 2) := by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg hz.le]
        ring
      _ ≤ ‖(-1 / 2 : ℂ)‖ * M :=
        mul_le_mul_of_nonneg_left (hb z hz) (norm_nonneg _)
  · intro z _hz
    simp only [harmonicPlane, Complex.sub_conj, map_mul, map_div₀, map_neg,
      map_one, map_ofNat]
    ring_nf
    simp [Complex.I_sq]
    ring

/-- Compactness of the original surface provides an actual bounded coefficient. -/
theorem harmonicPlane_beltrami_bound
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    ∃ k : ℝ, 0 ≤ k ∧ IsBeltramiCoeff (harmonicPlane R p q) upperHalf k := by
  have hh := harmonicPlane_isHarmonicU R p hp q
  obtain ⟨k, hk, hb⟩ := harmonicU_bounded hh
  refine ⟨k, hk, (harmonicU_continuousOn hh).aestronglyMeasurable
    isOpen_upperHalf.measurableSet, ?_⟩
  exact (ae_restrict_mem isOpen_upperHalf.measurableSet).mono fun z hz => hb z hz

/-- The source family is the original canonical family on a common parameter ball. -/
theorem canonicalFamily_eq_source_near_zero
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℂ, ‖t‖ < ε →
      wU (fun z => t * harmonicPlane R p q z) = canonicalFamily R p q t := by
  obtain ⟨k, hk, hμ⟩ := harmonicPlane_beltrami_bound R p hp q
  have hk1 : 0 < k + 1 := by linarith
  refine ⟨1 / (k + 1), by positivity, ?_⟩
  intro t ht
  have ht' := (lt_div_iff₀ hk1).mp ht
  have htk : ‖t‖ * k < 1 := by nlinarith [norm_nonneg t]
  exact e124_wU_eq_fMuSym hk hμ htk

/-- The actual source variation supplies the primitive with the original normalization. -/
def canonicalEichlerPrimitive
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) : ℂ → ℂ :=
  fun z => -2 * varPhi (harmonicPlane R p q) z

theorem canonicalEichlerPrimitive_holomorphic
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    DifferentiableOn ℂ (canonicalEichlerPrimitive R p q) upperHalf := by
  obtain ⟨k, hk, hμ⟩ := harmonicPlane_beltrami_bound R p hp q
  exact (varPhi_holomorphic_of_bounded hk hμ).1.const_mul (-2)

/-- The source integral and original reproducing formula give the literal third derivative. -/
theorem canonicalEichlerPrimitive_third_derivative
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {z : ℂ} (hz : z ∈ upperHalf) :
    deriv (deriv (deriv (canonicalEichlerPrimitive R p q))) z =
      uniformizedQuadratic R p q z := by
  obtain ⟨k, hk, hμ⟩ := harmonicPlane_beltrami_bound R p hp q
  have h3 := (varPhi_holomorphic_of_bounded hk hμ).2 z hz
  have hr := (uniformizedQuadratic_reproducing R p hp q z hz).2
  have he : (fun ζ : ℂ => conj (harmonicPlane R p q ζ) / (conj ζ - z) ^ 4) =
      fun ζ => (ζ.im : ℂ) ^ 2 * uniformizedQuadratic R p q ζ / (conj ζ - z) ^ 4 := by
    funext ζ
    simp [harmonicPlane]
  rw [he] at h3
  have hscaled : iteratedDeriv 3 (canonicalEichlerPrimitive R p q) z =
      uniformizedQuadratic R p q z := by
    change iteratedDeriv 3 (fun w : ℂ => (-2 : ℂ) * varPhi (harmonicPlane R p q) w) z = _
    rw [iteratedDeriv_const_mul_field, h3, hr]
    ring
  simpa only [iteratedDeriv_succ', iteratedDeriv_zero] using hscaled

theorem canonicalEichlerPrimitive_zero
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    canonicalEichlerPrimitive R p q 0 = 0 := by
  obtain ⟨k, hk, hμ⟩ := harmonicPlane_beltrami_bound R p hp q
  rw [canonicalEichlerPrimitive, (eq_1_22_of_bounded hk hμ 0).2]
  simp [kernelRU]

theorem canonicalEichlerPrimitive_one
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    canonicalEichlerPrimitive R p q 1 = 0 := by
  obtain ⟨k, hk, hμ⟩ := harmonicPlane_beltrami_bound R p hp q
  rw [canonicalEichlerPrimitive, (eq_1_22_of_bounded hk hμ 1).2]
  simp [kernelRU]

/-- The actual normalized primitive is continuous on the whole plane. -/
theorem canonicalEichlerPrimitive_continuous
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    Continuous (canonicalEichlerPrimitive R p q) := by
  obtain ⟨k, hk, hμ⟩ := harmonicPlane_beltrami_bound R p hp q
  have hc := Quasiconformal.ahVar_continuous_of_bounded hk
    (sourceReflectionCoefficient_bounded hk hμ)
  have hcPhi : Continuous (varPhi (harmonicPlane R p q)) := by
    rw [sourceVarPhi_eq_ahVar hk hμ]
    exact hc
  change Continuous (fun z : ℂ => (-2 : ℂ) * varPhi (harmonicPlane R p q) z)
  exact hcPhi.const_mul (-2 : ℂ)

/-- The infinity normalization uses the original comap filter on the same upper half-plane. -/
theorem canonicalEichlerPrimitive_infty
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    Tendsto (fun z : ℍ => canonicalEichlerPrimitive R p q z / (z : ℂ) ^ 2)
      (Filter.comap (fun z : ℍ => (z : ℂ)) (Filter.cocompact ℂ)) (𝓝 0) := by
  obtain ⟨k, hk, hμ⟩ := harmonicPlane_beltrami_bound R p hp q
  have hlim := Quasiconformal.ahVar_div_sq_tendsto_zero hk
    (sourceReflectionCoefficient_bounded hk hμ)
  have hwhole : Tendsto
      (fun z : ℂ => canonicalEichlerPrimitive R p q z / z ^ 2)
      (cocompact ℂ) (𝓝 0) := by
    simpa only [canonicalEichlerPrimitive, ← sourceVarPhi_eq_ahVar hk hμ,
      mul_div_assoc, mul_zero] using hlim.const_mul (-2 : ℂ)
  exact hwhole.comp tendsto_comap

/-- The same small parameter ball supplies the spatial C1 field in the original contract. -/
theorem canonicalFamily_spatial_contDiff_one
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℂ, ‖t‖ < ε →
      ContDiffOn ℝ 1 (canonicalFamily R p q t) upperHalf := by
  obtain ⟨ε, hε, hC1, _hreflect, _hlocal, _hcompact⟩ :=
    canonicalBiparameterFamily_spatial_c1_compact_control R p hp q
  refine ⟨ε, hε, fun t ht => ?_⟩
  have h := hC1 t (conj t) ht (by simpa only [Complex.norm_conj] using ht)
  rw [canonicalBiparameterFamily_diagonal] at h
  exact h.mono subset_union_left

/-- Restricting the source's two complex parameters along `(t, conjugate t)`
gives a genuine real Fréchet derivative for the same reflected solution. -/
theorem sourceHalfPlaneFamily_hasFDerivAt_zero
    {μ : ℂ → ℂ} {k : ℝ} (hk : 0 ≤ k)
    (hμ : IsBeltramiCoeff μ upperHalf k) (z : ℂ) :
    HasFDerivAt (fun t : ℂ => wU (fun u => t * μ u) z)
      (ContinuousLinearMap.mul ℝ ℂ (varF μ z) +
        (ContinuousLinearMap.mul ℝ ℂ (varPhi μ z)).comp
          Complex.conjCLE.toContinuousLinearMap) 0 := by
  let a : ℂ → ℂ := upperHalf.indicator μ
  let b : ℂ → ℂ := fun u => conj (a (conj u))
  have ha : IsBeltramiCoeff a univ k := vf_zero_extension_coeff hk hμ
  have ham : AEStronglyMeasurable a volume := by
    simpa only [Measure.restrict_univ] using ha.1
  have hab : ∀ᵐ u : ℂ, ‖a u‖ ≤ k := by
    simpa only [Measure.restrict_univ] using ha.2
  have hb : IsBeltramiCoeff b univ k := by
    constructor
    · rw [Measure.restrict_univ]
      exact Complex.continuous_conj.comp_aestronglyMeasurable
        (ham.comp_quasiMeasurePreserving gzE_conj_measurePreserving.quasiMeasurePreserving)
    · rw [Measure.restrict_univ]
      filter_upwards [gzE_conj_measurePreserving.quasiMeasurePreserving.ae hab] with u hu
      simpa only [b, Complex.norm_conj] using hu
  have hext (t : ℂ) : extU (fun u => t * μ u) =
      fun u => t * a u + conj t * b u := by
    rw [wr_extU_smul]
    funext u
    by_cases hu : u.im < 0 <;> simp [a, b, upperHalf, Set.indicator, Complex.conj_im, hu]
  obtain ⟨L, hL, _hformula⟩ := QCV.qcv_plane_two_param_hasFDerivAt hk hk ha hb
    (p₀ := (0, 0)) (by simp) z
  have hi : HasFDerivAt (fun t : ℂ => (t, conj t))
      ((ContinuousLinearMap.id ℝ ℂ).prod Complex.conjCLE.toContinuousLinearMap) 0 :=
    (hasFDerivAt_id (0 : ℂ)).prodMk
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
  have hD : DifferentiableAt ℝ (fun t : ℂ => wU (fun u => t * μ u) z) 0 := by
    have hL' : HasFDerivAt
        (fun P : ℂ × ℂ => normalizedSolution (fun u => P.1 * a u + P.2 * b u) z)
        (L.restrictScalars ℝ) ((0 : ℂ), conj (0 : ℂ)) := by
      simpa only [map_zero] using hL.restrictScalars ℝ
    have hcomp := hL'.comp (f := fun t : ℂ => (t, conj t)) 0 hi
    have he : (fun t : ℂ => wU (fun u => t * μ u) z) =
        fun t => normalizedSolution (fun u => t * a u + conj t * b u) z := by
      funext t
      unfold wU
      rw [hext]
    rw [he]
    simpa only [Function.comp_def] using hcomp.differentiableAt
  convert hD.hasFDerivAt using 1
  ext v
  rw [fderiv_eq_dz_dzbar hD v]
  rfl

/-- The real derivative of the original canonical family retains both
complex parameter directions of its actual normalized solution. -/
theorem canonicalFamily_sourceFirstDerivative
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (z : ℂ) :
    HasFDerivAt (fun t : ℂ => canonicalFamily R p q t z)
      (ContinuousLinearMap.mul ℝ ℂ (varF (harmonicPlane R p q) z) +
        (ContinuousLinearMap.mul ℝ ℂ (varPhi (harmonicPlane R p q) z)).comp
          Complex.conjCLE.toContinuousLinearMap) 0 := by
  obtain ⟨k, hk, hμ⟩ := harmonicPlane_beltrami_bound R p hp q
  obtain ⟨ε, hε, heq⟩ := canonicalFamily_eq_source_near_zero R p hp q
  have hev : (fun t : ℂ => wU (fun u => t * harmonicPlane R p q u) z) =ᶠ[𝓝 0]
      fun t => canonicalFamily R p q t z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with t ht
    exact congrFun (heq t (mem_ball_zero_iff.mp ht)) z
  exact (sourceHalfPlaneFamily_hasFDerivAt_zero hk hμ z).congr_of_eventuallyEq hev.symm

end LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation
