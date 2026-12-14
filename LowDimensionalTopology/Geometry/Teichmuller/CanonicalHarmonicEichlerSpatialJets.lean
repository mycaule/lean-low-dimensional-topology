module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalHarmonicEichlerPointJet
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicPassiveKernelVariation
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicInverseDensityControl
public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.EichlerWirtinger
public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.TwoParameterHolomorphy

/-! # Spatial parameter jets of the actual normalized harmonic family -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Complex Metric
open scoped UpperHalfPlane ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation

open Surfaces QuadraticBergman LiZhongQC TakhtajanTeo
universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X) (p : ℍ → X)

/-- The proved primitive and the actual Ahlfors formula give the spatial
derivatives of the actual active variation, with no spatial jet assumed. -/
theorem harmonicPlane_sourceVarF_spatialJets
    {Γ : Subgroup GammaMeasurableBeltrami.Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    ContDiffOn ℝ 2 (varF (harmonicPlane R p q)) upperHalf ∧
      ∀ z ∈ upperHalf,
        dzbar (varF (harmonicPlane R p q)) z = harmonicPlane R p q z ∧
        dz (varF (harmonicPlane R p q)) z =
          (z - conj z) * conj (deriv (deriv (varPhi (harmonicPlane R p q))) z) +
            conj (deriv (varPhi (harmonicPlane R p q)) z) := by
  obtain ⟨k, hk, hμ⟩ := harmonicPlane_beltrami_bound R p hp q
  have hh := harmonicPlane_isHarmonicU R p hp q
  have hΦ := (varPhi_holomorphic_of_bounded hk hμ).1
  have h3 : ∀ z ∈ upperHalf,
      deriv (deriv (deriv (varPhi (harmonicPlane R p q)))) z =
        (-1 / 2 : ℂ) * uniformizedQuadratic R p q z := by
    intro z hz
    have h := canonicalEichlerPrimitive_third_derivative R p hp q hz
    have hψ : canonicalEichlerPrimitive R p q =
        fun w : ℂ => (-2 : ℂ) * varPhi (harmonicPlane R p q) w := rfl
    simp only [hψ, deriv_const_mul_field'] at h
    linear_combination (-1 / 2 : ℂ) * h
  obtain ⟨hC, hD⟩ := eichler_rhs_wirtinger hΦ h3 hh.2.2
  have heq := fun z hz => harmonicPlane_sourceVarF_ahlfors R p hp q (z := z) hz
  refine ⟨hC.congr heq, fun z hz => ?_⟩
  have hev := Filter.eventuallyEq_of_mem (isOpen_upperHalf.mem_nhds hz) heq
  simpa only [dz, dzbar, hev.fderiv_eq (𝕜 := ℝ)] using hD z hz

/-- Both actual first spatial derivatives are jointly smooth in the two
complex parameters on one common ball. This is joint Fréchet regularity. -/
theorem canonicalBiparameterFamily_spatialJets_joint_contDiff
    {Γ : Subgroup GammaMeasurableBeltrami.Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (z : ℍ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ,
      ContDiffOn ℂ n (fun P : ℂ × ℂ => dz (canonicalBiparameterFamily R p q P.1 P.2) z)
        (ball 0 ε) ∧
      ContDiffOn ℂ n (fun P : ℂ × ℂ => dzbar (canonicalBiparameterFamily R p q P.1 P.2) z)
        (ball 0 ε) := by
  obtain ⟨ε, hε, _hC1, hact, hpass, hcompact⟩ :=
    canonicalBiparameterFamily_first_spatial_parameter_control R p hp q
  obtain ⟨δ, C, hδ, hδε, _hC, hbound⟩ := hcompact ({z} : Set ℍ) isCompact_singleton
  let f := canonicalBiparameterFamily R p q
  let G : Bool → ℂ × ℂ → ℂ := fun b P =>
    if b then dz (f P.1 P.2) z else dzbar (f P.1 P.2) z
  have hcoords (P : ℂ × ℂ) (hP : P ∈ ball (0 : ℂ × ℂ) δ) :
      ‖P.1‖ < δ ∧ ‖P.2‖ < δ := by
    simpa only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] using hP
  have hfirst (b : Bool) : ∀ P ∈ ball (0 : ℂ × ℂ) δ,
      DifferentiableAt ℂ (fun s => G b (s, P.2)) P.1 := by
    intro P hP
    obtain ⟨hs, ht⟩ := hcoords P hP
    have h := hact P.2 (ht.trans_le hδε) z (Or.inl z.im_pos)
    cases b with
    | false => exact h.2.differentiableAt (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.mpr (hs.trans_le hδε)))
    | true => exact h.1.differentiableAt (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.mpr (hs.trans_le hδε)))
  have hsecond (b : Bool) : ∀ P ∈ ball (0 : ℂ × ℂ) δ,
      DifferentiableAt ℂ (fun t => G b (P.1, t)) P.2 := by
    intro P hP
    obtain ⟨hs, ht⟩ := hcoords P hP
    have h := hpass P.1 (hs.trans_le hδε) z (Or.inl z.im_pos)
    cases b with
    | false => exact h.2.differentiableAt (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.mpr (ht.trans_le hδε)))
    | true => exact h.1.differentiableAt (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.mpr (ht.trans_le hδε)))
  have hb (b : Bool) : ∀ P ∈ ball (0 : ℂ × ℂ) δ,
      ∃ ρ > 0, ∃ M : ℝ, ∀ Q ∈ ball P ρ, ‖G b Q‖ ≤ M := by
    intro P hP
    obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.mp isOpen_ball P hP
    refine ⟨ρ, hρ, C, fun Q hQ => ?_⟩
    obtain ⟨hs, ht⟩ := hcoords Q (hρsub hQ)
    have hB := hbound Q.1 Q.2 hs ht z (by simp)
    have hnorm := density_norm_first_spatial_le_fderiv (f Q.1 Q.2) z
    cases b with
    | false => exact hnorm.2.trans hB
    | true => exact hnorm.1.trans hB
  refine ⟨δ, hδ, fun n => ?_⟩
  exact ⟨s7g_h_contDiffOn isOpen_ball n (G true) (hfirst true) (hsecond true) (hb true),
    s7g_h_contDiffOn isOpen_ball n (G false) (hfirst false) (hsecond false) (hb false)⟩

/-- A joint complex derivative gives the full real derivative of the
conjugate diagonal, retaining the two separately identified coefficients. -/
theorem hasFDerivAt_conjugateDiagonal
    {G : ℂ × ℂ → ℂ} {L : ℂ × ℂ →L[ℂ] ℂ} {A B : ℂ}
    (hG : HasFDerivAt G L ((0 : ℂ), (0 : ℂ)))
    (ha : HasDerivAt (fun s : ℂ => G (s, 0)) A 0)
    (hb : HasDerivAt (fun t : ℂ => G (0, t)) B 0) :
    HasFDerivAt (fun t : ℂ => G (t, conj t))
      (ContinuousLinearMap.mul ℝ ℂ A +
        (ContinuousLinearMap.mul ℝ ℂ B).comp Complex.conjCLE.toContinuousLinearMap) 0 := by
  have hι1 : HasDerivAt (fun s : ℂ => ((s, 0) : ℂ × ℂ)) (1, 0) 0 :=
    (hasDerivAt_id (0 : ℂ)).prodMk (hasDerivAt_const 0 (0 : ℂ))
  have hι2 : HasDerivAt (fun t : ℂ => ((0, t) : ℂ × ℂ)) (0, 1) 0 :=
    (hasDerivAt_const 0 (0 : ℂ)).prodMk (hasDerivAt_id (0 : ℂ))
  have hA := (hG.comp_hasDerivAt (f := fun s : ℂ => (s, 0)) 0 hι1).unique ha
  have hB := (hG.comp_hasDerivAt (f := fun t : ℂ => (0, t)) 0 hι2).unique hb
  have hi : HasFDerivAt (fun t : ℂ => (t, conj t))
      ((ContinuousLinearMap.id ℝ ℂ).prod Complex.conjCLE.toContinuousLinearMap) 0 :=
    (hasFDerivAt_id (0 : ℂ)).prodMk Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
  have hGreal : HasFDerivAt G (L.restrictScalars ℝ) ((0 : ℂ), conj (0 : ℂ)) := by
    simpa only [map_zero] using hG.restrictScalars ℝ
  have h := hGreal.comp (f := fun t : ℂ => (t, conj t)) 0 hi
  have hcoeff : (L.restrictScalars ℝ).comp
      ((ContinuousLinearMap.id ℝ ℂ).prod Complex.conjCLE.toContinuousLinearMap) =
      ContinuousLinearMap.mul ℝ ℂ A +
        (ContinuousLinearMap.mul ℝ ℂ B).comp Complex.conjCLE.toContinuousLinearMap := by
    ext v
    change L (v, conj v) = A * v + B * conj v
    have hv : ((v, conj v) : ℂ × ℂ) =
        v • ((1 : ℂ), (0 : ℂ)) + conj v • ((0 : ℂ), (1 : ℂ)) := by
      ext <;> simp
    rw [hv, map_add, map_smul, map_smul, hA, hB]
    simp only [smul_eq_mul]
    ring
  simpa only [Function.comp_def] using h.congr_fderiv hcoeff

/-- The actual active-axis family has both spatial parameter derivatives
given by the spatial derivatives of its proved actual first variation. -/
theorem canonicalBiparameterFamily_active_spatial_source_jets
    {Γ : Subgroup GammaMeasurableBeltrami.Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (z : ℍ) :
    HasDerivAt (fun s : ℂ => dz (canonicalBiparameterFamily R p q s 0) z)
      (dz (varF (harmonicPlane R p q)) z) 0 ∧
    HasDerivAt (fun s : ℂ => dzbar (canonicalBiparameterFamily R p q s 0) z)
      (harmonicPlane R p q z) 0 := by
  obtain ⟨ε, hε, hreal⟩ := actual_active_real_spatial_first_derivative_at_passive R p hp q
  obtain ⟨δ, hδ, hpoint⟩ := actual_point_parameter_variation_at_passive R p hp q
  let F := canonicalBiparameterFamily R p q 0 0
  let β := ahT_dot (fun y : ℂ => if y.im < 0 then 0 else harmonicPlane R p q y)
    (harmonicBiparameterCoefficient R p q 0 0) F
  have he : (fun y : ℂ => ahVar β (F y)) = varF (harmonicPlane R p q) := by
    funext y
    have h := hpoint 0 (by simpa only [norm_zero] using hδ) y
    exact h.unique (canonicalBiparameterFamily_active_source_derivative R p hp q y)
  obtain ⟨hV, hVD⟩ := harmonicPlane_sourceVarF_spatialJets R p hp q
  have hd : DifferentiableAt ℝ (varF (harmonicPlane R p q)) (z : ℂ) :=
    (hV.differentiableOn (by norm_num)).differentiableAt
      (isOpen_upperHalf.mem_nhds z.im_pos)
  have hd' : DifferentiableAt ℝ (fun y : ℂ => ahVar β (F y)) (z : ℂ) := by
    rw [he]
    exact hd
  have hD := hreal 0 (by simpa only [norm_zero] using hε) z (Or.inl z.im_pos) hd'
  change ∀ v : ℂ, ‖v‖ = 1 →
    HasDerivAt (fun s : ℂ => fderiv ℝ (canonicalBiparameterFamily R p q s 0) z v)
      (fderiv ℝ (fun y : ℂ => ahVar β (F y)) z v) 0 at hD
  rw [he] at hD
  have hz := ((hD 1 (by simp)).sub ((hD I (by simp)).const_mul I)).div_const 2
  have hb := ((hD 1 (by simp)).add ((hD I (by simp)).const_mul I)).div_const 2
  refine ⟨hz, ?_⟩
  change HasDerivAt (fun s : ℂ => dzbar (canonicalBiparameterFamily R p q s 0) z)
    (dzbar (varF (harmonicPlane R p q)) z) 0 at hb
  simpa only [(hVD z z.im_pos).1] using hb

/-- The actual passive-axis spatial parameter derivatives are the holomorphic
primitive derivative and zero. -/
theorem canonicalBiparameterFamily_passive_spatial_source_jets
    {Γ : Subgroup GammaMeasurableBeltrami.Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (z : ℍ) :
    HasDerivAt (fun t : ℂ => dz (canonicalBiparameterFamily R p q 0 t) z)
      (deriv (varPhi (harmonicPlane R p q)) z) 0 ∧
    HasDerivAt (fun t : ℂ => dzbar (canonicalBiparameterFamily R p q 0 t) z) 0 0 := by
  obtain ⟨k, hk, hμ⟩ := harmonicPlane_beltrami_bound R p hp q
  have hN : normalizedCauchyTOn upperHalf (harmonicPlane R p q) =
      varF (harmonicPlane R p q) := by
    rw [← actual_active_variation_eq_normalized R p q]
    funext y
    exact (actual_point_parameter_variation R p hp q y).unique
      (canonicalBiparameterFamily_active_source_derivative R p hp q y)
  have hPhi : (fun y : ℂ =>
      conj (normalizedCauchyTOn upperHalf (harmonicPlane R p q) (conj y))) =
      varPhi (harmonicPlane R p q) := by
    rw [hN]
    exact (sourceVarPhi_reflection hk hμ).symm
  have hder := actual_passive_deriv_first_variation R p hp q z
  rw [hPhi] at hder
  obtain ⟨ε, hε, hhol⟩ := actual_passive_conformal_data R p hp q
  have heDz : (fun t : ℂ => dz (canonicalBiparameterFamily R p q 0 t) z) =ᶠ[𝓝 0]
      fun t => deriv (canonicalBiparameterFamily R p q 0 t) z := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hε] with t ht
    exact dz_eq_deriv ((hhol t ht).2.differentiableAt
      (isOpen_upperHalf.mem_nhds z.im_pos))
  have heBar : (fun t : ℂ => dzbar (canonicalBiparameterFamily R p q 0 t) z) =ᶠ[𝓝 0]
      fun _ => (0 : ℂ) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hε] with t ht
    exact (cauchyRiemann_iff.1 ((hhol t ht).2.differentiableAt
      (isOpen_upperHalf.mem_nhds z.im_pos))).2
  exact ⟨hder.congr_of_eventuallyEq heDz,
    (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq heBar⟩

/-- The spatial z derivative of the same original symmetric family has the
full real Eichler parameter jet. -/
theorem canonicalFamily_eichlerDzJet
    {Γ : Subgroup GammaMeasurableBeltrami.Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (z : ℍ) :
    HasFDerivAt (fun t : ℂ => dz (canonicalFamily R p q t) z)
      (eichlerDzJet (canonicalEichlerPrimitive R p q) z) 0 := by
  obtain ⟨ε, hε, hreg⟩ := canonicalBiparameterFamily_spatialJets_joint_contDiff R p hp q z
  have hG : HasFDerivAt
      (fun P : ℂ × ℂ => dz (canonicalBiparameterFamily R p q P.1 P.2) z)
      (fderiv ℂ (fun P : ℂ × ℂ => dz (canonicalBiparameterFamily R p q P.1 P.2) z)
        ((0 : ℂ), (0 : ℂ))) ((0 : ℂ), (0 : ℂ)) :=
    ((hreg 1).1.differentiableOn_one.differentiableAt
      (isOpen_ball.mem_nhds (by simpa using hε))).hasFDerivAt
  have ha := (canonicalBiparameterFamily_active_spatial_source_jets R p hp q z).1
  have hb := (canonicalBiparameterFamily_passive_spatial_source_jets R p hp q z).1
  have h := hasFDerivAt_conjugateDiagonal hG ha hb
  simp only [canonicalBiparameterFamily_diagonal] at h
  have hψ : canonicalEichlerPrimitive R p q =
      fun w : ℂ => (-2 : ℂ) * varPhi (harmonicPlane R p q) w := rfl
  convert h using 1
  ext a
  simp only [eichlerDzJet, hψ, deriv_const_mul_field',
    sub_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    map_mul, map_neg, map_ofNat]
  rw [((harmonicPlane_sourceVarF_spatialJets R p hp q).2 z z.im_pos).2,
    Complex.sub_conj]
  push_cast
  ring

/-- The spatial conjugate derivative of the same original symmetric family
has the actual original harmonic coefficient as its real parameter jet. -/
theorem canonicalFamily_eichlerDzbarJet
    {Γ : Subgroup GammaMeasurableBeltrami.Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (z : ℍ) :
    HasFDerivAt (fun t : ℂ => dzbar (canonicalFamily R p q t) z)
      (ContinuousLinearMap.mul ℝ ℂ (harmonicPlane R p q z)) 0 := by
  obtain ⟨ε, hε, hreg⟩ := canonicalBiparameterFamily_spatialJets_joint_contDiff R p hp q z
  have hG : HasFDerivAt
      (fun P : ℂ × ℂ => dzbar (canonicalBiparameterFamily R p q P.1 P.2) z)
      (fderiv ℂ (fun P : ℂ × ℂ => dzbar (canonicalBiparameterFamily R p q P.1 P.2) z)
        ((0 : ℂ), (0 : ℂ))) ((0 : ℂ), (0 : ℂ)) :=
    ((hreg 1).2.differentiableOn_one.differentiableAt
      (isOpen_ball.mem_nhds (by simpa using hε))).hasFDerivAt
  have ha := (canonicalBiparameterFamily_active_spatial_source_jets R p hp q z).2
  have hb := (canonicalBiparameterFamily_passive_spatial_source_jets R p hp q z).2
  have h := hasFDerivAt_conjugateDiagonal hG ha hb
  simpa [canonicalBiparameterFamily_diagonal] using h

end LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation
