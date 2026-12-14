/-
Adapted from the complete local factorization and spatial Cauchy proofs in
TakhtajanTeo/Ch1/WRegFoundation.lean and
GroupInverseLimit.kn6_inverse_locallyUniform,
xiaodaonaoyangyang-prog/takhtajan_teo_wp, commit
8f343944cb72613d5e5b76e23e6717ee06079637 (Apache-2.0).
Original names, proof bodies and source owner markers are retained:
[W1] / 下属1 for the local representation and spatial assembly,
[W4] / 下属4 for integral and cutoff helpers, and [W5] / 下属5 for
normalized-family continuity. Only imports, the module boundary, the
deprecated finite-sum continuity name and an unused local binder are adapted.
The consumer is the actual finite harmonic coefficient family off the real
axis. No global Jacobian-positivity or model-space regularity block is used.
-/
module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.SmoothCompactBeltramiFamily
public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.QCVariationPlane
public import LowDimensionalTopology.External.LiZhongQC.Ch10.S34_BersFiberSpace

/-! # Local Beltrami factorization and continuous spatial derivatives -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Complex Set MeasureTheory Metric Filter Topology
open scoped ENNReal ComplexConjugate Classical Real

namespace TakhtajanTeo
open LiZhongQC

/-- Inversion preserves locally uniform convergence of plane homeomorphisms
when the limiting map is also a plane homeomorphism. -/
theorem kn6_inverse_locallyUniform
    {Fn : ℕ → (ℂ ≃ₜ ℂ)} {F : ℂ ≃ₜ ℂ}
    (hlim : TendstoLocallyUniformly (fun n => (Fn n : ℂ → ℂ))
      (F : ℂ → ℂ) atTop) :
    TendstoLocallyUniformly (fun n => ((Fn n).symm : ℂ → ℂ))
      (F.symm : ℂ → ℂ) atTop := by
  classical
  have hcompact := tendstoLocallyUniformly_iff_forall_isCompact.mp hlim
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hbad
  rw [not_eventually] at hbad
  obtain ⟨σ, hσ, hσbad⟩ := extraction_of_frequently_atTop hbad
  have hwitness : ∀ n, ∃ y ∈ K, ε ≤ dist (F.symm y) ((Fn (σ n)).symm y) := by
    intro n
    have h := hσbad n
    push Not at h
    exact h
  choose y hy herr using hwitness
  obtain ⟨z, -, τ, hτ, hz⟩ := hK.tendsto_subseq hy
  have hmono : StrictMono (σ ∘ τ) := hσ.comp hτ
  have hsub : ∀ C : Set ℂ, IsCompact C →
      TendstoUniformlyOn (fun n => (Fn (σ (τ n)) : ℂ → ℂ))
        (F : ℂ → ℂ) atTop C := by
    intro C hC u hu
    exact hmono.tendsto_atTop.eventually (hcompact C hC u hu)
  have htarget : Tendsto (fun n => y (τ n)) atTop (𝓝 (F (F.symm z))) := by
    simpa [Function.comp_def] using hz
  have hinv := LiZhongQC.b34_b_inv_tendsto
    (F := fun n => (Fn (σ (τ n)) : ℂ → ℂ)) (f := (F : ℂ → ℂ))
    (fun n => (Fn (σ (τ n))).isOpenMap)
    (fun n => (Fn (σ (τ n))).continuous)
    (fun n => (Fn (σ (τ n))).injective) F.continuous F.injective hsub
    (w := fun n => (Fn (σ (τ n))).symm (y (τ n))) htarget
    (fun n => (Fn (σ (τ n))).apply_symm_apply (y (τ n)))
  have hdist : Tendsto
      (fun n => dist (F.symm (y (τ n))) ((Fn (σ (τ n))).symm (y (τ n))))
      atTop (𝓝 (0 : ℝ)) := by
    simpa [Function.comp_def] using ((F.symm.continuous.tendsto z).comp hz).dist hinv
  obtain ⟨n, hn⟩ := (hdist.eventually (gt_mem_nhds hε)).exists
  exact (not_lt_of_ge (herr (τ n))) hn

/-- (B1) `[W4]` Differentiation under the integral sign, `C^n` version: a finite-measure family that is `C^n` on
an open set, with `j`-th derivatives (`j ≤ n`) bounded on compacts uniformly in the parameter and measurable in the
parameter, has a `C^n` integral. -/
theorem wr_contDiffOn_integral {α : Type*} [MeasurableSpace α] {ρ : Measure α} [IsFiniteMeasure ρ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U)
    {F : α → E → ℂ} {n : ℕ} (hF : ∀ x, ContDiffOn ℝ n (F x) U)
    (hmeas : ∀ j ≤ n, ∀ y ∈ U, AEStronglyMeasurable (fun x => iteratedFDeriv ℝ j (F x) y) ρ)
    (hbd : ∀ j ≤ n, ∀ K ⊆ U, IsCompact K → ∃ C, ∀ x, ∀ y ∈ K, ‖iteratedFDeriv ℝ j (F x) y‖ ≤ C) :
    ContDiffOn ℝ n (fun y => ∫ x, F x y ∂ρ) U := by
  have hUD : UniqueDiffOn ℝ U := hU.uniqueDiffOn
  -- uniform bounds on a closed ball around each point
  have hloc : ∀ j ≤ n, ∀ y ∈ U, ∃ ε > 0, closedBall y ε ⊆ U ∧
      ∃ C, ∀ x, ∀ z ∈ closedBall y ε, ‖iteratedFDeriv ℝ j (F x) z‖ ≤ C := by
    intro j hj y hy
    obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hy)
    obtain ⟨C, hC⟩ := hbd j hj _ hsub (isCompact_closedBall y ε)
    exact ⟨ε, hε, hsub, C, hC⟩
  -- regularity of each integrand's derivatives
  have hdiff : ∀ j < n, ∀ x, ∀ z ∈ U,
      HasFDerivAt (iteratedFDeriv ℝ j (F x)) (fderiv ℝ (iteratedFDeriv ℝ j (F x)) z) z := by
    intro j hj x z hz
    have h1 := (hF x).differentiableOn_iteratedFDerivWithin (m := j) (by exact_mod_cast hj) hUD
    have h2 : DifferentiableOn ℝ (iteratedFDeriv ℝ j (F x)) U :=
      h1.congr fun w hw => (iteratedFDerivWithin_of_isOpen j hU hw).symm
    exact ((h2 z hz).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  have hcont : ∀ j ≤ n, ∀ x, ∀ z ∈ U, ContinuousAt (iteratedFDeriv ℝ j (F x)) z := by
    intro j hj x z hz
    have h1 := (hF x).continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast hj) hUD
    have h2 : ContinuousOn (iteratedFDeriv ℝ j (F x)) U :=
      h1.congr fun w hw => (iteratedFDerivWithin_of_isOpen j hU hw).symm
    exact h2.continuousAt (hU.mem_nhds hz)
  have hint : ∀ j ≤ n, ∀ y ∈ U, Integrable (fun x => iteratedFDeriv ℝ j (F x) y) ρ := by
    intro j hj y hy
    obtain ⟨C, hC⟩ := hbd j hj {y} (singleton_subset_iff.mpr hy) isCompact_singleton
    exact Integrable.of_bound (hmeas j hj y hy) C (ae_of_all _ fun x => hC x y rfl)
  have hmeas' : ∀ j < n, ∀ y ∈ U,
      AEStronglyMeasurable (fun x => fderiv ℝ (iteratedFDeriv ℝ j (F x)) y) ρ := by
    intro j hj y hy
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) ℂ
    have e : (fun x => fderiv ℝ (iteratedFDeriv ℝ j (F x)) y) =
        fun x => L (iteratedFDeriv ℝ (j + 1) (F x) y) := by
      funext x
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
    rw [e]
    exact L.continuous.comp_aestronglyMeasurable (hmeas (j + 1) (by omega) y hy)
  -- differentiation under the integral sign, one order at a time
  have hD : ∀ j < n, ∀ y ∈ U, HasFDerivAt (fun y => ∫ x, iteratedFDeriv ℝ j (F x) y ∂ρ)
      (∫ x, fderiv ℝ (iteratedFDeriv ℝ j (F x)) y ∂ρ) y := by
    intro j hj y hy
    obtain ⟨ε, hε, hsub, C, hC⟩ := hloc (j + 1) (by omega) y hy
    have hs : ball y ε ∈ 𝓝 y := ball_mem_nhds y hε
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => C)
      (F := fun z x => iteratedFDeriv ℝ j (F x) z) (F' := fun z x => fderiv ℝ (iteratedFDeriv ℝ j (F x)) z) hs ?_
      (hint j hj.le y hy) (hmeas' j hj y hy) ?_ (integrable_const C) ?_
    · filter_upwards [hs] with z hz using hmeas j hj.le z (hsub (ball_subset_closedBall hz))
    · exact ae_of_all _ fun x z hz => by
        rw [norm_fderiv_iteratedFDeriv]
        exact hC x z (ball_subset_closedBall hz)
    · exact ae_of_all _ fun x z hz => hdiff j hj x z (hsub (ball_subset_closedBall hz))
  -- the iterated derivatives of the integral are the integrals of the iterated derivatives
  have hEq : ∀ m ≤ n, EqOn (iteratedFDerivWithin ℝ m (fun y => ∫ x, F x y ∂ρ) U)
      (fun y => ∫ x, iteratedFDeriv ℝ m (F x) y ∂ρ) U := by
    intro m
    induction m with
    | zero =>
      intro _ y _
      rw [iteratedFDerivWithin_zero_eq_comp]
      simp only [Function.comp_apply, iteratedFDeriv_zero_eq_comp]
      exact ((continuousMultilinearCurryFin0 ℝ E ℂ).symm.toLinearIsometry.integral_comp_comm _).symm
    | succ m ih =>
      intro hm y hy
      rw [iteratedFDerivWithin_succ_eq_comp_left]
      simp only [Function.comp_apply, iteratedFDeriv_succ_eq_comp_left]
      have hfd : fderivWithin ℝ (iteratedFDerivWithin ℝ m (fun y => ∫ x, F x y ∂ρ) U) U y =
          ∫ x, fderiv ℝ (iteratedFDeriv ℝ m (F x)) y ∂ρ := by
        rw [fderivWithin_of_isOpen hU hy]
        have hev : iteratedFDerivWithin ℝ m (fun y => ∫ x, F x y ∂ρ) U =ᶠ[𝓝 y]
            fun y => ∫ x, iteratedFDeriv ℝ m (F x) y ∂ρ :=
          Filter.eventually_of_mem (hU.mem_nhds hy) (ih (by omega))
        rw [hev.fderiv_eq]
        exact (hD m (by omega) y hy).fderiv
      rw [hfd]
      exact (LinearIsometry.integral_comp_comm
        (X := α) (μ := ρ) (𝕜 := ℝ) (E := E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℂ)
        (F := ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => E) ℂ)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) ℂ).symm.toLinearIsometry _).symm
  have key := contDiffOn_of_continuousOn_differentiableOn (𝕜 := ℝ) (f := fun y => ∫ x, F x y ∂ρ) (s := U)
    (n := (n : ℕ∞)) ?_ ?_
  · exact_mod_cast key
  · intro m hm
    have hm' : m ≤ n := by exact_mod_cast hm
    refine ContinuousOn.congr ?_ (hEq m hm')
    intro y hy
    apply ContinuousAt.continuousWithinAt
    obtain ⟨ε, hε, hsub, C, hC⟩ := hloc m hm' y hy
    have hs : closedBall y ε ∈ 𝓝 y := closedBall_mem_nhds y hε
    exact continuousAt_of_dominated (bound := fun _ => C)
      (by filter_upwards [hs] with z hz using hmeas m hm' z (hsub hz))
      (by filter_upwards [hs] with z hz using ae_of_all _ fun x => hC x z hz)
      (integrable_const C) (ae_of_all _ fun x => hcont m hm' x y hy)
  · intro m hm
    have hm' : m < n := by exact_mod_cast hm
    refine DifferentiableOn.congr ?_ (hEq m hm'.le)
    intro y hy
    exact (hD m hm' y hy).differentiableAt.differentiableWithinAt

/-- The linear part `v ↦ v₁m₁ + v₂m₂` is bounded by `(|k₁| + |k₂|)‖v‖`. -/
theorem wr_coeff_lin {m₁ m₂ : ℂ → ℂ} {k₁ k₂ : ℝ} (hm₁ : IsBeltramiCoeff m₁ univ k₁)
    (hm₂ : IsBeltramiCoeff m₂ univ k₂) (v : ℂ × ℂ) :
    IsBeltramiCoeff (fun u => v.1 * m₁ u + v.2 * m₂ u) univ ((|k₁| + |k₂|) * ‖v‖) := by
  refine ⟨(hm₁.1.const_mul v.1).add (hm₂.1.const_mul v.2), ?_⟩
  filter_upwards [hm₁.2, hm₂.2] with u h₁ h₂
  have hv1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have hv2 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
  calc ‖v.1 * m₁ u + v.2 * m₂ u‖ ≤ ‖v.1‖ * ‖m₁ u‖ + ‖v.2‖ * ‖m₂ u‖ := by
        rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
    _ ≤ ‖v‖ * |k₁| + ‖v‖ * |k₂| :=
        add_le_add (mul_le_mul hv1 (h₁.trans (le_abs_self _)) (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul hv2 (h₂.trans (le_abs_self _)) (norm_nonneg _) (norm_nonneg _))
    _ = (|k₁| + |k₂|) * ‖v‖ := by ring

theorem wr_coeff_nonneg {m : ℂ → ℂ} {k : ℝ} (hk : k < 1) (hm : IsBeltramiCoeff m univ k) :
    IsBeltramiCoeff m univ (max k 0) ∧ 0 ≤ max k 0 ∧ max k 0 < 1 :=
  ⟨⟨hm.1, hm.2.mono fun _ hu => hu.trans (le_max_left _ _)⟩, le_max_right _ _, max_lt hk one_pos⟩

/-- The normalized solution of a coefficient bounded by `k < 1` is `K`-qc for `K ≥ (1 + k)/(1 - k)`. -/
theorem wr_ns_qc {m : ℂ → ℂ} {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (hm : IsBeltramiCoeff m univ k) {K : ℝ}
    (hK : (1 + k) / (1 - k) ≤ K) : IsKQCNormalizedPlane (normalizedSolution m) K := by
  obtain ⟨f, hf, hfK, -⟩ := thm13_7_normalized_existence hk0 hk1 hm
  rw [QCV.qcv_ns_eq hk0 hk1 hm hf]
  exact ⟨hfK.mono hK, hf.2.1, hf.2.2.1, hf.2.2.2.1⟩

/-- Joint complex differentiability in `P = (a, b)` at a point where the coefficient is bounded by `k < 1`. -/
theorem wr_ns2_diffAt {m₁ m₂ : ℂ → ℂ} {k₁ k₂ : ℝ} (hm₁ : IsBeltramiCoeff m₁ univ k₁)
    (hm₂ : IsBeltramiCoeff m₂ univ k₂) {P₀ : ℂ × ℂ} {k : ℝ} (hk : k < 1)
    (hP₀ : IsBeltramiCoeff (fun u => P₀.1 * m₁ u + P₀.2 * m₂ u) univ k) (z : ℂ) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ => normalizedSolution (fun u => p.1 * m₁ u + p.2 * m₂ u) z) P₀ := by
  obtain ⟨h0, hk0, hk1⟩ := wr_coeff_nonneg hk hP₀
  obtain ⟨L, hL, -⟩ := QCV.qcv_plane_two_param_general (by positivity) hk0 hk1 h0 (wr_coeff_lin hm₁ hm₂) z
  exact hL.differentiableAt

/-- Locally uniform bound `k < 1` near a parameter where the coefficient is bounded by `k₀ < 1`. -/
theorem wr_loc_unif {m₁ m₂ : ℂ → ℂ} {k₁ k₂ : ℝ} (hm₁ : IsBeltramiCoeff m₁ univ k₁)
    (hm₂ : IsBeltramiCoeff m₂ univ k₂) {P₀ : ℂ × ℂ} {k₀ : ℝ} (hk₀ : k₀ < 1)
    (h₀ : IsBeltramiCoeff (fun u => P₀.1 * m₁ u + P₀.2 * m₂ u) univ k₀) :
    ∃ δ > 0, ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ P : ℂ × ℂ, dist P P₀ < δ →
      IsBeltramiCoeff (fun u => P.1 * m₁ u + P.2 * m₂ u) univ k := by
  obtain ⟨h0, hk0, hk1⟩ := wr_coeff_nonneg hk₀ h₀
  have hM : 0 < |k₁| + |k₂| + 1 := by positivity
  have hδ : 0 < (1 - max k₀ 0) / (2 * (|k₁| + |k₂| + 1)) := div_pos (by linarith) (by positivity)
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = (1 - max k₀ 0) / (2 * (|k₁| + |k₂| + 1)) := ⟨_, rfl⟩
  rw [← hδdef] at hδ
  have hMδ : (|k₁| + |k₂| + 1) * δ = (1 - max k₀ 0) / 2 := by
    rw [hδdef, mul_div_assoc', mul_comm (2 : ℝ), mul_div_mul_left _ _ hM.ne']
  refine ⟨δ, hδ, max k₀ 0 + (|k₁| + |k₂|) * δ, add_nonneg hk0 (mul_nonneg (by positivity) hδ.le), ?_,
    fun P hP => ?_⟩
  · have : (|k₁| + |k₂|) * δ ≤ (|k₁| + |k₂| + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
    linarith
  · have hT := wr_coeff_lin hm₁ hm₂ (P - P₀)
    refine ⟨(hm₁.1.const_mul P.1).add (hm₂.1.const_mul P.2), ?_⟩
    filter_upwards [h0.2, hT.2] with u h1 h2
    have he : P.1 * m₁ u + P.2 * m₂ u =
        (P₀.1 * m₁ u + P₀.2 * m₂ u) + ((P - P₀).1 * m₁ u + (P - P₀).2 * m₂ u) := by
      simp only [Prod.fst_sub, Prod.snd_sub]; ring
    rw [he]
    have hn : ‖P - P₀‖ ≤ δ := by rw [← dist_eq_norm]; exact hP.le
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ max k₀ 0 + (|k₁| + |k₂|) * δ :=
          add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_left hn (by positivity)))

/-- Locally uniform convergence of the normalized solutions along `Pₙ → P₀ ∈ W`. -/
theorem wr_ns2_luc {m₁ m₂ : ℂ → ℂ} {k₁ k₂ : ℝ} (hm₁ : IsBeltramiCoeff m₁ univ k₁)
    (hm₂ : IsBeltramiCoeff m₂ univ k₂) {W : Set (ℂ × ℂ)}
    (hWk : ∀ P ∈ W, ∃ k < 1, IsBeltramiCoeff (fun u => P.1 * m₁ u + P.2 * m₂ u) univ k)
    {P₀ : ℂ × ℂ} (hP₀ : P₀ ∈ W) {Ps : ℕ → ℂ × ℂ} (hlim : Tendsto Ps atTop (𝓝 P₀)) :
    TendstoLocallyUniformly (fun n => normalizedSolution (fun u => (Ps n).1 * m₁ u + (Ps n).2 * m₂ u))
      (normalizedSolution (fun u => P₀.1 * m₁ u + P₀.2 * m₂ u)) atTop := by
  obtain ⟨k₀, hk₀, h₀⟩ := hWk _ hP₀
  obtain ⟨δ, hδ, k, hk0, hk1, hP⟩ := wr_loc_unif hm₁ hm₂ hk₀ h₀
  have hpt : ∀ z, Tendsto (fun n => normalizedSolution (fun u => (Ps n).1 * m₁ u + (Ps n).2 * m₂ u) z) atTop
      (𝓝 (normalizedSolution (fun u => P₀.1 * m₁ u + P₀.2 * m₂ u) z)) := fun z =>
    (wr_ns2_diffAt hm₁ hm₂ hk₀ h₀ z).continuousAt.tendsto.comp hlim
  have hqc : ∀ᶠ n in atTop, IsKQCNormalizedPlane
      (normalizedSolution (fun u => (Ps n).1 * m₁ u + (Ps n).2 * m₂ u)) ((1 + k) / (1 - k)) := by
    filter_upwards [hlim.eventually (ball_mem_nhds P₀ hδ)] with n hn
    exact wr_ns_qc hk0 hk1 (hP _ hn) le_rfl
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro S hS
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨N, hN⟩ := eventually_atTop.1 hqc
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (hcon.and_eventually (eventually_ge_atTop N))
  have hK' : ∀ n, IsKQCNormalizedPlane
      (normalizedSolution (fun u => (Ps (φ n)).1 * m₁ u + (Ps (φ n)).2 * m₂ u)) ((1 + k) / (1 - k)) :=
    fun n => hN _ (hbad n).2
  obtain ⟨ψ, hψ, G, hG⟩ := UniversalTeichmuller.ut2_nf_extract hK'
  have hGeq : G = normalizedSolution (fun u => P₀.1 * m₁ u + P₀.2 * m₂ u) := by
    funext w
    exact tendsto_nhds_unique
      ((tendstoLocallyUniformly_iff_forall_isCompact.1 hG {w} isCompact_singleton).tendsto_at (mem_singleton w))
      ((hpt w).comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop))
  rw [hGeq] at hG
  have hU := Metric.tendstoUniformlyOn_iff.1 (tendstoLocallyUniformly_iff_forall_isCompact.1 hG S hS) ε hε
  obtain ⟨n, hn⟩ := hU.exists
  exact (hbad (ψ n)).1 hn

/-! ## Part C — two-parameter normalized family: holomorphy, continuity, inverse `[W5]` -/

/-- (C1) `[W5]` Separate holomorphy in each parameter (via `thm13_8_ahlfors_bers_holomorphic`, locally uniform `k`). -/
theorem wr_ns2_holo {m₁ m₂ : ℂ → ℂ} {k₁ k₂ : ℝ} (hm₁ : IsBeltramiCoeff m₁ univ k₁) (hm₂ : IsBeltramiCoeff m₂ univ k₂)
    {W : Set (ℂ × ℂ)} (hW : IsOpen W)
    (hWk : ∀ P ∈ W, ∃ k < 1, IsBeltramiCoeff (fun u => P.1 * m₁ u + P.2 * m₂ u) univ k) (z : ℂ) :
    (∀ b : ℂ, DifferentiableOn ℂ (fun a => normalizedSolution (fun u => a * m₁ u + b * m₂ u) z) {a | (a, b) ∈ W}) ∧
      ∀ a : ℂ, DifferentiableOn ℂ (fun b => normalizedSolution (fun u => a * m₁ u + b * m₂ u) z) {b | (a, b) ∈ W} := by
  -- `hW` is not needed: the proof gives complex differentiability at every point of `W`
  -- (`qcv_plane_two_param_general`), not only on its interior.
  have _hW := hW
  refine ⟨fun b a ha => ?_, fun a b hb => ?_⟩
  · obtain ⟨k, hk, hP⟩ := hWk _ ha
    have hf : DifferentiableAt ℂ (fun t : ℂ => (t, b)) a := by fun_prop
    exact (DifferentiableAt.comp (g := fun p : ℂ × ℂ =>
      normalizedSolution (fun u => p.1 * m₁ u + p.2 * m₂ u) z) a (wr_ns2_diffAt hm₁ hm₂ hk hP z)
      hf).differentiableWithinAt
  · obtain ⟨k, hk, hP⟩ := hWk _ hb
    have hf : DifferentiableAt ℂ (fun t : ℂ => (a, t)) b := by fun_prop
    exact (DifferentiableAt.comp (g := fun p : ℂ × ℂ =>
      normalizedSolution (fun u => p.1 * m₁ u + p.2 * m₂ u) z) b (wr_ns2_diffAt hm₁ hm₂ hk hP z)
      hf).differentiableWithinAt

/-- (C2) `[W5]` Joint continuity in `(P, z)` (pointwise continuity plus normal families, as in `acc_WB_luc`). -/
theorem wr_ns2_cont {m₁ m₂ : ℂ → ℂ} {k₁ k₂ : ℝ} (hm₁ : IsBeltramiCoeff m₁ univ k₁) (hm₂ : IsBeltramiCoeff m₂ univ k₂)
    {W : Set (ℂ × ℂ)} (hW : IsOpen W)
    (hWk : ∀ P ∈ W, ∃ k < 1, IsBeltramiCoeff (fun u => P.1 * m₁ u + P.2 * m₂ u) univ k) :
    ContinuousOn (fun q : (ℂ × ℂ) × ℂ => normalizedSolution (fun u => q.1.1 * m₁ u + q.1.2 * m₂ u) q.2)
      (W ×ˢ univ) := by
  -- `hW` is not needed (continuity within `W ×ˢ univ` holds at every point of `W`).
  have _hW := hW
  rintro ⟨P₀, z₀⟩ ⟨hP₀, -⟩
  show Tendsto _ (𝓝[W ×ˢ univ] (P₀, z₀)) _
  rw [Filter.tendsto_iff_seq_tendsto]
  intro x hx
  have hx' := tendsto_nhdsWithin_iff.mp hx
  have h1 : Tendsto (fun n => (x n).1) atTop (𝓝 P₀) := (continuous_fst.tendsto _).comp hx'.1
  have h2 : Tendsto (fun n => (x n).2) atTop (𝓝 z₀) := (continuous_snd.tendsto _).comp hx'.1
  have hL := wr_ns2_luc hm₁ hm₂ hWk hP₀ h1
  obtain ⟨k₀, hk₀, h₀⟩ := hWk _ hP₀
  obtain ⟨h0, hk0, hk1⟩ := wr_coeff_nonneg hk₀ h₀
  have hc : Continuous (normalizedSolution (fun u => P₀.1 * m₁ u + P₀.2 * m₂ u)) :=
    continuousOn_univ.1 (wr_ns_qc hk0 hk1 h0 le_rfl).1.2.2.1.1
  exact hL.tendsto_comp hc.continuousAt h2

/-- `invFun` of a function realized by a homeomorphism is the inverse homeomorphism. -/
theorem wr_invFun_eq {f : ℂ → ℂ} {e : ℂ ≃ₜ ℂ} (he : ⇑e = f) (y : ℂ) : Function.invFun f y = e.symm y := by
  subst he
  apply e.injective
  rw [Homeomorph.apply_symm_apply]
  exact Function.invFun_eq (e.surjective y)

/-- (C3) `[W5]` Joint continuity of the inverse maps. -/
theorem wr_ns2_inv_cont {m₁ m₂ : ℂ → ℂ} {k₁ k₂ : ℝ} (hm₁ : IsBeltramiCoeff m₁ univ k₁)
    (hm₂ : IsBeltramiCoeff m₂ univ k₂) {W : Set (ℂ × ℂ)} (hW : IsOpen W)
    (hWk : ∀ P ∈ W, ∃ k < 1, IsBeltramiCoeff (fun u => P.1 * m₁ u + P.2 * m₂ u) univ k) :
    ContinuousOn (fun q : (ℂ × ℂ) × ℂ =>
      Function.invFun (normalizedSolution fun u => q.1.1 * m₁ u + q.1.2 * m₂ u) q.2) (W ×ˢ univ) := by
  -- `hW` is not needed (continuity within `W ×ˢ univ` holds at every point of `W`).
  have _hW := hW
  rintro ⟨P₀, z₀⟩ ⟨hP₀, -⟩
  show Tendsto _ (𝓝[W ×ˢ univ] (P₀, z₀)) _
  rw [Filter.tendsto_iff_seq_tendsto]
  intro x hx
  have hx' := tendsto_nhdsWithin_iff.mp hx
  have h1 : Tendsto (fun n => (x n).1) atTop (𝓝 P₀) := (continuous_fst.tendsto _).comp hx'.1
  have h2 : Tendsto (fun n => (x n).2) atTop (𝓝 z₀) := (continuous_snd.tendsto _).comp hx'.1
  have hL := wr_ns2_luc hm₁ hm₂ hWk hP₀ h1
  obtain ⟨N, hN⟩ := eventually_atTop.1 hx'.2
  have he : ∀ n, ∃ e : ℂ ≃ₜ ℂ,
      ⇑e = normalizedSolution (fun u => (x (n + N)).1.1 * m₁ u + (x (n + N)).1.2 * m₂ u) := by
    intro n
    obtain ⟨k, hk, hP⟩ := hWk _ (hN (n + N) (by omega)).1
    obtain ⟨h0, hk0, hk1⟩ := wr_coeff_nonneg hk hP
    have h := wr_ns_qc hk0 hk1 h0 le_rfl
    exact t1_homeomorph h.1 h.2.1
  choose E hE using he
  obtain ⟨k₀, hk₀, h₀⟩ := hWk _ hP₀
  obtain ⟨h0, hk0, hk1⟩ := wr_coeff_nonneg hk₀ h₀
  have hW0 := wr_ns_qc hk0 hk1 h0 le_rfl
  obtain ⟨e₀, he₀⟩ := t1_homeomorph hW0.1 hW0.2.1
  have hLE : TendstoLocallyUniformly (fun n => ⇑(E n)) ⇑e₀ atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact] at hL ⊢
    intro K hK
    have h := hL K hK
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε
    filter_upwards [(tendsto_add_atTop_nat N).eventually (h ε hε)] with n hn
    intro z hz
    rw [he₀, hE n]
    exact hn z hz
  have hinv := kn6_inverse_locallyUniform hLE
  have h2' : Tendsto (fun n => (x (n + N)).2) atTop (𝓝 z₀) := (tendsto_add_atTop_iff_nat N).2 h2
  have hlim := hinv.tendsto_comp e₀.symm.continuous.continuousAt h2'
  have hval : Function.invFun (normalizedSolution fun u => P₀.1 * m₁ u + P₀.2 * m₂ u) z₀ = e₀.symm z₀ :=
    wr_invFun_eq he₀ z₀
  show Tendsto (fun n => Function.invFun (normalizedSolution fun u => (x n).1.1 * m₁ u + (x n).1.2 * m₂ u)
    (x n).2) atTop (𝓝 (Function.invFun (normalizedSolution fun u => P₀.1 * m₁ u + P₀.2 * m₂ u) z₀))
  rw [hval, ← tendsto_add_atTop_iff_nat N]
  refine hlim.congr fun n => ?_
  show (E n).symm (x (n + N)).2 = _
  rw [wr_invFun_eq (hE n)]

/-- A cutoff times a coefficient smooth on `Ω`, with the cutoff supported in `Ω`, is smooth on `ℂ`. -/
theorem wr_cutoff_mul_contDiff {Ω : Set ℂ} (hΩ : IsOpen Ω) {m : ℂ → ℂ}
    (hs : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m Ω) {χ : ℂ → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hsupp : tsupport χ ⊆ Ω) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => (χ z : ℂ) * m z) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Ω
  · have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => (χ z : ℂ)) x :=
      (ofRealCLM.contDiff.comp hχ).contDiffAt
    exact h1.mul (hs.contDiffAt (hΩ.mem_nhds hx))
  · have hx' : x ∉ tsupport χ := fun h => hx (hsupp h)
    have hev : (fun z => (χ z : ℂ) * m z) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx'] with z hz
      simp only [Pi.zero_apply] at hz
      simp [hz]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- An a.e. bound of a function continuous on an open set holds everywhere on it. -/
theorem wr_ae_bound_on {μ : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : ContinuousOn μ Ω) {k : ℝ}
    (h : ∀ᵐ z, ‖μ z‖ ≤ k) : ∀ z ∈ Ω, ‖μ z‖ ≤ k := by
  intro z hz
  by_contra hlt
  have hlt' : k < ‖μ z‖ := not_le.mp hlt
  have hca : ContinuousAt (fun y => ‖μ y‖) z :=
    continuous_norm.continuousAt.comp (hc.continuousAt (hΩ.mem_nhds hz))
  have hev : {y | k < ‖μ y‖} ∈ 𝓝 z := hca.eventually (eventually_gt_nhds hlt')
  have hpos := Measure.measure_pos_of_mem_nhds volume hev
  have hzero : volume {y | ¬ ‖μ y‖ ≤ k} = 0 := ae_iff.mp h
  simp only [not_le] at hzero
  exact hpos.ne' hzero

/-- Restriction of a Beltrami coefficient on `ℂ` to a subset. -/
theorem wr_bc_restrict {m : ℂ → ℂ} {k : ℝ} (hm : IsBeltramiCoeff m univ k) (D : Set ℂ) :
    IsBeltramiCoeff m D k :=
  ⟨hm.1.mono_measure (Measure.restrict_mono (subset_univ D) le_rfl),
    hm.2.filter_mono (ae_mono (Measure.restrict_mono (subset_univ D) le_rfl))⟩

/-- The normalized solution of `m` is a generalized homeomorphic solution on an open `D` for every `μ`
that agrees with `m` on `D`. -/
theorem wr_ns_genHomeo {m μ : ℂ → ℂ} {k : ℝ} (hk : k < 1) (hm : IsBeltramiCoeff m univ k) {D : Set ℂ}
    (hD : IsOpen D) (hmμ : EqOn m μ D) : IsGenHomeoSolution (normalizedSolution m) μ D 2 := by
  obtain ⟨h0, hk0, hk1⟩ := wr_coeff_nonneg hk hm
  obtain ⟨f, hf, -, -⟩ := thm13_7_normalized_existence hk0 hk1 h0
  have hns := QCV.qcv_ns_eq hk0 hk1 h0 hf
  have hq := (wr_ns_qc hk0 hk1 h0 le_rfl).1
  have hqD := ac_t_isKQC_restrict hq hD (subset_univ _)
  have h2 := (thm10_2_genHomeoSolution_of_isKQC hqD).2
  refine nxS_genHomeoSolution_congr h2 ?_
  have hae : ∀ᵐ z, complexDilatation (normalizedSolution m) z = m z := by
    rw [hns]
    exact hf.2.2.2.2
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hD.measurableSet] with z hz hzD
  rw [hz, hmμ hzD]

/-- The Cauchy representation at one parameter: `w = H ∘ G` near the point, with `H` holomorphic. -/
theorem wr_d1_cauchy {μ ν : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D) {k : ℝ} (hk : k < 1)
    (hb : IsBeltramiCoeff μ univ k) {kν : ℝ} (hkν : kν < 1) (hbν : IsBeltramiCoeff ν univ kν) (hEq : EqOn ν μ D)
    {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hmemD : ∀ ξ ∈ closedBall c R, Function.invFun (normalizedSolution ν) ξ ∈ D) {z : ℂ} (hzD : z ∈ D)
    (hw : normalizedSolution ν z ∈ ball c R) :
    normalizedSolution μ z = (2 * π * I)⁻¹ * ∮ ξ in C(c, R),
      normalizedSolution μ (Function.invFun (normalizedSolution ν) ξ) / (ξ - normalizedSolution ν z) := by
  obtain ⟨hb', hk0, hk1⟩ := wr_coeff_nonneg hk hb
  obtain ⟨hbν', hkν0, hkν1⟩ := wr_coeff_nonneg hkν hbν
  obtain ⟨e, he⟩ : ∃ e : ℂ ≃ₜ ℂ, ⇑e = normalizedSolution ν := by
    have h := wr_ns_qc hkν0 hkν1 hbν' le_rfl
    exact t1_homeomorph h.1 h.2.1
  have hright : ∀ ξ, normalizedSolution ν (Function.invFun (normalizedSolution ν) ξ) = ξ := by
    intro ξ
    rw [wr_invFun_eq he, ← he]
    exact e.apply_symm_apply ξ
  have hf := wr_ns_genHomeo hkν hbν hD hEq
  have hg := wr_ns_genHomeo hk1 hb' hD (fun u _ => rfl)
  obtain ⟨φ, ⟨hφd, -, -⟩, hφ⟩ := same_dilatation_conformal hD hk1 (wr_bc_restrict hb' _) hf hg
  have hopen : IsOpen (normalizedSolution ν '' D) := by
    rw [← he]
    exact e.isOpenMap _ hD
  have hcl : closedBall c R ⊆ normalizedSolution ν '' D := fun ξ hξ => ⟨_, hmemD ξ hξ, hright ξ⟩
  have hcauchy := two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    Set.countable_empty hw (hφd.continuousOn.mono hcl)
    (fun x hx => hφd.differentiableAt (hopen.mem_nhds (hcl (ball_subset_closedBall hx.1))))
  rw [hφ z hzD, ← hcauchy, smul_eq_mul]
  congr 1
  refine circleIntegral.integral_congr hR.le fun ξ hξ => ?_
  show (ξ - normalizedSolution ν z)⁻¹ • φ ξ =
    normalizedSolution μ (Function.invFun (normalizedSolution ν) ξ) / (ξ - normalizedSolution ν z)
  rw [hφ _ (hmemD ξ (sphere_subset_closedBall hξ)), hright ξ, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- (D1) `[W1]` Local Cauchy representation through the smooth compactly supported comparison family `G`. -/
theorem wr_local_cauchy {m₁ m₂ : ℂ → ℂ} {k₁ k₂ : ℝ} (hm₁ : IsBeltramiCoeff m₁ univ k₁)
    (hm₂ : IsBeltramiCoeff m₂ univ k₂) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hs₁ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m₁ Ω) (hs₂ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m₂ Ω)
    {W : Set (ℂ × ℂ)} (hW : IsOpen W)
    (hWk : ∀ P ∈ W, ∃ k < 1, IsBeltramiCoeff (fun u => P.1 * m₁ u + P.2 * m₂ u) univ k)
    {P₀ : ℂ × ℂ} (hP₀ : P₀ ∈ W) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
    ∃ V ∈ 𝓝 P₀, V ⊆ W ∧ ∃ ρ > 0, ∃ G : ℂ × ℂ → ℂ → ℂ, ∃ c : ℂ, ∃ R > 0,
      (∀ P ∈ V, ContDiff ℝ 3 (G P)) ∧
      (∀ j ≤ 3, ContinuousOn (fun q : (ℂ × ℂ) × ℂ => iteratedFDeriv ℝ j (G q.1) q.2) (V ×ˢ univ)) ∧
      ContinuousOn (fun q : (ℂ × ℂ) × ℂ =>
        normalizedSolution (fun u => q.1.1 * m₁ u + q.1.2 * m₂ u) (Function.invFun (G q.1) q.2))
        (V ×ˢ sphere c R) ∧
      ∀ P ∈ V, ∀ z ∈ ball z₀ ρ, G P z ∈ ball c (R / 2) ∧
        normalizedSolution (fun u => P.1 * m₁ u + P.2 * m₂ u) z =
          (2 * π * I)⁻¹ * ∮ ξ in C(c, R),
            normalizedSolution (fun u => P.1 * m₁ u + P.2 * m₂ u) (Function.invFun (G P) ξ) / (ξ - G P z) := by
  -- the cutoff
  obtain ⟨r, hr, hrΩ⟩ : ∃ r > 0, closedBall z₀ (3 * r) ⊆ Ω := by
    obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hz₀)
    refine ⟨ε / 3, by positivity, ?_⟩
    rwa [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
  let χ : ContDiffBump z₀ := ⟨2 * r, 3 * r, by positivity, by linarith⟩
  have hχs : tsupport χ ⊆ Ω := by
    rw [χ.tsupport_eq]
    exact hrΩ
  have hχ1 : ∀ z ∈ ball z₀ (2 * r), (χ z : ℂ) = 1 := by
    intro z hz
    have h : χ z = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hz)
    rw [h, Complex.ofReal_one]
  have hχn : ∀ z, ‖(χ z : ℂ)‖ ≤ 1 := by
    intro z
    rw [Complex.norm_real, Real.norm_of_nonneg χ.nonneg]
    exact χ.le_one
  have hχ0 : ∀ z, z ∉ Ω → (χ z : ℂ) = 0 := by
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport fun h => hz (hχs h), Complex.ofReal_zero]
  obtain ⟨ν₁, hν₁d⟩ : ∃ ν₁ : ℂ → ℂ, ν₁ = fun z => (χ z : ℂ) * m₁ z := ⟨_, rfl⟩
  obtain ⟨ν₂, hν₂d⟩ : ∃ ν₂ : ℂ → ℂ, ν₂ = fun z => (χ z : ℂ) * m₂ z := ⟨_, rfl⟩
  have hν₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ν₁ := hν₁d ▸ wr_cutoff_mul_contDiff hΩ hs₁ χ.contDiff hχs
  have hν₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ν₂ := hν₂d ▸ wr_cutoff_mul_contDiff hΩ hs₂ χ.contDiff hχs
  have hcs : HasCompactSupport (fun z => (χ z : ℂ)) := χ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hc₁ : HasCompactSupport ν₁ := hν₁d ▸ hcs.mul_right
  have hc₂ : HasCompactSupport ν₂ := hν₂d ▸ hcs.mul_right
  have hνP : ∀ (P : ℂ × ℂ) z, P.1 * ν₁ z + P.2 * ν₂ z = (χ z : ℂ) * (P.1 * m₁ z + P.2 * m₂ z) := by
    intro P z
    rw [hν₁d, hν₂d]
    ring
  -- the comparison coefficients are bounded everywhere
  have hνk : ∀ P ∈ W, ∃ k < 1, ∀ z, ‖P.1 * ν₁ z + P.2 * ν₂ z‖ ≤ k := by
    intro P hP
    obtain ⟨k, hk, hb⟩ := hWk P hP
    obtain ⟨hb', hk0, hk1⟩ := wr_coeff_nonneg hk hb
    refine ⟨max k 0, hk1, fun z => ?_⟩
    rw [hνP, norm_mul]
    by_cases hz : z ∈ Ω
    · have hcont : ContinuousOn (fun u => P.1 * m₁ u + P.2 * m₂ u) Ω :=
        (continuousOn_const.mul hs₁.continuousOn).add (continuousOn_const.mul hs₂.continuousOn)
      have hae : ∀ᵐ u, ‖P.1 * m₁ u + P.2 * m₂ u‖ ≤ max k 0 := by
        simpa only [Measure.restrict_univ] using hb'.2
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχn z)).trans (wr_ae_bound_on hΩ hcont hae z hz)
    · rw [hχ0 z hz, norm_zero, zero_mul]
      exact hk0
  have hBν : ∀ P ∈ W, ∃ k < 1, IsBeltramiCoeff (fun u => P.1 * ν₁ u + P.2 * ν₂ u) univ k := by
    intro P hP
    obtain ⟨k, hk, hb⟩ := hνk P hP
    exact ⟨k, hk, ((continuous_const.mul hν₁.continuous).add
      (continuous_const.mul hν₂.continuous)).aestronglyMeasurable, ae_of_all _ hb⟩
  have hBν₁ : IsBeltramiCoeff ν₁ univ k₁ := by
    refine ⟨hν₁.continuous.aestronglyMeasurable, hm₁.2.mono fun z hz => ?_⟩
    rw [hν₁d]
    show ‖(χ z : ℂ) * m₁ z‖ ≤ k₁
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχn z)).trans hz
  have hBν₂ : IsBeltramiCoeff ν₂ univ k₂ := by
    refine ⟨hν₂.continuous.aestronglyMeasurable, hm₂.2.mono fun z hz => ?_⟩
    rw [hν₂d]
    show ‖(χ z : ℂ) * m₂ z‖ ≤ k₂
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχn z)).trans hz
  -- the comparison family and its properties
  obtain ⟨hGsm, hGcont⟩ := wr_smooth_family hν₁ hc₁ hν₂ hc₂ hW hνk
  have hGc := wr_ns2_cont hBν₁ hBν₂ hW hBν
  have hGi := wr_ns2_inv_cont hBν₁ hBν₂ hW hBν
  have hMc := wr_ns2_cont hm₁ hm₂ hW hWk
  have hhom : ∀ P ∈ W, ∃ e : ℂ ≃ₜ ℂ, ⇑e = normalizedSolution (fun u => P.1 * ν₁ u + P.2 * ν₂ u) := by
    intro P hP
    obtain ⟨k, hk, hP'⟩ := hBν P hP
    obtain ⟨h0, hk0, hk1⟩ := wr_coeff_nonneg hk hP'
    have h := wr_ns_qc hk0 hk1 h0 le_rfl
    exact t1_homeomorph h.1 h.2.1
  have hleft : ∀ P ∈ W, ∀ z, Function.invFun (normalizedSolution (fun u => P.1 * ν₁ u + P.2 * ν₂ u))
      (normalizedSolution (fun u => P.1 * ν₁ u + P.2 * ν₂ u) z) = z := by
    intro P hP z
    obtain ⟨e, he⟩ := hhom P hP
    rw [wr_invFun_eq he, ← he]
    exact e.symm_apply_apply z
  have hright : ∀ P ∈ W, ∀ ξ, normalizedSolution (fun u => P.1 * ν₁ u + P.2 * ν₂ u)
      (Function.invFun (normalizedSolution (fun u => P.1 * ν₁ u + P.2 * ν₂ u)) ξ) = ξ := by
    intro P hP ξ
    obtain ⟨e, he⟩ := hhom P hP
    rw [wr_invFun_eq he, ← he]
    exact e.apply_symm_apply ξ
  have hWn : W ×ˢ (univ : Set ℂ) ∈ 𝓝 (P₀, z₀) := prod_mem_nhds (hW.mem_nhds hP₀) Filter.univ_mem
  -- uniform geometry: the inverse maps a fixed closed disc around `c` into `B(z₀, 2r)`
  obtain ⟨c, hcd⟩ : ∃ c : ℂ, c = normalizedSolution (fun u => P₀.1 * ν₁ u + P₀.2 * ν₂ u) z₀ := ⟨_, rfl⟩
  have hWc : W ×ˢ (univ : Set ℂ) ∈ 𝓝 (P₀, c) := prod_mem_nhds (hW.mem_nhds hP₀) Filter.univ_mem
  have hev1 : ∀ᶠ q in 𝓝 (P₀, c), Function.invFun (normalizedSolution
      (fun u => q.1.1 * ν₁ u + q.1.2 * ν₂ u)) q.2 ∈ ball z₀ (2 * r) := by
    refine (hGi.continuousAt hWc).eventually (isOpen_ball.mem_nhds ?_)
    show Function.invFun (normalizedSolution (fun u => P₀.1 * ν₁ u + P₀.2 * ν₂ u)) c ∈ ball z₀ (2 * r)
    rw [hcd, hleft P₀ hP₀ z₀]
    exact mem_ball_self (by positivity)
  obtain ⟨u₁, hu₁, v₁, hv₁, huv₁⟩ := mem_nhds_prod_iff.mp hev1
  obtain ⟨R₀, hR₀, hR₀v⟩ := Metric.mem_nhds_iff.mp hv₁
  have hR : 0 < R₀ / 2 := by positivity
  have hRsub : closedBall c (R₀ / 2) ⊆ v₁ :=
    (closedBall_subset_ball (by linarith)).trans hR₀v
  -- `G_P` maps a small ball around `z₀` into `B(c, R/2)`
  have hev2 : ∀ᶠ q in 𝓝 (P₀, z₀), normalizedSolution
      (fun u => q.1.1 * ν₁ u + q.1.2 * ν₂ u) q.2 ∈ ball c (R₀ / 2 / 2) := by
    refine (hGc.continuousAt hWn).eventually (isOpen_ball.mem_nhds ?_)
    show normalizedSolution (fun u => P₀.1 * ν₁ u + P₀.2 * ν₂ u) z₀ ∈ ball c (R₀ / 2 / 2)
    rw [← hcd]
    exact mem_ball_self (by positivity)
  obtain ⟨u₂, hu₂, v₂, hv₂, huv₂⟩ := mem_nhds_prod_iff.mp hev2
  obtain ⟨ρ₀, hρ₀, hρ₀v⟩ := Metric.mem_nhds_iff.mp hv₂
  refine ⟨u₁ ∩ u₂ ∩ W, inter_mem (inter_mem hu₁ hu₂) (hW.mem_nhds hP₀), inter_subset_right,
    min ρ₀ (2 * r), lt_min hρ₀ (by positivity), fun P => normalizedSolution (fun u => P.1 * ν₁ u + P.2 * ν₂ u),
    c, R₀ / 2, hR, ?_, ?_, ?_, ?_⟩
  · intro P hP
    exact hGsm P hP.2
  · intro j hj
    exact (hGcont j hj).mono (prod_mono inter_subset_right subset_rfl)
  · have hf : ContinuousOn (fun q : (ℂ × ℂ) × ℂ => (q.1, Function.invFun (normalizedSolution
        (fun u => q.1.1 * ν₁ u + q.1.2 * ν₂ u)) q.2)) ((u₁ ∩ u₂ ∩ W) ×ˢ sphere c (R₀ / 2)) :=
      continuousOn_fst.prodMk (hGi.mono (prod_mono inter_subset_right (subset_univ _)))
    exact hMc.comp hf fun q hq => ⟨hq.1.2, mem_univ _⟩
  · intro P hP z hz
    have hPW : P ∈ W := hP.2
    have hzv₂ : z ∈ v₂ := hρ₀v (ball_subset_ball (min_le_left _ _) hz)
    have hGz := huv₂ (show (P, z) ∈ u₂ ×ˢ v₂ from ⟨hP.1.2, hzv₂⟩)
    simp only [mem_ofPred_eq] at hGz
    refine ⟨hGz, ?_⟩
    have hzD : z ∈ ball z₀ (2 * r) := ball_subset_ball (min_le_right _ _) hz
    obtain ⟨k, hk, hbP⟩ := hWk P hPW
    obtain ⟨kν, hkν, hbν⟩ := hBν P hPW
    have hEq : EqOn (fun u => P.1 * ν₁ u + P.2 * ν₂ u) (fun u => P.1 * m₁ u + P.2 * m₂ u) (ball z₀ (2 * r)) := by
      intro u hu
      show P.1 * ν₁ u + P.2 * ν₂ u = P.1 * m₁ u + P.2 * m₂ u
      rw [hνP, hχ1 u hu, one_mul]
    have hmemD : ∀ ξ ∈ closedBall c (R₀ / 2),
        Function.invFun (normalizedSolution (fun u => P.1 * ν₁ u + P.2 * ν₂ u)) ξ ∈ ball z₀ (2 * r) :=
      fun ξ hξ => by
        have h := huv₁ (show (P, ξ) ∈ u₁ ×ˢ v₁ from ⟨hP.1.1, hRsub hξ⟩)
        simp only [mem_ofPred_eq] at h
        exact h
    exact wr_d1_cauchy isOpen_ball hk hbP hkν hbν hEq hR hmemD hzD (ball_subset_ball (by linarith) hGz)

/-- Points of the open disc are off the circle. -/
theorem wr_ball_not_sphere {c ζ : ℂ} {R : ℝ} (hζ : ζ ∈ ball c R) : ζ ∉ sphere c |R| := by
  intro h
  rw [mem_sphere] at h
  rw [mem_ball] at hζ
  have hR : 0 < R := (dist_nonneg).trans_lt hζ
  rw [abs_of_pos hR] at h
  linarith

/-- Derivatives of all orders of a Cauchy-type integral, inside the disc. -/
theorem wr_cauchy_iteratedDeriv {h : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R) (hh : ContinuousOn h (sphere c R))
    (k : ℕ) {ζ : ℂ} (hζ : ζ ∈ ball c R) :
    iteratedDeriv k (fun ζ => ∮ ξ in C(c, R), (ξ - ζ) ^ (-1 : ℤ) • h ξ) ζ =
      ((k.factorial : ℕ) : ℂ) • ∮ ξ in C(c, R), (ξ - ζ) ^ (-((k : ℤ) + 1)) • h ξ := by
  have hci : CircleIntegrable h c R := hh.circleIntegrable hR.le
  induction k generalizing ζ with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun ζ => ∮ ξ in C(c, R), (ξ - ζ) ^ (-1 : ℤ) • h ξ) =ᶠ[𝓝 ζ]
        fun ζ => ((k.factorial : ℕ) : ℂ) • ∮ ξ in C(c, R), (ξ - ζ) ^ (-((k : ℤ) + 1)) • h ξ := by
      filter_upwards [isOpen_ball.mem_nhds hζ] with y hy
      exact ih hy
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun ζ => ((k.factorial : ℕ) : ℂ) • ∮ ξ in C(c, R), (ξ - ζ) ^ (-((k : ℤ) + 1)) • h ξ)
        (((k.factorial : ℕ) : ℂ) • ((-(((-((k : ℤ) + 1) : ℤ)) : ℂ)) •
          ∮ ξ in C(c, R), (ξ - ζ) ^ (-((k : ℤ) + 1) - 1) • h ξ)) ζ :=
      (hasDerivAt_circleIntegral_sub_zpow_smul (n := -((k : ℤ) + 1)) hci
        (wr_ball_not_sphere hζ)).const_smul (((k.factorial : ℕ) : ℂ))
    rw [hd.deriv]
    have e : -((k : ℤ) + 1) - 1 = -(((k + 1 : ℕ) : ℤ) + 1) := by push_cast; ring
    rw [e, smul_smul]
    congr 1
    push_cast [Nat.factorial_succ]
    ring

/-- A Cauchy-type integral is holomorphic inside the disc. -/
theorem wr_cauchy_diffOn {h : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R) (hh : ContinuousOn h (sphere c R)) :
    DifferentiableOn ℂ (fun ζ => ∮ ξ in C(c, R), (ξ - ζ) ^ (-1 : ℤ) • h ξ) (ball c R) := fun _ζ hζ =>
  (hasDerivAt_circleIntegral_sub_zpow_smul (hh.circleIntegrable hR.le)
    (wr_ball_not_sphere hζ)).differentiableAt.differentiableWithinAt

/-- Joint continuity of parametric Cauchy-type integrals inside the disc. -/
theorem wr_param_circ_cont {X : Type*} [TopologicalSpace X] {S : Set X} {h : X → ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hh : ContinuousOn (fun p : X × ℂ => h p.1 p.2) (S ×ˢ sphere c R)) (n : ℤ) :
    ContinuousOn (fun p : X × ℂ => ∮ ξ in C(c, R), (ξ - p.2) ^ n • h p.1 ξ) (S ×ˢ ball c R) := by
  rw [continuousOn_iff_continuous_domRestrict]
  simp only [circleIntegral]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have hne : ∀ (x : ↥(S ×ˢ ball c R)) (θ : ℝ), circleMap c R θ - (x : X × ℂ).2 ≠ 0 := by
    intro x θ heq
    have hx := x.2.2
    rw [mem_ball] at hx
    have hc : dist (circleMap c R θ) c = R := by
      rw [dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hR]
    rw [sub_eq_zero] at heq
    rw [← heq] at hx
    linarith
  have hhc : Continuous (fun q : ↥(S ×ˢ ball c R) × ℝ => h (q.1 : X × ℂ).1 (circleMap c R q.2)) := by
    have hmap : Continuous (fun q : ↥(S ×ˢ ball c R) × ℝ => ((q.1 : X × ℂ).1, circleMap c R q.2)) :=
      (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        ((continuous_circleMap c R).comp continuous_snd)
    exact hh.comp_continuous hmap (fun q => ⟨q.1.2.1, circleMap_mem_sphere c hR.le q.2⟩)
  have hz : Continuous (fun q : ↥(S ×ˢ ball c R) × ℝ => (circleMap c R q.2 - (q.1 : X × ℂ).2) ^ n) := by
    refine Continuous.zpow₀ (((continuous_circleMap c R).comp continuous_snd).sub
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))) n (fun q => Or.inl (hne q.1 q.2))
  have hd : Continuous (fun q : ↥(S ×ˢ ball c R) × ℝ => deriv (circleMap c R) q.2) := by
    simp only [deriv_circleMap]
    exact ((continuous_circleMap 0 R).comp continuous_snd).mul continuous_const
  exact hd.smul (hz.smul hhc)

/-- Real iterated derivatives of a parametric Cauchy-type integral are jointly continuous inside the disc. -/
theorem wr_param_cauchy_iter_cont {X : Type*} [TopologicalSpace X] {S : Set X} {h : X → ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hh : ContinuousOn (fun p : X × ℂ => h p.1 p.2) (S ×ˢ sphere c R)) (k : ℕ) :
    ContinuousOn (fun p : X × ℂ =>
      iteratedFDeriv ℝ k (fun ζ => ∮ ξ in C(c, R), (ξ - ζ) ^ (-1 : ℤ) • h p.1 ξ) p.2) (S ×ˢ ball c R) := by
  have hhx : ∀ x ∈ S, ContinuousOn (h x) (sphere c R) := fun x hx =>
    hh.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hx, hy⟩)
  have hI := wr_param_circ_cont hR hh (-((k : ℤ) + 1))
  have hI' : ContinuousOn (fun p : X × ℂ =>
      ((k.factorial : ℕ) : ℂ) • ∮ ξ in C(c, R), (ξ - p.2) ^ (-((k : ℤ) + 1)) • h p.1 ξ) (S ×ˢ ball c R) :=
    hI.const_smul (((k.factorial : ℕ) : ℂ))
  have hT : ContinuousOn (fun p : X × ℂ => (ContinuousMultilinearMap.restrictScalarsₗᵢ ℝ)
      (ContinuousMultilinearMap.piFieldEquiv ℂ (Fin k) ℂ
        (((k.factorial : ℕ) : ℂ) • ∮ ξ in C(c, R), (ξ - p.2) ^ (-((k : ℤ) + 1)) • h p.1 ξ)))
      (S ×ˢ ball c R) :=
    (ContinuousMultilinearMap.restrictScalarsₗᵢ ℝ).continuous.comp_continuousOn
      ((ContinuousMultilinearMap.piFieldEquiv ℂ (Fin k) ℂ).continuous.comp_continuousOn
        hI')
  refine hT.congr ?_
  intro p hp
  have hcd : ContDiffAt ℂ k (fun ζ => ∮ ξ in C(c, R), (ξ - ζ) ^ (-1 : ℤ) • h p.1 ξ) p.2 :=
    ((wr_cauchy_diffOn hR (hhx p.1 hp.1)).contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hp.2)
  show iteratedFDeriv ℝ k (fun ζ => ∮ ξ in C(c, R), (ξ - ζ) ^ (-1 : ℤ) • h p.1 ξ) p.2 = _
  rw [← hcd.restrictScalars_iteratedFDeriv, Function.comp_apply, iteratedFDeriv_eq_equiv_comp,
    Function.comp_apply, wr_cauchy_iteratedDeriv hR (hhx p.1 hp.1) k hp.2]
  rfl


/-- Rewriting the Cauchy integral of D1 in the `zpow • ` form. -/
theorem wr_cauchy_form (g : ℂ → ℂ) (c ζ : ℂ) (R : ℝ) :
    (2 * π * I)⁻¹ * ∮ ξ in C(c, R), g ξ / (ξ - ζ) =
      ∮ ξ in C(c, R), (ξ - ζ) ^ (-1 : ℤ) • ((2 * π * I)⁻¹ * g ξ) := by
  have e : (fun ξ => (ξ - ζ) ^ (-1 : ℤ) • ((2 * π * I)⁻¹ * g ξ)) =
      fun ξ => (2 * π * I)⁻¹ • (g ξ / (ξ - ζ)) := by
    funext ξ
    simp only [zpow_neg_one, smul_eq_mul]
    ring
  rw [e, circleIntegral.integral_smul, smul_eq_mul]

/-- Joint continuity of the `z`-derivatives of `H ∘ G` through Faà di Bruno, for a family `H` with jointly
continuous derivatives and a family `G` with jointly continuous `z`-derivatives. -/
theorem wr_comp_iter_cont {X : Type*} [TopologicalSpace X] {S : Set X} {U T : Set ℂ} {H G : X → ℂ → ℂ} {j : ℕ}
    (hH : ∀ k ≤ j, ContinuousOn (fun p : X × ℂ => iteratedFDeriv ℝ k (H p.1) p.2) (S ×ˢ T))
    (hG : ∀ k ≤ j, ContinuousOn (fun p : X × ℂ => iteratedFDeriv ℝ k (G p.1) p.2) (S ×ˢ U))
    (hGv : ContinuousOn (fun p : X × ℂ => G p.1 p.2) (S ×ˢ U))
    (hmaps : ∀ p ∈ S ×ˢ U, G p.1 p.2 ∈ T) :
    ContinuousOn (fun p : X × ℂ => ∑ c : OrderedFinpartition j,
      c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length (H p.1) (G p.1 p.2))
        (fun m => iteratedFDeriv ℝ (c.partSize m) (G p.1) p.2)) (S ×ˢ U) := by
  apply continuousOn_finsetSum
  intro c _
  have hA : ContinuousOn (fun p : X × ℂ => iteratedFDeriv ℝ c.length (H p.1) (G p.1 p.2)) (S ×ˢ U) := by
    have hmap : ContinuousOn (fun p : X × ℂ => (p.1, G p.1 p.2)) (S ×ˢ U) :=
      continuous_fst.continuousOn.prodMk hGv
    exact (hH c.length c.length_le).comp hmap (fun p hp => ⟨hp.1, hmaps p hp⟩)
  have hP : ContinuousOn (fun p : X × ℂ => fun m => iteratedFDeriv ℝ (c.partSize m) (G p.1) p.2) (S ×ˢ U) :=
    continuousOn_pi.2 fun m => hG (c.partSize m) (c.partSize_le m)
  have hL := ((c.compAlongOrderedFinpartitionL ℝ ℂ ℂ ℂ).continuous.comp_continuousOn hA)
  exact (continuous_eval.comp_continuousOn (hL.prodMk hP)).congr
    (fun p _ => rfl)

/-- (D2b) `[W1]` **`z`-regularity of the two-parameter solution on the smoothness set**: `C³` in `z` on `Ω`, with
`z`-iterated derivatives jointly continuous. Route: D1 gives `w_P = H_P ∘ G_P`, with `H_P` a Cauchy integral,
holomorphic in `ζ`; the chain rule then holds with complex derivatives of `H`, whose derivatives are jointly
continuous as parametric circle integrals; the derivatives of `G` are jointly continuous by A3. -/
theorem wr_ns2_z_regular {m₁ m₂ : ℂ → ℂ} {k₁ k₂ : ℝ} (hm₁ : IsBeltramiCoeff m₁ univ k₁)
    (hm₂ : IsBeltramiCoeff m₂ univ k₂) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hs₁ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m₁ Ω) (hs₂ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m₂ Ω)
    {W : Set (ℂ × ℂ)} (hW : IsOpen W)
    (hWk : ∀ P ∈ W, ∃ k < 1, IsBeltramiCoeff (fun u => P.1 * m₁ u + P.2 * m₂ u) univ k) :
    (∀ P ∈ W, ContDiffOn ℝ 3 (normalizedSolution fun u => P.1 * m₁ u + P.2 * m₂ u) Ω) ∧
      ∀ j ≤ 3, ContinuousOn (fun q : (ℂ × ℂ) × ℂ =>
        iteratedFDeriv ℝ j (normalizedSolution fun u => q.1.1 * m₁ u + q.1.2 * m₂ u) q.2) (W ×ˢ Ω) := by
  obtain ⟨F, hF⟩ : ∃ F : ℂ × ℂ → ℂ → ℂ, F = fun P => normalizedSolution fun u => P.1 * m₁ u + P.2 * m₂ u :=
    ⟨_, rfl⟩
  have loc : ∀ P₀ ∈ W, ∀ z₀ ∈ Ω, ∃ r > 0, ∃ ρ > 0, ball z₀ ρ ⊆ Ω ∧
      (∀ P ∈ ball P₀ r, ContDiffOn ℝ 3 (F P) (ball z₀ ρ)) ∧
      ∀ j ≤ 3, ContinuousOn (fun q : (ℂ × ℂ) × ℂ => iteratedFDeriv ℝ j (F q.1) q.2)
        (ball P₀ r ×ˢ ball z₀ ρ) := by
    intro P₀ hP₀ z₀ hz₀
    obtain ⟨V, hV, -, ρ, hρ, G, c, R, hR, hG3, hGc, hhc0, hrep0⟩ :=
      wr_local_cauchy hm₁ hm₂ hΩ hs₁ hs₂ hW hWk hP₀ hz₀
    have hhc : ContinuousOn (fun q : (ℂ × ℂ) × ℂ => F q.1 (Function.invFun (G q.1) q.2)) (V ×ˢ sphere c R) := by
      rw [hF]; exact hhc0
    have hrep : ∀ P ∈ V, ∀ z ∈ ball z₀ ρ, G P z ∈ ball c (R / 2) ∧
        F P z = (2 * π * I)⁻¹ * ∮ ξ in C(c, R), F P (Function.invFun (G P) ξ) / (ξ - G P z) := by
      rw [hF]; exact hrep0
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
    obtain ⟨ρ', hρ', hρ'Ω⟩ := Metric.isOpen_iff.1 hΩ z₀ hz₀
    obtain ⟨ρ₁, hρ₁def⟩ : ∃ ρ₁ : ℝ, ρ₁ = min ρ ρ' := ⟨_, rfl⟩
    have hρ₁ : 0 < ρ₁ := by rw [hρ₁def]; exact lt_min hρ hρ'
    have hρ₁ρ : ball z₀ ρ₁ ⊆ ball z₀ ρ := ball_subset_ball (by rw [hρ₁def]; exact min_le_left _ _)
    have hρ₁Ω : ball z₀ ρ₁ ⊆ Ω := (ball_subset_ball (by rw [hρ₁def]; exact min_le_right _ _)).trans hρ'Ω
    have hballV : ball P₀ r ⊆ V := hrV
    obtain ⟨h, hh⟩ : ∃ h : ℂ × ℂ → ℂ → ℂ, h = fun P ξ => (2 * π * I)⁻¹ * F P (Function.invFun (G P) ξ) :=
      ⟨_, rfl⟩
    have hhcont : ContinuousOn (fun p : (ℂ × ℂ) × ℂ => h p.1 p.2) (ball P₀ r ×ˢ sphere c R) := by
      rw [hh]; exact (continuousOn_const.mul hhc).mono (prod_mono hballV subset_rfl)
    have hhx : ∀ P ∈ ball P₀ r, ContinuousOn (h P) (sphere c R) :=
      fun P hP => hhcont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hP, hy⟩)
    have hHcont := wr_param_cauchy_iter_cont hR hhcont
    have hHsm : ∀ P ∈ ball P₀ r, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun ζ => ∮ ξ in C(c, R), (ξ - ζ) ^ (-1 : ℤ) • h P ξ) (ball c R) := fun P hP =>
      ((wr_cauchy_diffOn hR (hhx P hP)).contDiffOn isOpen_ball).restrict_scalars ℝ
    have hmaps : ∀ P ∈ ball P₀ r, ∀ z ∈ ball z₀ ρ₁, G P z ∈ ball c R := fun P hP z hz =>
      ball_subset_ball (by linarith) (hrep P (hballV hP) z (hρ₁ρ hz)).1
    have hrep' : ∀ P ∈ ball P₀ r, ∀ z ∈ ball z₀ ρ₁,
        F P z = (fun ζ => ∮ ξ in C(c, R), (ξ - ζ) ^ (-1 : ℤ) • h P ξ) (G P z) := by
      intro P hP z hz
      rw [(hrep P (hballV hP) z (hρ₁ρ hz)).2, wr_cauchy_form, hh]
    have hGv : ContinuousOn (fun p : (ℂ × ℂ) × ℂ => G p.1 p.2) (ball P₀ r ×ˢ ball z₀ ρ₁) := by
      refine (((continuousMultilinearCurryFin0 ℝ ℂ ℂ).continuous.comp_continuousOn
        (hGc 0 (by norm_num))).mono (prod_mono hballV (subset_univ _))).congr ?_
      intro q _
      simp [iteratedFDeriv_zero_eq_comp]
    refine ⟨r, hr, ρ₁, hρ₁, hρ₁Ω, fun P hP => ?_, fun j hj => ?_⟩
    · refine ((hHsm P hP).of_le (by norm_cast)).comp ((hG3 P (hballV hP)).contDiffOn)
        (fun z hz => hmaps P hP z hz) |>.congr ?_
      intro z hz
      exact hrep' P hP z hz
    · have hcomp := wr_comp_iter_cont (S := ball P₀ r) (U := ball z₀ ρ₁) (T := ball c R) (j := j)
        (H := fun P ζ => ∮ ξ in C(c, R), (ξ - ζ) ^ (-1 : ℤ) • h P ξ)
        (G := G) (fun k _ => hHcont k)
        (fun k hk => (hGc k (hk.trans hj)).mono (prod_mono hballV (subset_univ _))) hGv
        (fun p hp => hmaps p.1 hp.1 p.2 hp.2)
      refine hcomp.congr ?_
      intro q hq
      have hqP := hq.1
      have hqz := hq.2
      have hev : F q.1 =ᶠ[𝓝 q.2] (fun ζ => ∮ ξ in C(c, R), (ξ - ζ) ^ (-1 : ℤ) • h q.1 ξ) ∘ G q.1 := by
        filter_upwards [isOpen_ball.mem_nhds hqz] with z hz
        exact hrep' q.1 hqP z hz
      have hHa : ContDiffAt ℝ 3 (fun ζ => ∮ ξ in C(c, R), (ξ - ζ) ^ (-1 : ℤ) • h q.1 ξ) (G q.1 q.2) :=
        ((hHsm q.1 hqP).of_le (by norm_cast)).contDiffAt (isOpen_ball.mem_nhds (hmaps q.1 hqP q.2 hqz))
      have hGa : ContDiffAt ℝ 3 (G q.1) q.2 := (hG3 q.1 (hballV hqP)).contDiffAt
      show iteratedFDeriv ℝ j (F q.1) q.2 = _
      rw [(hev.iteratedFDeriv ℝ j).self_of_nhds, iteratedFDeriv_comp hHa hGa (by exact_mod_cast hj)]
      rfl
  refine ⟨fun P hP => ?_, fun j hj => ?_⟩
  · have key : ContDiffOn ℝ 3 (F P) Ω := by
      apply contDiffOn_of_locally_contDiffOn
      intro z hz
      obtain ⟨r, hr, ρ, hρ, -, hcd, -⟩ := loc P hP z hz
      exact ⟨ball z ρ, isOpen_ball, mem_ball_self hρ, (hcd P (mem_ball_self hr)).mono inter_subset_right⟩
    rw [hF] at key
    exact key
  · have key : ContinuousOn (fun q : (ℂ × ℂ) × ℂ => iteratedFDeriv ℝ j (F q.1) q.2) (W ×ˢ Ω) := by
      intro q hq
      obtain ⟨r, hr, ρ, hρ, -, -, hc⟩ := loc q.1 hq.1 q.2 hq.2
      have hn : ball q.1 r ×ˢ ball q.2 ρ ∈ 𝓝 q :=
        (isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hr, mem_ball_self hρ⟩
      exact ((hc j hj).continuousAt hn).continuousWithinAt
    rw [hF] at key
    exact key

end TakhtajanTeo
