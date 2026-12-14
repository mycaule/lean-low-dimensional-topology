/-
Adapted from xiaodaonaoyangyang-prog/takhtajan_teo_wp, commit
8f343944cb72613d5e5b76e23e6717ee06079637 (Apache-2.0),
TakhtajanTeo/Ch1/QCVariationPlane.lean and S7FirstVariation.lean.
Complete selected proofs retain the original mathematical namespaces.
The source assigns the scalar Taylor block to 下属5 and the two-parameter
holomorphy block to the Program G development.
-/
module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.QCVariationPlane

/-! # Joint differentiability of locally bounded separately holomorphic parameters -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Complex Set MeasureTheory Metric Filter Topology Asymptotics
open scoped ENNReal NNReal ComplexConjugate Classical Real

namespace TakhtajanTeo
namespace QCV

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- Maximum modulus on a closed disk, from the circle bound. -/
theorem qcv_maxmod_closedBall {g : ℂ → F} {R C : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ g (closedBall 0 R)) (hC : ∀ z ∈ sphere (0 : ℂ) R, ‖g z‖ ≤ C) :
    ∀ z ∈ closedBall (0 : ℂ) R, ‖g z‖ ≤ C := by
  intro z hz
  have hdc : DiffContOnCl ℂ g (ball (0 : ℂ) R) :=
    ⟨hd.mono ball_subset_closedBall, hd.continuousOn.mono (by rw [closure_ball _ hR.ne'])⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball) hdc ?_ ?_
  · intro w hw
    rw [frontier_ball _ hR.ne'] at hw
    exact hC w hw
  · rwa [closure_ball _ hR.ne']

/-- Second-order Taylor bound with Cauchy constants for a bounded holomorphic vector function on a closed disk. -/
theorem qcv_taylor2 {φ : ℂ → F} {R M : ℝ} (hR : 0 < R) (hd : DifferentiableOn ℂ φ (closedBall 0 R))
    (hM : ∀ t ∈ closedBall (0 : ℂ) R, ‖φ t‖ ≤ M) :
    ‖deriv φ 0‖ ≤ 2 * M / R ∧
      (∀ t ∈ closedBall (0 : ℂ) R, ‖φ t - φ 0‖ ≤ 2 * M * ‖t‖ / R) ∧
      ∀ t ∈ closedBall (0 : ℂ) R, ‖φ t - φ 0 - t • deriv φ 0‖ ≤ 4 * M * ‖t‖ ^ 2 / R ^ 2 := by
  have h0 : closedBall (0 : ℂ) R ∈ 𝓝 (0 : ℂ) := closedBall_mem_nhds _ hR
  have hg : DifferentiableOn ℂ (dslope φ 0) (closedBall 0 R) :=
    (Complex.differentiableOn_dslope h0).2 hd
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self hR.le))
  have hsph : ∀ z ∈ sphere (0 : ℂ) R, ‖dslope φ 0 z‖ ≤ 2 * M / R := by
    intro z hz
    have hz' : ‖z‖ = R := by simpa using hz
    have hzne : z ≠ 0 := by
      intro h; rw [h] at hz'; simp at hz'; linarith
    have e := sub_smul_dslope φ 0 z
    have h1 : ‖z‖ * ‖dslope φ 0 z‖ ≤ 2 * M := by
      have : ‖φ z - φ 0‖ ≤ 2 * M :=
        (norm_sub_le _ _).trans (by linarith [hM z (sphere_subset_closedBall hz), hM 0 (mem_closedBall_self hR.le)])
      calc ‖z‖ * ‖dslope φ 0 z‖ = ‖(z - 0) • dslope φ 0 z‖ := by simp [norm_smul]
        _ = ‖φ z - φ 0‖ := by rw [e]
        _ ≤ 2 * M := this
    rw [hz'] at h1
    rw [le_div_iff₀ hR]
    linarith
  have hgb := qcv_maxmod_closedBall hR hg hsph
  have hderiv : deriv φ 0 = dslope φ 0 0 := by
    rw [dslope_same]
  refine ⟨by rw [hderiv]; exact hgb 0 (mem_closedBall_self hR.le), ?_, ?_⟩
  · intro t ht
    have e1 := sub_smul_dslope φ 0 t
    have : ‖φ t - φ 0‖ = ‖t‖ * ‖dslope φ 0 t‖ := by
      rw [← e1]; simp [norm_smul]
    rw [this]
    calc ‖t‖ * ‖dslope φ 0 t‖ ≤ ‖t‖ * (2 * M / R) := by gcongr; exact hgb t ht
      _ = 2 * M * ‖t‖ / R := by ring
  have hh : DifferentiableOn ℂ (dslope (dslope φ 0) 0) (closedBall 0 R) :=
    (Complex.differentiableOn_dslope h0).2 hg
  have hsph2 : ∀ z ∈ sphere (0 : ℂ) R, ‖dslope (dslope φ 0) 0 z‖ ≤ 4 * M / R ^ 2 := by
    intro z hz
    have hz' : ‖z‖ = R := by simpa using hz
    have e := sub_smul_dslope (dslope φ 0) 0 z
    have h1 : ‖z‖ * ‖dslope (dslope φ 0) 0 z‖ ≤ 4 * M / R := by
      have : ‖dslope φ 0 z - dslope φ 0 0‖ ≤ 4 * M / R := by
        refine (norm_sub_le _ _).trans ?_
        have a := hgb z (sphere_subset_closedBall hz)
        have b := hgb 0 (mem_closedBall_self hR.le)
        have : 2 * M / R + 2 * M / R = 4 * M / R := by ring
        linarith
      calc ‖z‖ * ‖dslope (dslope φ 0) 0 z‖ = ‖(z - 0) • dslope (dslope φ 0) 0 z‖ := by simp [norm_smul]
        _ = ‖dslope φ 0 z - dslope φ 0 0‖ := by rw [e]
        _ ≤ 4 * M / R := this
    rw [hz'] at h1
    rw [le_div_iff₀ (pow_pos hR 2)]
    have h2 : R * (R * ‖dslope (dslope φ 0) 0 z‖) ≤ 4 * M := by
      calc R * (R * ‖dslope (dslope φ 0) 0 z‖) ≤ R * (4 * M / R) := by gcongr
        _ = 4 * M := by field_simp
    nlinarith
  have hhb := qcv_maxmod_closedBall hR hh hsph2
  intro t ht
  have e1 := sub_smul_dslope φ 0 t
  have e2 := sub_smul_dslope (dslope φ 0) 0 t
  have e1' : t • dslope φ 0 t = φ t - φ 0 := by simpa using e1
  have e2' : t • dslope (dslope φ 0) 0 t = dslope φ 0 t - dslope φ 0 0 := by simpa using e2
  have key : φ t - φ 0 - t • deriv φ 0 = t • t • dslope (dslope φ 0) 0 t := by
    rw [hderiv, e2', smul_sub, e1']
  rw [key, norm_smul, norm_smul]
  have := hhb t ht
  calc ‖t‖ * (‖t‖ * ‖dslope (dslope φ 0) 0 t‖) ≤ ‖t‖ * (‖t‖ * (4 * M / R ^ 2)) := by gcongr
    _ = 4 * M * ‖t‖ ^ 2 / R ^ 2 := by ring


end QCV

/-- Local bounds can be taken on balls inside the open set. -/
theorem s7g_h_loc {Φ : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hb : ∀ p ∈ U, ∃ ρ > 0, ∃ M : ℝ, ∀ q ∈ ball p ρ, ‖Φ q‖ ≤ M) {p : ℂ × ℂ} (hp : p ∈ U) :
    ∃ ρ > 0, ∃ M : ℝ, 0 ≤ M ∧ ball p ρ ⊆ U ∧ ∀ q ∈ ball p ρ, ‖Φ q‖ ≤ M := by
  obtain ⟨ρ1, hρ1, M, hM⟩ := hb p hp
  obtain ⟨ρ2, hρ2, hsub⟩ := Metric.isOpen_iff.1 hU p hp
  refine ⟨min ρ1 ρ2, lt_min hρ1 hρ2, M, (norm_nonneg _).trans (hM p (mem_ball_self hρ1)),
    (ball_subset_ball (min_le_right _ _)).trans hsub, fun q hq => hM q (ball_subset_ball (min_le_left _ _) hq)⟩

/-- Cauchy estimates in the first variable on a ball of half the radius. -/
theorem s7g_h_slice {Φ : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (h1 : ∀ p ∈ U, DifferentiableAt ℂ (fun z => Φ (z, p.2)) p.1)
    {p : ℂ × ℂ} {ρ M : ℝ} (hρ : 0 < ρ) (hpU : ball p ρ ⊆ U) (hM : ∀ q ∈ ball p ρ, ‖Φ q‖ ≤ M)
    {q : ℂ × ℂ} (hq : dist q p < ρ / 2) :
    ‖deriv (fun z => Φ (z, q.2)) q.1‖ ≤ 2 * M / (ρ / 2) ∧
      (∀ t : ℂ, ‖t‖ ≤ ρ / 2 → ‖Φ (q.1 + t, q.2) - Φ q‖ ≤ 2 * M * ‖t‖ / (ρ / 2)) ∧
      ∀ t : ℂ, ‖t‖ ≤ ρ / 2 →
        ‖Φ (q.1 + t, q.2) - Φ q - t * deriv (fun z => Φ (z, q.2)) q.1‖ ≤ 4 * M * ‖t‖ ^ 2 / (ρ / 2) ^ 2 := by
  have hq' := hq
  rw [Prod.dist_eq, max_lt_iff] at hq'
  have hmem : ∀ t ∈ closedBall (0 : ℂ) (ρ / 2), (q.1 + t, q.2) ∈ ball p ρ := by
    intro t ht
    rw [mem_closedBall_zero_iff] at ht
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · calc dist (q.1 + t) p.1 ≤ dist (q.1 + t) q.1 + dist q.1 p.1 := dist_triangle _ _ _
        _ < ρ := by
          rw [dist_eq_norm, add_sub_cancel_left]
          linarith [hq'.1]
    · show dist q.2 p.2 < ρ
      linarith [hq'.2]
  set φ : ℂ → ℂ := fun t => Φ (q.1 + t, q.2) with hφ
  have hd : DifferentiableOn ℂ φ (closedBall 0 (ρ / 2)) := by
    intro t ht
    have h := h1 (q.1 + t, q.2) (hpU (hmem t ht))
    have hadd : DifferentiableAt ℂ (fun s : ℂ => q.1 + s) t := (differentiableAt_const _).add differentiableAt_id
    exact (DifferentiableAt.comp t h hadd).differentiableWithinAt
  have hM' : ∀ t ∈ closedBall (0 : ℂ) (ρ / 2), ‖φ t‖ ≤ M := fun t ht => hM _ (hmem t ht)
  obtain ⟨ha, hb, hc⟩ := QCV.qcv_taylor2 (half_pos hρ) hd hM'
  have hder : deriv φ 0 = deriv (fun z => Φ (z, q.2)) q.1 := by
    rw [hφ, deriv_comp_const_add (fun z => Φ (z, q.2)) q.1 0, add_zero]
  have hφ0 : φ 0 = Φ q := by
    simp only [hφ, add_zero]
  refine ⟨hder ▸ ha, fun t ht => ?_, fun t ht => ?_⟩
  · have h := hb t (mem_closedBall_zero_iff.2 ht)
    rwa [hφ0] at h
  · have h := hc t (mem_closedBall_zero_iff.2 ht)
    rwa [hφ0, hder, smul_eq_mul] at h

/-- The partial derivative in the first variable is holomorphic in the second variable
(locally uniform limit of difference quotients). -/
theorem s7g_h_dw {Φ : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (h1 : ∀ p ∈ U, DifferentiableAt ℂ (fun z => Φ (z, p.2)) p.1)
    (h2 : ∀ p ∈ U, DifferentiableAt ℂ (fun w => Φ (p.1, w)) p.2)
    (hb : ∀ p ∈ U, ∃ ρ > 0, ∃ M : ℝ, ∀ q ∈ ball p ρ, ‖Φ q‖ ≤ M) {p : ℂ × ℂ} (hp : p ∈ U) :
    DifferentiableAt ℂ (fun w => deriv (fun z => Φ (z, w)) p.1) p.2 := by
  obtain ⟨ρ, hρ, M, hM0, hpU, hM⟩ := s7g_h_loc hU hb hp
  set R : ℝ := ρ / 2 with hR
  have hR0 : 0 < R := half_pos hρ
  set S : Set ℂ := ball p.2 R with hS
  have hqS : ∀ w ∈ S, dist ((p.1, w) : ℂ × ℂ) p < R := by
    intro w hw
    rw [Prod.dist_eq, max_lt_iff, dist_self]
    exact ⟨hR0, hw⟩
  have hev : ∀ᶠ h in 𝓝[≠] (0 : ℂ), h ≠ 0 ∧ ‖h‖ < R := by
    filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hR0)] with h hh hb
    exact ⟨hh, mem_ball_zero_iff.1 hb⟩
  have hT : TendstoUniformlyOn (fun h w => (Φ (p.1 + h, w) - Φ (p.1, w)) / h)
      (fun w => deriv (fun z => Φ (z, w)) p.1) (𝓝[≠] (0 : ℂ)) S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hδ : 0 < ε * R ^ 2 / (4 * (M + 1)) := by positivity
    have hev2 : ∀ᶠ h in 𝓝[≠] (0 : ℂ), ‖h‖ < ε * R ^ 2 / (4 * (M + 1)) :=
      nhdsWithin_le_nhds (by
        filter_upwards [ball_mem_nhds (0 : ℂ) hδ] with h hh
        exact mem_ball_zero_iff.1 hh)
    filter_upwards [hev, hev2] with h hh hh2
    intro w hw
    obtain ⟨-, -, hc⟩ := s7g_h_slice h1 hρ hpU hM (hqS w hw)
    have hc' := hc h (le_of_lt (by rw [hR] at hh; exact hh.2))
    simp only at hc'
    have hn : 0 < ‖h‖ := norm_pos_iff.2 hh.1
    have heq : deriv (fun z => Φ (z, w)) p.1 - (Φ (p.1 + h, w) - Φ (p.1, w)) / h =
        -((Φ (p.1 + h, w) - Φ (p.1, w) - h * deriv (fun z => Φ (z, w)) p.1) / h) := by
      field_simp [hh.1]
      ring
    rw [dist_eq_norm, heq, norm_neg, norm_div, div_lt_iff₀ hn]
    calc _ ≤ 4 * M * ‖h‖ ^ 2 / (ρ / 2) ^ 2 := hc'
      _ < ε * ‖h‖ := by
        rw [← hR, div_lt_iff₀ (by positivity)]
        have h4 : 4 * (M + 1) * ‖h‖ < ε * R ^ 2 := by
          rw [lt_div_iff₀ (by positivity)] at hh2
          linarith
        nlinarith
  have hF : ∀ᶠ h in 𝓝[≠] (0 : ℂ), DifferentiableOn ℂ (fun w => (Φ (p.1 + h, w) - Φ (p.1, w)) / h) S := by
    filter_upwards [hev] with h hh
    intro w hw
    have hq := hqS w hw
    have hin1 : ((p.1 + h, w) : ℂ × ℂ) ∈ U := by
      apply hpU
      rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, add_sub_cancel_left]
      rw [Prod.dist_eq, max_lt_iff] at hq
      constructor <;> linarith [hh.2, hq.2]
    have hin0 : ((p.1, w) : ℂ × ℂ) ∈ U := by
      apply hpU
      rw [mem_ball]
      linarith
    exact (((h2 (p.1 + h, w) hin1).sub (h2 (p.1, w) hin0)).div_const h).differentiableWithinAt
  have hD := hT.tendstoLocallyUniformlyOn.differentiableOn hF isOpen_ball
  exact hD.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR0))

/-- The partial derivative in the first variable is holomorphic in the first variable. -/
theorem s7g_h_dz {Φ : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (h1 : ∀ p ∈ U, DifferentiableAt ℂ (fun z => Φ (z, p.2)) p.1) {p : ℂ × ℂ} (hp : p ∈ U) :
    DifferentiableAt ℂ (fun z => deriv (fun z' => Φ (z', p.2)) z) p.1 := by
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hU p hp
  have hin : ∀ z ∈ ball p.1 ρ, ((z, p.2) : ℂ × ℂ) ∈ U := by
    intro z hz
    apply hsub
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_self]
    exact ⟨hz, hρ⟩
  have hd : DifferentiableOn ℂ (fun z => Φ (z, p.2)) (ball p.1 ρ) :=
    fun z hz => (h1 _ (hin z hz)).differentiableWithinAt
  exact (hd.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))

/-- Local bound for the partial derivative in the first variable. -/
theorem s7g_h_dbound {Φ : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (h1 : ∀ p ∈ U, DifferentiableAt ℂ (fun z => Φ (z, p.2)) p.1)
    (hb : ∀ p ∈ U, ∃ ρ > 0, ∃ M : ℝ, ∀ q ∈ ball p ρ, ‖Φ q‖ ≤ M) {p : ℂ × ℂ} (hp : p ∈ U) :
    ∃ ρ > 0, ∃ M : ℝ, ∀ q ∈ ball p ρ, ‖deriv (fun z => Φ (z, q.2)) q.1‖ ≤ M := by
  obtain ⟨ρ, hρ, M, -, hpU, hM⟩ := s7g_h_loc hU hb hp
  exact ⟨ρ / 2, half_pos hρ, 2 * M / (ρ / 2), fun q hq => (s7g_h_slice h1 hρ hpU hM (mem_ball.1 hq)).1⟩

/-- **Joint differentiability** with the derivative given by the two partials. -/
theorem s7g_h_fderiv {Φ : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (h1 : ∀ p ∈ U, DifferentiableAt ℂ (fun z => Φ (z, p.2)) p.1)
    (h2 : ∀ p ∈ U, DifferentiableAt ℂ (fun w => Φ (p.1, w)) p.2)
    (hb : ∀ p ∈ U, ∃ ρ > 0, ∃ M : ℝ, ∀ q ∈ ball p ρ, ‖Φ q‖ ≤ M) {p : ℂ × ℂ} (hp : p ∈ U) :
    HasFDerivAt Φ (deriv (fun z => Φ (z, p.2)) p.1 • ContinuousLinearMap.fst ℂ ℂ ℂ +
      deriv (fun w => Φ (p.1, w)) p.2 • ContinuousLinearMap.snd ℂ ℂ ℂ) p := by
  obtain ⟨ρ, hρ, M, hM0, hpU, hM⟩ := s7g_h_loc hU hb hp
  set R : ℝ := ρ / 2 with hR
  have hR0 : 0 < R := half_pos hρ
  set k : ℂ → ℂ := fun w => deriv (fun z => Φ (z, w)) p.1 with hk
  set d2 : ℂ := deriv (fun w => Φ (p.1, w)) p.2 with hd2
  have hkc : ContinuousAt k p.2 := (s7g_h_dw hU h1 h2 hb hp).continuousAt
  have hs : Tendsto (fun h : ℂ × ℂ => h.2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_snd.tendsto (0 : ℂ × ℂ))
  have hkt : Tendsto (fun h : ℂ × ℂ => k (p.2 + h.2)) (𝓝 0) (𝓝 (k p.2)) :=
    hkc.tendsto.comp ((continuous_const.add continuous_snd).tendsto' 0 p.2 (by simp))
  have hC := (hasDerivAt_iff_isLittleO_nhds_zero.1 (h2 p hp).hasDerivAt)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hc3 : 0 < c / 3 := by positivity
  have hδ : 0 < c * R ^ 2 / (12 * (M + 1)) := by positivity
  have evA : ∀ᶠ h in 𝓝 (0 : ℂ × ℂ), ‖h‖ < min R (c * R ^ 2 / (12 * (M + 1))) := by
    filter_upwards [ball_mem_nhds (0 : ℂ × ℂ) (lt_min hR0 hδ)] with h hh
    exact mem_ball_zero_iff.1 hh
  have evB : ∀ᶠ h in 𝓝 (0 : ℂ × ℂ), dist (k (p.2 + h.2)) (k p.2) < c / 3 :=
    Metric.tendsto_nhds.1 hkt _ hc3
  have evC : ∀ᶠ h in 𝓝 (0 : ℂ × ℂ),
      ‖Φ (p.1, p.2 + h.2) - Φ (p.1, p.2) - h.2 • d2‖ ≤ c / 3 * ‖h.2‖ :=
    hs.eventually (hC.def hc3)
  filter_upwards [evA, evB, evC] with h hA hB hCh
  have hA1 := lt_of_lt_of_le hA (min_le_left _ _)
  have hA2 := lt_of_lt_of_le hA (min_le_right _ _)
  have h1n : ‖h.1‖ ≤ ‖h‖ := norm_fst_le h
  have h2n : ‖h.2‖ ≤ ‖h‖ := norm_snd_le h
  have hqd : dist ((p.1, p.2 + h.2) : ℂ × ℂ) p < ρ / 2 := by
    rw [Prod.dist_eq, max_lt_iff, dist_self, dist_eq_norm, add_sub_cancel_left]
    exact ⟨hR0, by linarith⟩
  obtain ⟨-, -, hT⟩ := s7g_h_slice h1 hρ hpU hM hqd
  have hTA := hT h.1 (by linarith)
  simp only at hTA
  have hph : p + h = (p.1 + h.1, p.2 + h.2) := rfl
  have hpp : Φ p = Φ (p.1, p.2) := rfl
  have hlin : (deriv (fun z => Φ (z, p.2)) p.1 • ContinuousLinearMap.fst ℂ ℂ ℂ +
      d2 • ContinuousLinearMap.snd ℂ ℂ ℂ) h = k p.2 * h.1 + d2 * h.2 := by
    simp [hk]
  rw [hlin, hph, hpp]
  have hsplit : Φ (p.1 + h.1, p.2 + h.2) - Φ (p.1, p.2) - (k p.2 * h.1 + d2 * h.2) =
      (Φ (p.1 + h.1, p.2 + h.2) - Φ (p.1, p.2 + h.2) - h.1 * k (p.2 + h.2)) +
        h.1 * (k (p.2 + h.2) - k p.2) + (Φ (p.1, p.2 + h.2) - Φ (p.1, p.2) - h.2 • d2) := by
    rw [smul_eq_mul]
    ring
  rw [hsplit]
  have bA : ‖Φ (p.1 + h.1, p.2 + h.2) - Φ (p.1, p.2 + h.2) - h.1 * k (p.2 + h.2)‖ ≤ c / 3 * ‖h‖ := by
    refine hTA.trans ?_
    rw [← hR, div_le_iff₀ (by positivity)]
    have h4 : 12 * (M + 1) * ‖h‖ ≤ c * R ^ 2 := by
      rw [lt_div_iff₀ (by positivity)] at hA2
      linarith
    have hh0 := norm_nonneg h
    have h1sq : ‖h.1‖ ^ 2 ≤ ‖h‖ ^ 2 := by gcongr
    nlinarith
  have bB : ‖h.1 * (k (p.2 + h.2) - k p.2)‖ ≤ c / 3 * ‖h‖ := by
    rw [norm_mul, ← dist_eq_norm, mul_comm]
    exact mul_le_mul hB.le h1n (norm_nonneg _) hc3.le
  have bC : ‖Φ (p.1, p.2 + h.2) - Φ (p.1, p.2) - h.2 • d2‖ ≤ c / 3 * ‖h‖ :=
    hCh.trans (by gcongr)
  calc _ ≤ ‖Φ (p.1 + h.1, p.2 + h.2) - Φ (p.1, p.2 + h.2) - h.1 * k (p.2 + h.2)‖ +
        ‖h.1 * (k (p.2 + h.2) - k p.2)‖ + ‖Φ (p.1, p.2 + h.2) - Φ (p.1, p.2) - h.2 • d2‖ := norm_add₃_le
    _ ≤ c / 3 * ‖h‖ + c / 3 * ‖h‖ + c / 3 * ‖h‖ := by gcongr
    _ = c * ‖h‖ := by ring

/-- Swapping the variables preserves the hypotheses. -/
theorem s7g_h_swap {Φ : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (h1 : ∀ p ∈ U, DifferentiableAt ℂ (fun z => Φ (z, p.2)) p.1)
    (h2 : ∀ p ∈ U, DifferentiableAt ℂ (fun w => Φ (p.1, w)) p.2)
    (hb : ∀ p ∈ U, ∃ ρ > 0, ∃ M : ℝ, ∀ q ∈ ball p ρ, ‖Φ q‖ ≤ M) :
    (∀ p ∈ Prod.swap ⁻¹' U, DifferentiableAt ℂ (fun z => Φ (p.2, z)) p.1) ∧
      (∀ p ∈ Prod.swap ⁻¹' U, DifferentiableAt ℂ (fun w => Φ (w, p.1)) p.2) ∧
      ∀ p ∈ Prod.swap ⁻¹' U, ∃ ρ > 0, ∃ M : ℝ, ∀ q ∈ ball p ρ, ‖Φ (q.2, q.1)‖ ≤ M := by
  refine ⟨fun p hp => h2 p.swap hp, fun p hp => h1 p.swap hp, fun p hp => ?_⟩
  obtain ⟨ρ, hρ, M, hM⟩ := hb p.swap hp
  refine ⟨ρ, hρ, M, fun q hq => hM q.swap ?_⟩
  simpa [mem_ball, Prod.dist_eq, max_comm] using hq

/-- The partial derivatives satisfy the same hypotheses (first variable). -/
theorem s7g_h_d1_class {Φ : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (h1 : ∀ p ∈ U, DifferentiableAt ℂ (fun z => Φ (z, p.2)) p.1)
    (h2 : ∀ p ∈ U, DifferentiableAt ℂ (fun w => Φ (p.1, w)) p.2)
    (hb : ∀ p ∈ U, ∃ ρ > 0, ∃ M : ℝ, ∀ q ∈ ball p ρ, ‖Φ q‖ ≤ M) :
    (∀ p ∈ U, DifferentiableAt ℂ (fun z => deriv (fun z' => Φ (z', p.2)) z) p.1) ∧
      (∀ p ∈ U, DifferentiableAt ℂ (fun w => deriv (fun z => Φ (z, w)) p.1) p.2) ∧
      ∀ p ∈ U, ∃ ρ > 0, ∃ M : ℝ, ∀ q ∈ ball p ρ, ‖deriv (fun z => Φ (z, q.2)) q.1‖ ≤ M :=
  ⟨fun _ hp => s7g_h_dz hU h1 hp, fun _ hp => s7g_h_dw hU h1 h2 hb hp, fun _ hp => s7g_h_dbound hU h1 hb hp⟩

/-- The partial derivatives satisfy the same hypotheses (second variable). -/
theorem s7g_h_d2_class {Φ : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (h1 : ∀ p ∈ U, DifferentiableAt ℂ (fun z => Φ (z, p.2)) p.1)
    (h2 : ∀ p ∈ U, DifferentiableAt ℂ (fun w => Φ (p.1, w)) p.2)
    (hb : ∀ p ∈ U, ∃ ρ > 0, ∃ M : ℝ, ∀ q ∈ ball p ρ, ‖Φ q‖ ≤ M) :
    (∀ p ∈ U, DifferentiableAt ℂ (fun z => deriv (fun w => Φ (z, w)) p.2) p.1) ∧
      (∀ p ∈ U, DifferentiableAt ℂ (fun w => deriv (fun w' => Φ (p.1, w')) w) p.2) ∧
      ∀ p ∈ U, ∃ ρ > 0, ∃ M : ℝ, ∀ q ∈ ball p ρ, ‖deriv (fun w => Φ (q.1, w)) q.2‖ ≤ M := by
  obtain ⟨g1, g2, gb⟩ := s7g_h_swap h1 h2 hb
  have hU' : IsOpen (Prod.swap ⁻¹' U) := hU.preimage continuous_swap
  obtain ⟨k1, k2, kb⟩ := s7g_h_d1_class (Φ := fun q => Φ (q.2, q.1)) hU' g1 g2 gb
  refine ⟨fun p hp => k2 p.swap (by simpa using hp), fun p hp => k1 p.swap (by simpa using hp), fun p hp => ?_⟩
  obtain ⟨ρ, hρ, M, hM⟩ := kb p.swap (by simpa using hp)
  refine ⟨ρ, hρ, M, fun q hq => hM q.swap ?_⟩
  simpa [mem_ball, Prod.dist_eq, max_comm] using hq

/-- **Hartogs-lite**: separately holomorphic and locally bounded implies `C^n` over `ℂ`. -/
theorem s7g_h_contDiffOn {U : Set (ℂ × ℂ)} (hU : IsOpen U) (n : ℕ) :
    ∀ Φ : ℂ × ℂ → ℂ, (∀ p ∈ U, DifferentiableAt ℂ (fun z => Φ (z, p.2)) p.1) →
      (∀ p ∈ U, DifferentiableAt ℂ (fun w => Φ (p.1, w)) p.2) →
      (∀ p ∈ U, ∃ ρ > 0, ∃ M : ℝ, ∀ q ∈ ball p ρ, ‖Φ q‖ ≤ M) → ContDiffOn ℂ n Φ U := by
  induction n with
  | zero =>
    intro Φ h1 h2 hb
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun p hp => (s7g_h_fderiv hU h1 h2 hb hp).continuousAt.continuousWithinAt
  | succ n ih =>
    intro Φ h1 h2 hb
    obtain ⟨a1, a2, ab⟩ := s7g_h_d1_class hU h1 h2 hb
    obtain ⟨b1, b2, bb⟩ := s7g_h_d2_class hU h1 h2 hb
    have hD1 := ih (fun p => deriv (fun z => Φ (z, p.2)) p.1) a1 a2 ab
    have hD2 := ih (fun p => deriv (fun w => Φ (p.1, w)) p.2) b1 b2 bb
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun p hp => (s7g_h_fderiv hU h1 h2 hb hp).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩
    refine ((hD1.smul (contDiffOn_const (c := ContinuousLinearMap.fst ℂ ℂ ℂ))).add
      (hD2.smul (contDiffOn_const (c := ContinuousLinearMap.snd ℂ ℂ ℂ)))).congr fun p hp => ?_
    exact (s7g_h_fderiv hU h1 h2 hb hp).fderiv


end TakhtajanTeo
