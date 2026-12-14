/-
Adapted from the complete parameter-integral proofs s7g_f2_Gint,
s7g_f2_cauchy and s7g_f2_param in TakhtajanTeo/Ch1/S7SecondVarGeneric.lean,
and qcv_line_diff / qcv_gateaux_to_frechet in QCVariationPlane.lean,
xiaodaonaoyangyang-prog/takhtajan_teo_wp, commit
8f343944cb72613d5e5b76e23e6717ee06079637 (Apache-2.0).
The source credits the integral Program G development to 下属1 and the
QCVariationPlane proof to 下属5. Original names and complete selected proof
bodies are retained, with only module and namespace boundaries adapted.
The concrete finite kernel slice follows S7Cor79.s7g_c79_dir and uses the
proved compact-domain bound on the same outer set and the full upper half-plane.
-/
module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.LocalBeltramiSpatialHolomorphy
public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.FiniteHarmonicCompactKernelBound
public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.TwoParameterHolomorphy
public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.BanachHolomorphicAnalytic

/-! # Analyticity of the finite harmonic kernel integral on a compact domain -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Complex Set MeasureTheory Metric Filter Topology Asymptotics
open scoped ENNReal NNReal ComplexConjugate Classical Real BigOperators ContDiff

namespace TakhtajanTeo
open LiZhongQC

namespace QCV
section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- A line-differentiability hypothesis at one base point transfers to every point of the line. -/
theorem qcv_line_diff {U : Set E} {f : E → F}
    (hg : ∀ x ∈ U, ∀ v : E, DifferentiableAt ℂ (fun t : ℂ => f (x + t • v)) 0)
    {a v : E} {t₀ : ℂ} (h : a + t₀ • v ∈ U) :
    DifferentiableAt ℂ (fun t : ℂ => f (a + t • v)) t₀ := by
  have h1 : DifferentiableAt ℂ (fun s : ℂ => f (a + t₀ • v + s • v)) ((fun t : ℂ => t - t₀) t₀) := by
    simp only [sub_self]; exact hg _ h v
  have h2 : DifferentiableAt ℂ (fun t : ℂ => t - t₀) t₀ := by fun_prop
  have h3 := DifferentiableAt.comp (f := fun t : ℂ => t - t₀) t₀ h1 h2
  have : (fun t : ℂ => f (a + t • v)) = (fun s : ℂ => f (a + t₀ • v + s • v)) ∘ (fun t : ℂ => t - t₀) := by
    funext t
    simp only [Function.comp]
    congr 1
    rw [sub_smul]; abel
  rw [this]; exact h3

/-- **Gateaux ⇒ Fréchet.** Locally bounded, Gateaux-holomorphic maps between complex Banach spaces are holomorphic. -/
theorem qcv_gateaux_to_frechet [CompleteSpace E] {U : Set E} (hU : IsOpen U) {f : E → F}
    (hloc : ∀ x ∈ U, ∃ r > 0, ∃ C : ℝ, ∀ y ∈ ball x r, ‖f y‖ ≤ C)
    (hg : ∀ x ∈ U, ∀ v : E, DifferentiableAt ℂ (fun t : ℂ => f (x + t • v)) 0) :
    DifferentiableOn ℂ f U := by
  intro x hx
  refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨r₀, hr₀, C, hC⟩ := hloc x hx
  set ρ : ℝ := min r₀ r₁ / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ0 : ρ < r₀ := by have := min_le_left r₀ r₁; linarith [lt_min hr₀ hr₁]
  have hρ1 : ρ < r₁ := by have := min_le_right r₀ r₁; linarith [lt_min hr₀ hr₁]
  have hcb : ∀ y ∈ closedBall x ρ, ‖f y‖ ≤ C := fun y hy =>
    hC y (closedBall_subset_ball hρ0 hy)
  have hsubU : closedBall x ρ ⊆ U := fun y hy => hball (closedBall_subset_ball hρ1 hy)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hcb x (mem_closedBall_self hρ.le))
  -- the derivative along a direction
  let D : E → F := fun v => deriv (fun t : ℂ => f (x + t • v)) 0
  -- one-variable data for a nonzero direction
  have hline : ∀ v : E, v ≠ 0 → DifferentiableOn ℂ (fun t : ℂ => f (x + t • v)) (closedBall 0 (ρ / ‖v‖)) ∧
      ∀ t ∈ closedBall (0 : ℂ) (ρ / ‖v‖), ‖f (x + t • v)‖ ≤ C := by
    intro v hv
    have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hmem : ∀ t ∈ closedBall (0 : ℂ) (ρ / ‖v‖), x + t • v ∈ closedBall x ρ := by
      intro t ht
      rw [mem_closedBall, dist_eq_norm] at *
      simp only [add_sub_cancel_left, norm_smul]
      have : ‖t‖ ≤ ρ / ‖v‖ := by simpa using ht
      calc ‖t‖ * ‖v‖ ≤ ρ / ‖v‖ * ‖v‖ := by gcongr
        _ = ρ := by field_simp
    refine ⟨fun t ht => ?_, fun t ht => hcb _ (hmem t ht)⟩
    exact (qcv_line_diff hg (hsubU (hmem t ht))).differentiableWithinAt
  have hF1 : ∀ v : E, ‖D v‖ ≤ 2 * C * ‖v‖ / ρ := by
    intro v
    by_cases hv : v = 0
    · simp [hv, D]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
      obtain ⟨hd, hb⟩ := hline v hv
      have := (qcv_taylor2 (div_pos hρ hvpos) hd hb).1
      calc ‖D v‖ ≤ 2 * C / (ρ / ‖v‖) := this
        _ = 2 * C * ‖v‖ / ρ := by field_simp
  have hF2 : ∀ z : E, ‖z‖ ≤ ρ → ‖f (x + z) - f x - D z‖ ≤ 4 * C * ‖z‖ ^ 2 / ρ ^ 2 := by
    intro z hz
    by_cases hv : z = 0
    · simp [hv, D]
    · have hvpos : 0 < ‖z‖ := norm_pos_iff.2 hv
      obtain ⟨hd, hb⟩ := hline z hv
      have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) (ρ / ‖z‖) := by
        rw [mem_closedBall_zero_iff, norm_one, le_div_iff₀ hvpos]; linarith
      have := (qcv_taylor2 (div_pos hρ hvpos) hd hb).2.2 1 h1
      simp only [one_smul, zero_smul, add_zero, norm_one, one_pow, mul_one] at this
      calc ‖f (x + z) - f x - D z‖ ≤ 4 * C / (ρ / ‖z‖) ^ 2 := this
        _ = 4 * C * ‖z‖ ^ 2 / ρ ^ 2 := by field_simp
  have hhom : ∀ (c : ℂ) (v : E), D (c • v) = c • D v := by
    intro c v
    have hd : HasDerivAt (fun t : ℂ => f (x + t • v)) (D v) ((fun t : ℂ => c * t) 0) := by
      have := (hg x hx v).hasDerivAt
      simpa [D] using this
    have hh : HasDerivAt (fun t : ℂ => c * t) c 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul c
    have := (hd.scomp 0 hh).deriv
    have e : (fun t : ℂ => f (x + t • (c • v))) = (fun t : ℂ => f (x + t • v)) ∘ (fun t : ℂ => c * t) := by
      funext t; simp only [Function.comp, smul_smul]; rw [mul_comm]
    simp only [D, e]
    rw [this]
  have hadd : ∀ v w : E, D (v + w) = D v + D w := by
    intro v w
    set N : ℝ := ‖v‖ + ‖w‖ + 1 with hN
    have hNpos : 0 < N := by positivity
    set R : ℝ := ρ / N with hR
    have hRpos : 0 < R := div_pos hρ hNpos
    have hRN : R * N = ρ := by rw [hR]; field_simp
    have hmem : ∀ s u : ℂ, ‖s‖ ≤ R → ‖u‖ ≤ R → (x + u • w) + s • v ∈ closedBall x ρ := by
      intro s u hs hu
      rw [mem_closedBall, dist_eq_norm]
      have : x + u • w + s • v - x = s • v + u • w := by abel
      rw [this]
      calc ‖s • v + u • w‖ ≤ ‖s • v‖ + ‖u • w‖ := norm_add_le _ _
        _ = ‖s‖ * ‖v‖ + ‖u‖ * ‖w‖ := by simp [norm_smul]
        _ ≤ R * ‖v‖ + R * ‖w‖ := by gcongr
        _ ≤ R * N := by rw [hN]; nlinarith
        _ = ρ := hRN
    have hmem0 : ∀ u : ℂ, ‖u‖ ≤ R → x + u • w ∈ closedBall x ρ := by
      intro u hu
      have := hmem 0 u (by simpa using hRpos.le) hu
      simpa using this
    let H : ℂ → ℂ → F := fun s u => f ((x + u • w) + s • v) - f (x + u • w)
    have hHs : ∀ u : ℂ, ‖u‖ ≤ R → DifferentiableOn ℂ (fun s => H s u) (closedBall 0 R) := by
      intro u hu s hs
      have hs' : ‖s‖ ≤ R := by simpa using hs
      refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.sub ?_ (differentiableAt_const _))
      exact qcv_line_diff hg (a := x + u • w) (v := v) (t₀ := s) (hsubU (hmem s u hs' hu))
    have hHu : ∀ s : ℂ, ‖s‖ ≤ R → DifferentiableOn ℂ (fun u => H s u) (closedBall 0 R) := by
      intro s hs u hu
      have hu' : ‖u‖ ≤ R := by simpa using hu
      refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.sub ?_ ?_)
      · have e : (fun u : ℂ => f ((x + u • w) + s • v)) = fun u : ℂ => f ((x + s • v) + u • w) := by
          funext u; congr 1; abel
        rw [e]
        refine qcv_line_diff hg (a := x + s • v) (v := w) (t₀ := u) (hsubU ?_)
        have := hmem s u hs hu'
        rwa [show x + s • v + u • w = x + u • w + s • v by abel]
      · exact qcv_line_diff hg (a := x) (v := w) (t₀ := u) (hsubU (hmem0 u hu'))
    have hHb : ∀ s u : ℂ, ‖s‖ ≤ R → ‖u‖ ≤ R → ‖H s u‖ ≤ 2 * C := by
      intro s u hs hu
      exact (norm_sub_le _ _).trans (by linarith [hcb _ (hmem s u hs hu), hcb _ (hmem0 u hu)])
    have hH0 : ∀ u : ℂ, H 0 u = 0 := by intro u; simp [H]
    have hS : ∀ s u : ℂ, ‖s‖ ≤ R → ‖u‖ ≤ R → ‖H s u‖ ≤ 4 * C * ‖s‖ / R := by
      intro s u hs hu
      have := (qcv_taylor2 hRpos (hHs u hu) (fun s' hs' => hHb s' u (by simpa using hs') hu)).2.1 s
        (mem_closedBall_zero_iff.2 hs)
      rw [hH0, sub_zero] at this
      calc ‖H s u‖ ≤ 2 * (2 * C) * ‖s‖ / R := this
        _ = 4 * C * ‖s‖ / R := by ring
    have hΔ : ∀ t : ℂ, ‖t‖ ≤ R → ‖H t t - H t 0‖ ≤ 24 * C * ‖t‖ ^ 2 / R ^ 2 := by
      intro t ht
      have hb : ∀ u ∈ closedBall (0 : ℂ) R, ‖H t u‖ ≤ 4 * C * ‖t‖ / R :=
        fun u hu => hS t u ht (by simpa using hu)
      have tay := qcv_taylor2 hRpos (hHu t ht) hb
      have h1 := tay.2.2 t (mem_closedBall_zero_iff.2 ht)
      have h2 := tay.1
      have hq : ‖t‖ / R ≤ 1 := (div_le_one hRpos).2 ht
      have hC' : 0 ≤ 16 * C * ‖t‖ ^ 2 / R ^ 2 := by positivity
      have h3 : 4 * (4 * C * ‖t‖ / R) * ‖t‖ ^ 2 / R ^ 2 ≤ 16 * C * ‖t‖ ^ 2 / R ^ 2 := by
        have e : 4 * (4 * C * ‖t‖ / R) * ‖t‖ ^ 2 / R ^ 2 = (16 * C * ‖t‖ ^ 2 / R ^ 2) * (‖t‖ / R) := by ring
        rw [e]
        calc (16 * C * ‖t‖ ^ 2 / R ^ 2) * (‖t‖ / R) ≤ (16 * C * ‖t‖ ^ 2 / R ^ 2) * 1 := by gcongr
          _ = _ := mul_one _
      have h4 : ‖t • deriv (fun u => H t u) 0‖ ≤ 8 * C * ‖t‖ ^ 2 / R ^ 2 := by
        rw [norm_smul]
        calc ‖t‖ * ‖deriv (fun u => H t u) 0‖ ≤ ‖t‖ * (2 * (4 * C * ‖t‖ / R) / R) := by gcongr
          _ = 8 * C * ‖t‖ ^ 2 / R ^ 2 := by ring
      calc ‖H t t - H t 0‖ ≤ ‖H t t - H t 0 - t • deriv (fun u => H t u) 0‖ + ‖t • deriv (fun u => H t u) 0‖ := by
            have := norm_add_le (H t t - H t 0 - t • deriv (fun u => H t u) 0) (t • deriv (fun u => H t u) 0)
            simpa using this
        _ ≤ 16 * C * ‖t‖ ^ 2 / R ^ 2 + 8 * C * ‖t‖ ^ 2 / R ^ 2 := add_le_add (h1.trans h3) h4
        _ = 24 * C * ‖t‖ ^ 2 / R ^ 2 := by ring
    have hkey : ∀ t : ℂ, ‖t‖ ≤ R → ‖t‖ * ‖D (v + w) - D v - D w‖ ≤ 36 * C * ‖t‖ ^ 2 / R ^ 2 := by
      intro t ht
      have hz : ∀ z : E, ‖z‖ ≤ ‖t‖ * N → ‖z‖ ≤ ρ → ‖f (x + z) - f x - D z‖ ≤ 4 * C * ‖t‖ ^ 2 / R ^ 2 := by
        intro z hz1 hz2
        refine (hF2 z hz2).trans ?_
        have : 4 * C * ‖z‖ ^ 2 / ρ ^ 2 ≤ 4 * C * (‖t‖ * N) ^ 2 / ρ ^ 2 := by gcongr
        refine this.trans (le_of_eq ?_)
        rw [← hRN]; field_simp
      have hnv : ‖t • v‖ ≤ ‖t‖ * N := by
        rw [norm_smul, hN]; gcongr; linarith [norm_nonneg w]
      have hnw : ‖t • w‖ ≤ ‖t‖ * N := by
        rw [norm_smul, hN]; gcongr; linarith [norm_nonneg v]
      have hnvw : ‖t • (v + w)‖ ≤ ‖t‖ * N := by
        rw [norm_smul, hN]; gcongr; linarith [norm_add_le v w]
      have hρle : ∀ z : E, ‖z‖ ≤ ‖t‖ * N → ‖z‖ ≤ ρ := fun z hz =>
        hz.trans (by rw [← hRN]; gcongr)
      have r1 := hz _ hnv (hρle _ hnv)
      have r2 := hz _ hnw (hρle _ hnw)
      have r3 := hz _ hnvw (hρle _ hnvw)
      have e3 : x + t • (v + w) = (x + t • w) + t • v := by rw [smul_add]; abel
      have hid : D (t • (v + w)) - D (t • v) - D (t • w) =
          (H t t - H t 0) + (f (x + t • v) - f x - D (t • v)) + (f (x + t • w) - f x - D (t • w)) -
            (f (x + t • (v + w)) - f x - D (t • (v + w))) := by
        simp only [H, e3, zero_smul, add_zero]; abel
      have hlhs : D (t • (v + w)) - D (t • v) - D (t • w) = t • (D (v + w) - D v - D w) := by
        rw [hhom, hhom, hhom, smul_sub, smul_sub]
      have hΔt := hΔ t ht
      calc ‖t‖ * ‖D (v + w) - D v - D w‖ = ‖D (t • (v + w)) - D (t • v) - D (t • w)‖ := by
            rw [hlhs, norm_smul]
        _ ≤ ‖H t t - H t 0‖ + ‖f (x + t • v) - f x - D (t • v)‖ + ‖f (x + t • w) - f x - D (t • w)‖ +
              ‖f (x + t • (v + w)) - f x - D (t • (v + w))‖ := by
            rw [hid]
            refine (norm_sub_le _ _).trans ?_
            gcongr
            exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
        _ ≤ 36 * C * ‖t‖ ^ 2 / R ^ 2 := by
            have : 24 * C * ‖t‖ ^ 2 / R ^ 2 + 4 * C * ‖t‖ ^ 2 / R ^ 2 + 4 * C * ‖t‖ ^ 2 / R ^ 2 +
                4 * C * ‖t‖ ^ 2 / R ^ 2 = 36 * C * ‖t‖ ^ 2 / R ^ 2 := by ring
            linarith
    by_contra hne
    have hq : 0 < ‖D (v + w) - D v - D w‖ := norm_pos_iff.2 (by
      intro h; apply hne; rw [sub_sub, sub_eq_zero] at h; exact h)
    set q : ℝ := ‖D (v + w) - D v - D w‖ with hqdef
    have hC1 : 0 < 72 * C + 1 := by linarith
    set τ : ℝ := min R (q * R ^ 2 / (72 * C + 1)) with hτdef
    have hτ : 0 < τ := lt_min hRpos (by positivity)
    have hτR : τ ≤ R := min_le_left _ _
    have hτq : τ ≤ q * R ^ 2 / (72 * C + 1) := min_le_right _ _
    have hk := hkey (τ : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]; exact hτR)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ] at hk
    have h0 : τ * q * R ^ 2 ≤ 36 * C * τ ^ 2 := (le_div_iff₀ (pow_pos hRpos 2)).1 hk
    have h1 : q * R ^ 2 ≤ 36 * C * τ := by
      refine le_of_mul_le_mul_left ?_ hτ
      nlinarith
    have h2 : τ * (72 * C + 1) ≤ q * R ^ 2 := (le_div_iff₀ hC1).1 hτq
    nlinarith [mul_nonneg hτ.le hC0]
  let Lm : E →ₗ[ℂ] F := { toFun := D, map_add' := hadd, map_smul' := hhom }
  let L : E →L[ℂ] F := LinearMap.mkContinuous Lm (2 * C / ρ) (fun v => by
    show ‖D v‖ ≤ 2 * C / ρ * ‖v‖
    calc ‖D v‖ ≤ 2 * C * ‖v‖ / ρ := hF1 v
      _ = 2 * C / ρ * ‖v‖ := by ring)
  have hL : ∀ h, L h = D h := fun h => rfl
  refine ((hasFDerivAt_iff_isLittleO_nhds_zero (f' := L)).2 ?_).differentiableAt
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hδ : 0 < min ρ (c * ρ ^ 2 / (4 * C + 1)) := lt_min hρ (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with h hh
  rw [mem_ball_zero_iff] at hh
  have hh1 : ‖h‖ ≤ ρ := (hh.trans_le (min_le_left _ _)).le
  have hh2 : ‖h‖ < c * ρ ^ 2 / (4 * C + 1) := hh.trans_le (min_le_right _ _)
  have := hF2 h hh1
  rw [hL]
  refine this.trans ?_
  have hpos : 0 < 4 * C + 1 := by linarith
  have h3 : 4 * C * ‖h‖ ≤ c * ρ ^ 2 := by
    have := (lt_div_iff₀ hpos).1 hh2
    nlinarith [norm_nonneg h]
  calc 4 * C * ‖h‖ ^ 2 / ρ ^ 2 = ‖h‖ * (4 * C * ‖h‖ / ρ ^ 2) := by ring
    _ ≤ ‖h‖ * c := by
      gcongr
      rw [div_le_iff₀ (pow_pos hρ 2)]
      exact h3
    _ = c * ‖h‖ := mul_comm _ _

end
end QCV

/-- The circle-parametrised family is integrable on `[0, 2π] × T` under a uniform `L¹(T)` bound. -/
theorem s7g_f2_Gint {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {m : Measure X} [SFinite m] {F : ℂ → X → ℂ} {T : Set X} (hT : MeasurableSet T) {c : ℂ} {R r : ℝ}
    (hr : 0 < r) (hrR : r ≤ R)
    (hc : ContinuousOn (fun p : ℂ × X => F p.1 p.2) (closedBall c R ×ˢ T))
    {M : ℝ} (hM : ∀ a ∈ closedBall c R, ∫⁻ x in T, ‖F a x‖ₑ ∂m ≤ ENNReal.ofReal M) :
    MeasureTheory.Integrable (fun q : ℝ × X => F (circleMap c r q.1) q.2)
      ((MeasureTheory.volume.restrict (Ioc 0 (2 * Real.pi))).prod (m.restrict T)) := by
  have hcm : ∀ θ : ℝ, circleMap c r θ ∈ closedBall c R := fun θ =>
    closedBall_subset_closedBall hrR (circleMap_mem_closedBall c hr.le θ)
  have hcont : ContinuousOn (fun q : ℝ × X => F (circleMap c r q.1) q.2) (Ioc 0 (2 * Real.pi) ×ˢ T) :=
    hc.comp (((continuous_circleMap c r).comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun q hq => ⟨hcm q.1, hq.2⟩)
  refine ⟨?_, ?_⟩
  · rw [MeasureTheory.Measure.prod_restrict]
    exact hcont.aestronglyMeasurable (measurableSet_Ioc.prod hT)
  · calc _ ≤ ∫⁻ θ in Ioc 0 (2 * Real.pi), ∫⁻ x in T, ‖F (circleMap c r θ) x‖ₑ ∂m :=
          MeasureTheory.lintegral_prod_le _
      _ ≤ ∫⁻ _θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal M := MeasureTheory.lintegral_mono fun θ => hM _ (hcm θ)
      _ < ⊤ := by
          rw [MeasureTheory.setLIntegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioc_lt_top

/-- Cauchy's formula under the integral sign (Fubini on `[0, 2π] × T`). -/
theorem s7g_f2_cauchy {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {m : Measure X} [SFinite m] {F : ℂ → X → ℂ} {T : Set X} (hT : MeasurableSet T) {c : ℂ} {R r : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hc : ContinuousOn (fun p : ℂ × X => F p.1 p.2) (closedBall c R ×ˢ T))
    (hhol : ∀ x ∈ T, DifferentiableOn ℂ (fun a => F a x) (ball c R))
    {M : ℝ} (hM : ∀ a ∈ closedBall c R, ∫⁻ x in T, ‖F a x‖ₑ ∂m ≤ ENNReal.ofReal M) {a : ℂ} (ha : a ∈ ball c r) :
    (2 * Real.pi * I : ℂ) • ∫ x in T, F a x ∂m = ∮ z in C(c, r), (z - a)⁻¹ • ∫ x in T, F z x ∂m := by
  have hG := s7g_f2_Gint hT hr hrR.le hc hM
  have hda : dist a c < r := ha
  set k : ℝ → ℂ := fun θ => deriv (circleMap c r) θ * (circleMap c r θ - a)⁻¹ with hk
  have hdist : ∀ θ : ℝ, ‖circleMap c r θ - c‖ = r := fun θ => by
    rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr]
  have hge : ∀ θ : ℝ, r - dist a c ≤ ‖circleMap c r θ - a‖ := by
    intro θ
    have h := norm_sub_norm_le (circleMap c r θ - c) (a - c)
    rw [hdist θ, sub_sub_sub_cancel_right, ← dist_eq_norm] at h
    exact h
  have hne : ∀ θ : ℝ, circleMap c r θ - a ≠ 0 := fun θ h => by
    have := hge θ
    rw [h, norm_zero] at this
    linarith
  have hkc : Continuous k := by
    have e : k = fun θ => circleMap 0 r θ * I * (circleMap c r θ - a)⁻¹ := by
      rw [hk]
      funext θ
      rw [deriv_circleMap]
    rw [e]
    exact ((continuous_circleMap 0 r).mul continuous_const).mul
      (((continuous_circleMap c r).sub continuous_const).inv₀ hne)
  have hkb : ∀ θ : ℝ, ‖k θ‖ ≤ r * (r - dist a c)⁻¹ := by
    intro θ
    rw [hk]
    simp only []
    rw [deriv_circleMap, norm_mul, norm_mul, norm_I, mul_one, norm_circleMap_zero, abs_of_pos hr, norm_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (sub_pos.2 hda) (hge θ)) hr.le
  have hH : MeasureTheory.Integrable (fun q : ℝ × X => k q.1 * F (circleMap c r q.1) q.2)
      ((MeasureTheory.volume.restrict (Ioc 0 (2 * Real.pi))).prod (m.restrict T)) :=
    hG.bdd_mul (hkc.comp continuous_fst).aestronglyMeasurable (Eventually.of_forall fun q => hkb q.1)
  have hswap := MeasureTheory.integral_integral_swap (f := fun θ x => k θ * F (circleMap c r θ) x) hH
  have e1 : (∮ z in C(c, r), (z - a)⁻¹ • ∫ x in T, F z x ∂m) =
      ∫ θ in Ioc 0 (2 * Real.pi), ∫ x in T, k θ * F (circleMap c r θ) x ∂m := by
    rw [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only [hk, smul_eq_mul]
    rw [MeasureTheory.integral_const_mul]
    ring
  have e2 : ∀ x ∈ T, ∫ θ in Ioc 0 (2 * Real.pi), k θ * F (circleMap c r θ) x = (2 * Real.pi * I : ℂ) * F a x := by
    intro x hx
    have hd : DifferentiableOn ℂ (fun z => F z x) (closedBall c r) := (hhol x hx).mono (closedBall_subset_ball hrR)
    have h := hd.circleIntegral_sub_inv_smul ha
    rw [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le] at h
    refine Eq.trans ?_ (h.trans (smul_eq_mul _ _))
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only [hk, smul_eq_mul]
    ring
  rw [e1, hswap, ← MeasureTheory.integral_smul]
  refine MeasureTheory.setIntegral_congr_fun hT fun x hx => ?_
  simp only [smul_eq_mul]
  rw [e2 x hx]

/-- **Holomorphy of a parameter integral** under joint continuity, pointwise holomorphy and a uniform `L¹`
bound. -/
theorem s7g_f2_param {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {m : Measure X} [SFinite m] {F : ℂ → X → ℂ} {T : Set X} (hT : MeasurableSet T) {c : ℂ} {R : ℝ}
    (hc : ContinuousOn (fun p : ℂ × X => F p.1 p.2) (closedBall c R ×ˢ T))
    (hhol : ∀ x ∈ T, DifferentiableOn ℂ (fun a => F a x) (ball c R))
    {M : ℝ} (hM : ∀ a ∈ closedBall c R, ∫⁻ x in T, ‖F a x‖ₑ ∂m ≤ ENNReal.ofReal M) :
    DifferentiableOn ℂ (fun a => ∫ x in T, F a x ∂m) (ball c R) := by
  intro a ha
  have hda : dist a c < R := ha
  have hd0 := dist_nonneg (x := a) (y := c)
  set r : ℝ := (dist a c + R) / 2 with hrdef
  have hr0 : 0 < r := by rw [hrdef]; linarith
  have hrR : r < R := by rw [hrdef]; linarith
  have har : a ∈ ball c r := by rw [mem_ball, hrdef]; linarith
  have hG := s7g_f2_Gint hT hr0 hrR.le hc hM
  have hci : CircleIntegrable (fun z => ∫ x in T, F z x ∂m) c r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).2 hG.integral_prod_left
  set r' : NNReal := ⟨r, hr0.le⟩ with hr'
  have hps := hasFPowerSeriesOn_cauchy_integral (R := r') hci (by
    show (0 : ℝ) < r
    exact hr0)
  have hmem : a ∈ Metric.eball c (r' : ENNReal) := by
    rw [Metric.eball_coe]
    exact har
  have hdo := (hps.differentiableOn a hmem).differentiableAt (Metric.isOpen_eball.mem_nhds hmem)
  have hev : (fun a' => ∫ x in T, F a' x ∂m) =ᶠ[𝓝 a]
      fun w => (2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(c, (r' : ℝ)), (z - w)⁻¹ • ∫ x in T, F z x ∂m := by
    filter_upwards [isOpen_ball.mem_nhds har] with w hw
    rw [show ((r' : ℝ)) = r from rfl, ← s7g_f2_cauchy hT hr0 hrR hc hhol hM hw, smul_smul,
      inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_smul]
  exact (hdo.congr_of_eventuallyEq hev).differentiableWithinAt

/-- The literal double-kernel density for the same finite harmonic frame. -/
def finiteHarmonicKernelDensity {d : ℕ} (a : Fin d → ℂ → ℂ) (j k : Fin d)
    (Q : (Fin d → ℂ) × (Fin d → ℂ)) (x : ℂ × ℂ) : ℂ :=
  let W := normalizedSolution (finiteHarmonicComplexCoefficient a Q)
  conj (a k x.1) * (a j x.2 *
    (dz W x.2 * dz W (conj x.1) / (W x.2 - W (conj x.1)) ^ 2) ^ 2)

private theorem finiteHarmonicKernelDensity_slice {d : ℕ}
    (a φ : Fin d → ℂ → ℂ) (ha : ∀ i, IsHarmonicU (a i) (φ i))
    (C : Fin d → ℝ) (hC0 : ∀ i, 0 ≤ C i)
    (hC : ∀ i u, u ∈ upperHalf → ‖a i u‖ ≤ C i)
    {F : Set ℂ} (hFU : F ⊆ upperHalf)
    (Q₀ e : (Fin d → ℂ) × (Fin d → ℂ)) {c : ℂ} {r : ℝ}
    (hsmall : ∀ t ∈ closedBall c r, ‖Q₀ + t • e‖ * ∑ i, C i < 1) (j k : Fin d) :
    ContinuousOn (fun q : ℂ × (ℂ × ℂ) =>
      finiteHarmonicKernelDensity a j k (Q₀ + q.1 • e) q.2)
      (closedBall c r ×ˢ (F ×ˢ upperHalf)) ∧
      ∀ x ∈ F ×ˢ upperHalf, DifferentiableOn ℂ
        (fun t => finiteHarmonicKernelDensity a j k (Q₀ + t • e) x) (ball c r) := by
  let W := fun Q => normalizedSolution (finiteHarmonicComplexCoefficient a Q)
  let V : Set (ℂ × ℂ) := {P | ‖P.1 • e + P.2 • Q₀‖ * ∑ i, C i < 1}
  obtain ⟨hWc, hDc, hinj, hhol⟩ :=
    finiteHarmonicComplexCoefficient_solution_spatial_slice a φ ha C hC0 hC e Q₀
  have hVt : ∀ t ∈ closedBall c r, (t, (1 : ℂ)) ∈ V := by
    intro t ht
    change ‖t • e + (1 : ℂ) • Q₀‖ * ∑ i, C i < 1
    rw [one_smul, add_comm]
    exact hsmall t ht
  have him1 : ∀ x ∈ F ×ˢ upperHalf, x.2.im ≠ 0 :=
    fun x hx => (hx.2 : 0 < x.2.im).ne'
  have him2 : ∀ x ∈ F ×ˢ upperHalf, (conj x.1).im ≠ 0 := by
    intro x hx
    rw [Complex.conj_im]
    exact neg_ne_zero.mpr (hFU hx.1 : 0 < x.1.im).ne'
  have hne : ∀ t ∈ closedBall c r, ∀ x ∈ F ×ˢ upperHalf,
      (W (Q₀ + t • e) x.2 - W (Q₀ + t • e) (conj x.1)) ^ 2 ≠ 0 := by
    intro t ht x hx
    have hi : Function.Injective (W (Q₀ + t • e)) := by
      simpa only [one_smul, add_comm] using hinj (t, 1) (hVt t ht)
    refine pow_ne_zero 2 (sub_ne_zero.mpr fun h => ?_)
    have h' := hi h
    have him : x.2.im = (conj x.1).im := congrArg Complex.im h'
    rw [Complex.conj_im] at him
    have hs : 0 < x.1.im := hFU hx.1
    have hτ : 0 < x.2.im := hx.2
    linarith
  refine ⟨?_, ?_⟩
  · have m2 : MapsTo (fun q : ℂ × (ℂ × ℂ) => ((q.1, (1 : ℂ)), q.2.2))
        (closedBall c r ×ˢ (F ×ˢ upperHalf)) (V ×ˢ {u : ℂ | u.im ≠ 0}) :=
      fun q hq => ⟨hVt q.1 hq.1, him1 q.2 hq.2⟩
    have m1 : MapsTo (fun q : ℂ × (ℂ × ℂ) => ((q.1, (1 : ℂ)), conj q.2.1))
        (closedBall c r ×ˢ (F ×ˢ upperHalf)) (V ×ˢ {u : ℂ | u.im ≠ 0}) :=
      fun q hq => ⟨hVt q.1 hq.1, him2 q.2 hq.2⟩
    have c2 : Continuous (fun q : ℂ × (ℂ × ℂ) => ((q.1, (1 : ℂ)), q.2.2)) := by fun_prop
    have c1 : Continuous (fun q : ℂ × (ℂ × ℂ) => ((q.1, (1 : ℂ)), conj q.2.1)) := by fun_prop
    have hW2 : ContinuousOn (fun q : ℂ × (ℂ × ℂ) => W (Q₀ + q.1 • e) q.2.2)
        (closedBall c r ×ˢ (F ×ˢ upperHalf)) := by
      simpa only [Function.comp_def, one_smul, add_comm] using hWc.comp c2.continuousOn m2
    have hW1 : ContinuousOn (fun q : ℂ × (ℂ × ℂ) => W (Q₀ + q.1 • e) (conj q.2.1))
        (closedBall c r ×ˢ (F ×ˢ upperHalf)) := by
      simpa only [Function.comp_def, one_smul, add_comm] using hWc.comp c1.continuousOn m1
    have hD2 : ContinuousOn (fun q : ℂ × (ℂ × ℂ) => dz (W (Q₀ + q.1 • e)) q.2.2)
        (closedBall c r ×ˢ (F ×ˢ upperHalf)) := by
      simpa only [Function.comp_def, one_smul, add_comm] using hDc.comp c2.continuousOn m2
    have hD1 : ContinuousOn (fun q : ℂ × (ℂ × ℂ) => dz (W (Q₀ + q.1 • e)) (conj q.2.1))
        (closedBall c r ×ˢ (F ×ˢ upperHalf)) := by
      simpa only [Function.comp_def, one_smul, add_comm] using hDc.comp c1.continuousOn m1
    have hA : ContinuousOn (fun q : ℂ × (ℂ × ℂ) => conj (a k q.2.1))
        (closedBall c r ×ˢ (F ×ˢ upperHalf)) :=
      Complex.continuous_conj.comp_continuousOn
        ((harmonicU_continuousOn (ha k)).comp continuous_snd.fst.continuousOn
          fun q hq => hFU hq.2.1)
    have hB : ContinuousOn (fun q : ℂ × (ℂ × ℂ) => a j q.2.2)
        (closedBall c r ×ˢ (F ×ˢ upperHalf)) :=
      (harmonicU_continuousOn (ha j)).comp continuous_snd.snd.continuousOn fun q hq => hq.2.2
    exact hA.mul (hB.mul (((hD2.mul hD1).div ((hW2.sub hW1).pow 2)
      fun q hq => hne q.1 hq.1 q.2 hq.2).pow 2))
  · intro x hx t ht
    have hP := hVt t (ball_subset_closedBall ht)
    have hτ : DifferentiableAt ℂ (fun b => W (Q₀ + b • e) x.2) t ∧
        DifferentiableAt ℂ (fun b => dz (W (Q₀ + b • e)) x.2) t := by
      simpa only [one_smul, add_comm] using hhol (t, 1) hP x.2 (him1 x hx)
    have hs : DifferentiableAt ℂ (fun b => W (Q₀ + b • e) (conj x.1)) t ∧
        DifferentiableAt ℂ (fun b => dz (W (Q₀ + b • e)) (conj x.1)) t := by
      simpa only [one_smul, add_comm] using hhol (t, 1) hP (conj x.1) (him2 x hx)
    exact ((differentiableAt_const _).mul ((differentiableAt_const _).mul
      (((hτ.2.mul hs.2).div ((hτ.1.sub hs.1).pow 2)
        (hne t (ball_subset_closedBall ht) x hx)).pow 2))).differentiableWithinAt

/-- On the same compact outer domain, the literal finite kernel is integrable
and its original iterated integral is jointly analytic in all complex
parameters near zero. Harmonicity supplies every coefficient and L1 bound. -/
theorem finiteHarmonicKernelIntegral_analytic {d : ℕ}
    (a φ : Fin d → ℂ → ℂ) (ha : ∀ i, IsHarmonicU (a i) (φ i))
    (F : Set ℂ) (hF : IsCompact F) (hFU : F ⊆ upperHalf) :
    ∃ r : ℝ, 0 < r ∧ ∀ j k : Fin d,
      (∀ Q ∈ ball (0 : (Fin d → ℂ) × (Fin d → ℂ)) r,
        IntegrableOn (finiteHarmonicKernelDensity a j k Q) (F ×ˢ upperHalf)) ∧
      AnalyticOnNhd ℂ
        (fun Q : (Fin d → ℂ) × (Fin d → ℂ) =>
          let W := normalizedSolution (finiteHarmonicComplexCoefficient a Q)
          (12 / Real.pi : ℂ) * ∫ s in F, conj (a k s) * ∫ τ in upperHalf,
            a j τ * (dz W τ * dz W (conj s) / (W τ - W (conj s)) ^ 2) ^ 2)
        (ball 0 r) := by
  choose C hC0 hC using fun i => harmonicU_bounded (ha i)
  have hCsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC0 i
  obtain ⟨rK, hrK, hBK⟩ := finiteHarmonicComplexCoefficient_compact_weighted_kernel_bound a φ ha
  let r := min rK (1 / ((∑ i, C i) + 1))
  have hr : 0 < r := lt_min hrK (by positivity)
  have hsmall : ∀ Q ∈ ball (0 : (Fin d → ℂ) × (Fin d → ℂ)) r,
      ‖Q‖ * ∑ i, C i < 1 := by
    intro Q hQ
    have hQr : ‖Q‖ < 1 / ((∑ i, C i) + 1) :=
      (mem_ball_zero_iff.mp hQ).trans_le (min_le_right _ _)
    calc
      _ ≤ ‖Q‖ * ((∑ i, C i) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < 1 := (lt_div_iff₀ (by positivity)).mp hQr
  have hT : MeasurableSet (F ×ˢ upperHalf) := hF.isClosed.measurableSet.prod isOpen_upperHalf.measurableSet
  refine ⟨r, hr, ?_⟩
  intro j k
  let Φ := fun Q : (Fin d → ℂ) × (Fin d → ℂ) =>
    ∫ x in F ×ˢ upperHalf, finiteHarmonicKernelDensity a j k Q x
  have hbound : ∀ ρ : ℝ, ρ < r → ∃ M : ℝ≥0∞, M < (∞ : ℝ≥0∞) ∧
      ∀ Q ∈ closedBall (0 : (Fin d → ℂ) × (Fin d → ℂ)) ρ,
        ∫⁻ x in F ×ˢ upperHalf, ‖finiteHarmonicKernelDensity a j k Q x‖ₑ ≤ M := by
    intro ρ hρ
    obtain ⟨M, hMfin, hM⟩ := hBK F hF hFU ρ (hρ.trans_le (min_le_left _ _))
      (fun s => conj (a k s)) (a j) (C k) (C j)
      (fun s hs => by rw [Complex.norm_conj]; exact hC k s (hFU hs)) (hC j)
    exact ⟨M, hMfin, hM⟩
  have hcont : ∀ Q ∈ ball (0 : (Fin d → ℂ) × (Fin d → ℂ)) r,
      ContinuousOn (finiteHarmonicKernelDensity a j k Q) (F ×ˢ upperHalf) := by
    intro Q hQ
    have hs := finiteHarmonicKernelDensity_slice a φ ha C hC0 hC hFU Q 0
      (c := 0) (r := 1) (fun _ _ => by simpa only [smul_zero, add_zero] using hsmall Q hQ) j k
    have hc := hs.1.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1), hx⟩)
    simpa only [Function.comp_def, id, smul_zero, add_zero] using hc
  have hInt : ∀ Q ∈ ball (0 : (Fin d → ℂ) × (Fin d → ℂ)) r,
      IntegrableOn (finiteHarmonicKernelDensity a j k Q) (F ×ˢ upperHalf) := by
    intro Q hQ
    obtain ⟨ρ, hQρ, hρr⟩ := exists_between (mem_ball_zero_iff.mp hQ)
    obtain ⟨M, hMfin, hM⟩ := hbound ρ hρr
    refine ⟨(hcont Q hQ).aestronglyMeasurable hT, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    exact (hM Q (mem_closedBall_zero_iff.mpr hQρ.le)).trans_lt hMfin
  refine ⟨hInt, ?_⟩
  have hloc : ∀ Q ∈ ball (0 : (Fin d → ℂ) × (Fin d → ℂ)) r,
      ∃ δ > 0, ∃ M : ℝ, ∀ Y ∈ ball Q δ, ‖Φ Y‖ ≤ M := by
    intro Q hQ
    obtain ⟨ρ, hQρ, hρr⟩ := exists_between (mem_ball_zero_iff.mp hQ)
    obtain ⟨M, hMfin, hM⟩ := hbound ρ hρr
    refine ⟨ρ - ‖Q‖, sub_pos.mpr hQρ, M.toReal, ?_⟩
    intro Y hY
    have hYρ : ‖Y‖ ≤ ρ := by
      have hdist : ‖Y - Q‖ < ρ - ‖Q‖ := by simpa only [mem_ball, dist_eq_norm] using hY
      calc
        ‖Y‖ = ‖Y - Q + Q‖ := by rw [sub_add_cancel]
        _ ≤ ‖Y - Q‖ + ‖Q‖ := norm_add_le _ _
        _ ≤ ρ := by linarith
    calc
      ‖Φ Y‖ ≤ (∫⁻ x in F ×ˢ upperHalf, ‖finiteHarmonicKernelDensity a j k Y x‖ₑ).toReal := by
        simpa only [Φ, ofReal_norm] using norm_integral_le_lintegral_norm
          (μ := volume.restrict (F ×ˢ upperHalf)) (finiteHarmonicKernelDensity a j k Y)
      _ ≤ M.toReal := ENNReal.toReal_mono hMfin.ne (hM Y (mem_closedBall_zero_iff.mpr hYρ))
  have hgateaux : ∀ Q ∈ ball (0 : (Fin d → ℂ) × (Fin d → ℂ)) r,
      ∀ e : (Fin d → ℂ) × (Fin d → ℂ),
        DifferentiableAt ℂ (fun t : ℂ => Φ (Q + t • e)) 0 := by
    intro Q hQ e
    obtain ⟨ρ, hQρ, hρr⟩ := exists_between (mem_ball_zero_iff.mp hQ)
    obtain ⟨M, hMfin, hM⟩ := hbound ρ hρr
    let δ := (ρ - ‖Q‖) / (‖e‖ + 1)
    have hδ : 0 < δ := div_pos (sub_pos.mpr hQρ) (by positivity)
    have hδeq : δ * (‖e‖ + 1) = ρ - ‖Q‖ := div_mul_cancel₀ _ (by positivity)
    have himage : ∀ t ∈ closedBall (0 : ℂ) δ,
        Q + t • e ∈ closedBall (0 : (Fin d → ℂ) × (Fin d → ℂ)) ρ := by
      intro t ht
      apply mem_closedBall_zero_iff.mpr
      have htδ : ‖t‖ ≤ δ := mem_closedBall_zero_iff.mp ht
      calc
        ‖Q + t • e‖ ≤ ‖Q‖ + ‖t • e‖ := norm_add_le _ _
        _ = ‖Q‖ + ‖t‖ * ‖e‖ := by rw [norm_smul]
        _ ≤ ‖Q‖ + δ * ‖e‖ := by gcongr
        _ ≤ ‖Q‖ + δ * (‖e‖ + 1) := by gcongr; linarith
        _ = ρ := by rw [hδeq]; ring
    have hline : ∀ t ∈ closedBall (0 : ℂ) δ, ‖Q + t • e‖ * ∑ i, C i < 1 :=
      fun t ht => hsmall _ (closedBall_subset_ball hρr (himage t ht))
    obtain ⟨hc, hh⟩ := finiteHarmonicKernelDensity_slice a φ ha C hC0 hC hFU Q e hline j k
    have hM' : ∀ t ∈ closedBall (0 : ℂ) δ,
        ∫⁻ x in F ×ˢ upperHalf, ‖finiteHarmonicKernelDensity a j k (Q + t • e) x‖ₑ ≤
          ENNReal.ofReal M.toReal := by
      intro t ht
      rw [ENNReal.ofReal_toReal hMfin.ne]
      exact hM _ (himage t ht)
    have hd := s7g_f2_param (m := volume) hT hc hh hM'
    exact (hd 0 (mem_ball_self hδ)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
  have hd : DifferentiableOn ℂ Φ (ball 0 r) := QCV.qcv_gateaux_to_frechet isOpen_ball hloc hgateaux
  have heq : EqOn
      (fun Q : (Fin d → ℂ) × (Fin d → ℂ) =>
        let W := normalizedSolution (finiteHarmonicComplexCoefficient a Q)
        ∫ s in F, conj (a k s) * ∫ τ in upperHalf,
          a j τ * (dz W τ * dz W (conj s) / (W τ - W (conj s)) ^ 2) ^ 2)
      Φ (ball 0 r) := by
    intro Q hQ
    symm
    have hi := hInt Q hQ
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
    change (∫ x in F ×ˢ upperHalf, finiteHarmonicKernelDensity a j k Q x) = _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa only [finiteHarmonicKernelDensity, integral_const_mul] using integral_prod _ hi
  exact bha_analyticOnNhd isOpen_ball ((hd.congr heq).const_mul (12 / Real.pi : ℂ))

end TakhtajanTeo
