/-
Adapted from the complete compact-coefficient operator and Neumann estimates
in TakhtajanTeo/Ch1/WRegFoundation.lean, xiaodaonaoyangyang-prog/takhtajan_teo_wp,
commit 8f343944cb72613d5e5b76e23e6717ee06079637 (Apache-2.0).
The source attributes this block to 下属1 ([W1]); original declaration names
and owner markers are retained. The later smooth compact family and local
spatial-holomorphy consumer use these estimates without adding regularity
premises to the original finite harmonic WP family.
-/
module

public import LowDimensionalTopology.External.LiZhongQC.Ch02.S11_IntegralOperators

/-! # Smooth compact Beltrami coefficients: operators and Neumann estimates -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Complex Set MeasureTheory Metric Filter Topology
open scoped ENNReal ComplexConjugate Classical Real

namespace TakhtajanTeo
open LiZhongQC

/-- `ζ ↦ Dω(ζ) w` has derivative `v ↦ D²ω(ζ) v w`. -/
theorem wr_hasFDerivAt_fderiv_apply {ω : ℂ → ℂ} {ζ : ℂ} (hd : DifferentiableAt ℝ (fderiv ℝ ω) ζ) (w : ℂ) :
    HasFDerivAt (fun x => fderiv ℝ ω x w)
      ((ContinuousLinearMap.apply ℝ ℂ w).comp (fderiv ℝ (fderiv ℝ ω) ζ)) ζ :=
  (ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt.comp ζ hd.hasFDerivAt

/-- The derivative of `dz ω` in direction `v`, in terms of `D²ω`. -/
theorem wr_fderiv_dz_apply {ω : ℂ → ℂ} {ζ : ℂ} (hd : DifferentiableAt ℝ (fderiv ℝ ω) ζ) (v : ℂ) :
    fderiv ℝ (dz ω) ζ v =
      (fderiv ℝ (fderiv ℝ ω) ζ v 1 - I * fderiv ℝ (fderiv ℝ ω) ζ v I) / 2 := by
  have h1 := wr_hasFDerivAt_fderiv_apply hd 1
  have hI := wr_hasFDerivAt_fderiv_apply hd I
  have h := HasFDerivAt.const_mul (HasFDerivAt.sub h1 (hI.const_mul I)) (2 : ℂ)⁻¹
  have heq : dz ω = fun x => (2 : ℂ)⁻¹ * (fderiv ℝ ω x 1 - I * fderiv ℝ ω x I) := by
    funext x
    show (fderiv ℝ ω x 1 - I * fderiv ℝ ω x I) / 2 = _
    rw [div_eq_inv_mul]
  rw [heq, show (fun x => (2 : ℂ)⁻¹ * (fderiv ℝ ω x 1 - I * fderiv ℝ ω x I)) =
      (fun y => (2 : ℂ)⁻¹ * ((fun x => fderiv ℝ ω x 1) - fun y => I * fderiv ℝ ω y I) y) from rfl, h.fderiv]
  simp [div_eq_inv_mul]

/-- `dz` of a directional derivative, in terms of `D²ω`. -/
theorem wr_dz_fderiv_apply {ω : ℂ → ℂ} {ζ : ℂ} (hd : DifferentiableAt ℝ (fderiv ℝ ω) ζ) (v : ℂ) :
    dz (fun x => fderiv ℝ ω x v) ζ =
      (fderiv ℝ (fderiv ℝ ω) ζ 1 v - I * fderiv ℝ (fderiv ℝ ω) ζ I v) / 2 := by
  show (fderiv ℝ (fun x => fderiv ℝ ω x v) ζ 1 - I * fderiv ℝ (fun x => fderiv ℝ ω x v) ζ I) / 2 = _
  rw [(wr_hasFDerivAt_fderiv_apply hd v).fderiv]
  simp

theorem wr_cauchyT_contDiff_top {ω : ℂ → ℂ} (hω : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω)
    (hc : HasCompactSupport ω) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cauchyT ω) := by
  rw [cauchyT_eq_convolution]
  exact hc.contDiff_convolution_right _ locallyIntegrable_cauchyKernel hω

theorem wr_dz_contDiff_top {ω : ℂ → ℂ} (hω : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (dz ω) := by
  have hD : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ ω) := hω.fderiv_right (by simp)
  have heq : dz ω = fun x => (fderiv ℝ ω x 1 - I * fderiv ℝ ω x I) / 2 := rfl
  rw [heq]
  exact ((hD.clm_apply contDiff_const).sub (contDiff_const.mul (hD.clm_apply contDiff_const))).div_const 2

theorem wr_dz_hasCompactSupport {ω : ℂ → ℂ} (hc : HasCompactSupport ω) : HasCompactSupport (dz ω) := by
  apply (hc.fderiv (𝕜 := ℝ)).mono
  intro z hz
  contrapose hz
  simp only [Function.mem_support, not_not] at hz ⊢
  show (fderiv ℝ ω z 1 - I * fderiv ℝ ω z I) / 2 = 0
  rw [hz]
  simp

theorem wr_fderiv_apply_contDiff_top {ω : ℂ → ℂ} (hω : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω) (v : ℂ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun ζ => fderiv ℝ ω ζ v) :=
  (hω.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const

theorem wr_fderiv_apply_hasCompactSupport {ω : ℂ → ℂ} (hc : HasCompactSupport ω) (v : ℂ) :
    HasCompactSupport (fun ζ => fderiv ℝ ω ζ v) := by
  apply (hc.fderiv (𝕜 := ℝ)).mono
  intro z hz
  contrapose hz
  simp only [Function.mem_support, not_not] at hz ⊢
  rw [hz]
  simp

/-- (A1) `[W1]` The Hilbert transform of a `C_c^∞` function is smooth and commutes with real directional
derivatives. -/
theorem wr_hilbertSmooth_fderiv {ω : ℂ → ℂ} (hω : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω)
    (hc : HasCompactSupport ω) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hilbertHSmooth ω) ∧
      ∀ z v : ℂ, fderiv ℝ (hilbertHSmooth ω) z v = hilbertHSmooth (fun ζ => fderiv ℝ ω ζ v) z := by
  have hH := (i1_hilbertH_eq_cauchyT_dz hω hc).1
  have hdz := wr_dz_contDiff_top hω
  have hdzc := wr_dz_hasCompactSupport hc
  refine ⟨?_, fun z v => ?_⟩
  · rw [hH]
    exact wr_cauchyT_contDiff_top hdz hdzc
  · rw [hH, fderiv_cauchyT_apply (hdz.of_le (by simp)) hdzc,
      (i1_hilbertH_eq_cauchyT_dz (wr_fderiv_apply_contDiff_top hω v) (wr_fderiv_apply_hasCompactSupport hc v)).1]
    congr 1
    funext ζ
    have hd : DifferentiableAt ℝ (fderiv ℝ ω) ζ :=
      ((hω.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).differentiable (by simp)) ζ
    have hsymm := (hω.contDiffAt (x := ζ)).isSymmSndFDerivAt (by simp)
    rw [wr_fderiv_dz_apply hd, wr_dz_fderiv_apply hd, hsymm v 1, hsymm v I]

/-- `L^p` bound of the smooth Hilbert transform on `C_c^∞`. -/
theorem wr_hS_eLpNorm_le {p : ℝ} (hp : 1 < p) {φ : ℂ → ℂ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) :
    eLpNorm (hilbertHSmooth φ) (ENNReal.ofReal p) ≤
      ENNReal.ofReal (hilbertNorm p) * eLpNorm φ (ENNReal.ofReal p) := by
  have hm : MemLp φ (ENNReal.ofReal p) := hφ.continuous.memLp_of_hasCompactSupport hc
  rw [← eLpNorm_congr_ae (hilbertH_eq_ae_smooth hφ hc)]
  exact eq11_16_eLpNorm hp hm

/-- `L^p` bound of `c · H φ` for a bounded measurable `c`. -/
theorem wr_mul_hS_eLpNorm_le {p : ℝ} (hp : 1 < p) {c φ : ℂ → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hcm : AEStronglyMeasurable c volume) (hcK : ∀ z, ‖c z‖ ≤ K)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hc : HasCompactSupport φ) :
    eLpNorm (fun z => c z * hilbertHSmooth φ z) (ENNReal.ofReal p) ≤
      ENNReal.ofReal (K * hilbertNorm p) * eLpNorm φ (ENNReal.ofReal p) := by
  have hHc : Continuous (hilbertHSmooth φ) := (wr_hilbertSmooth_fderiv hφ hc).1.continuous
  have h1 : eLpNorm (fun z => c z * hilbertHSmooth φ z) (ENNReal.ofReal p) ≤
      ENNReal.ofReal K * eLpNorm (hilbertHSmooth φ) (ENNReal.ofReal p) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hcm.mul hHc.aestronglyMeasurable) ?_ _
    filter_upwards with z
    show ‖c z * hilbertHSmooth φ z‖ ≤ K * ‖hilbertHSmooth φ z‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hcK z) (norm_nonneg _)
  refine h1.trans ?_
  rw [ENNReal.ofReal_mul hK, mul_assoc]
  exact mul_le_mul_right (wr_hS_eLpNorm_le hp hφ hc) _

/-- Real form of the previous bound. -/
theorem wr_mul_hS_norm_le {p : ℝ} (hp : 1 < p) {c φ : ℂ → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hcm : AEStronglyMeasurable c volume) (hcK : ∀ z, ‖c z‖ ≤ K)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hc : HasCompactSupport φ) :
    (eLpNorm (fun z => c z * hilbertHSmooth φ z) (ENNReal.ofReal p)).toReal ≤
      K * hilbertNorm p * (eLpNorm φ (ENNReal.ofReal p)).toReal := by
  have hm : MemLp φ (ENNReal.ofReal p) := hφ.continuous.memLp_of_hasCompactSupport hc
  have hfin : ENNReal.ofReal (K * hilbertNorm p) * eLpNorm φ (ENNReal.ofReal p) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm.eLpNorm_ne_top
  have h := ENNReal.toReal_mono hfin (wr_mul_hS_eLpNorm_le hp hK hcm hcK hφ hc)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hK (hilbertNorm_nonneg p))] at h

/-- Triangle inequality for the real `L^p` norm. -/
theorem wr_norm_add_le {p : ℝ} (hp : 1 ≤ p) {f g : ℂ → ℂ} (hf : MemLp f (ENNReal.ofReal p))
    (hg : MemLp g (ENNReal.ofReal p)) :
    (eLpNorm (fun z => f z + g z) (ENNReal.ofReal p)).toReal ≤
      (eLpNorm f (ENNReal.ofReal p)).toReal + (eLpNorm g (ENNReal.ofReal p)).toReal := by
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have h : eLpNorm (f + g) (ENNReal.ofReal p) ≤ eLpNorm f (ENNReal.ofReal p) + eLpNorm g (ENNReal.ofReal p) :=
    eLpNorm_add_le h1
  have hfin : eLpNorm f (ENNReal.ofReal p) + eLpNorm g (ENNReal.ofReal p) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩
  have h' := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top] at h'
  exact h'

/-- Geometric bound for a forced linear recursion `b (n+1) ≤ r b n + A ρ^n`, `0 ≤ r < ρ`. -/
theorem wr_geom_bound {b : ℕ → ℝ} {r ρ A : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) (_hA : 0 ≤ A)
    (hrec : ∀ n, b (n + 1) ≤ r * b n + A * ρ ^ n) :
    ∀ n, b n ≤ max (b 0) (A / (ρ - r)) * ρ ^ n := by
  have hρr : 0 < ρ - r := sub_pos.2 hrρ
  have hρ : 0 ≤ ρ := hr.trans hrρ.le
  set C := max (b 0) (A / (ρ - r)) with hC
  have hCA : A ≤ (ρ - r) * C := by
    have : A / (ρ - r) ≤ C := le_max_right _ _
    rw [div_le_iff₀ hρr] at this
    linarith
  intro n
  induction n with
  | zero => simp [hC]
  | succ n ih =>
    calc b (n + 1) ≤ r * b n + A * ρ ^ n := hrec n
      _ ≤ r * (C * ρ ^ n) + A * ρ ^ n := by gcongr
      _ ≤ r * (C * ρ ^ n) + (ρ - r) * C * ρ ^ n := by gcongr
      _ = C * ρ ^ (n + 1) := by ring

/-- **Forced Neumann iteration.** If `x (n+1) = ν · H(x n) + F n` with `|ν| ≤ k`, `‖F n‖_p ≤ A ρ^n` and
`k Λ_p < ρ`, then `‖x n‖_p ≤ C ρ^n`. -/
theorem wr_level {p : ℝ} (hp : 1 < p) {ν : ℂ → ℂ} {k : ℝ} (hk : 0 ≤ k) (hνm : AEStronglyMeasurable ν volume)
    (hνk : ∀ z, ‖ν z‖ ≤ k) {x F : ℕ → ℂ → ℂ} (hx : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (x n))
    (hxc : ∀ n, HasCompactSupport (x n)) (hF : ∀ n, MemLp (F n) (ENNReal.ofReal p))
    (hrec : ∀ n, x (n + 1) = fun z => ν z * hilbertHSmooth (x n) z + F n z)
    {ρ A : ℝ} (hρ : k * hilbertNorm p < ρ) (hA : 0 ≤ A)
    (hFb : ∀ n, (eLpNorm (F n) (ENNReal.ofReal p)).toReal ≤ A * ρ ^ n) :
    ∀ n, (eLpNorm (x n) (ENNReal.ofReal p)).toReal ≤
      max (eLpNorm (x 0) (ENNReal.ofReal p)).toReal (A / (ρ - k * hilbertNorm p)) * ρ ^ n := by
  refine wr_geom_bound (b := fun n => (eLpNorm (x n) (ENNReal.ofReal p)).toReal)
    (mul_nonneg hk (hilbertNorm_nonneg p)) hρ hA (fun n => ?_)
  have hHc : Continuous (hilbertHSmooth (x n)) := (wr_hilbertSmooth_fderiv (hx n) (hxc n)).1.continuous
  have hxm : MemLp (x n) (ENNReal.ofReal p) := (hx n).continuous.memLp_of_hasCompactSupport (hxc n)
  have hm1 : MemLp (fun z => ν z * hilbertHSmooth (x n) z) (ENNReal.ofReal p) := by
    exact lt_of_le_of_lt (wr_mul_hS_eLpNorm_le hp hk hνm hνk (hx n) (hxc n))
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hxm.eLpNorm_lt_top)
  have e1 := wr_norm_add_le hp.le hm1 (hF n)
  have e2 := wr_mul_hS_norm_le hp hk hνm hνk (hx n) (hxc n)
  have e3 := hFb n
  have hb : (eLpNorm (x (n + 1)) (ENNReal.ofReal p)).toReal ≤
      (eLpNorm (fun z => ν z * hilbertHSmooth (x n) z) (ENNReal.ofReal p)).toReal +
        (eLpNorm (F n) (ENNReal.ofReal p)).toReal := by
    rw [hrec n]
    exact e1
  exact hb.trans (by linarith)

/-- `c · H y` is `C_c^∞` when `c` and `y` are. -/
theorem wr_mul_hS_smooth {c y : ℂ → ℂ} (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) (hcc : HasCompactSupport c)
    (hy : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) y) (hyc : HasCompactSupport y) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => c z * hilbertHSmooth y z) ∧
      HasCompactSupport (fun z => c z * hilbertHSmooth y z) :=
  ⟨hc.mul (wr_hilbertSmooth_fderiv hy hyc).1, hcc.mul_right⟩

/-- Leibniz rule for `c · H y`, with `∂` commuting with `H`. -/
theorem wr_D_mul_hS {c y : ℂ → ℂ} (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c)
    (hy : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) y) (hyc : HasCompactSupport y) (v : ℂ) :
    (fun z => fderiv ℝ (fun z => c z * hilbertHSmooth y z) z v) =
      fun z => fderiv ℝ c z v * hilbertHSmooth y z + c z * hilbertHSmooth (fun z => fderiv ℝ y z v) z := by
  have hH := wr_hilbertSmooth_fderiv hy hyc
  funext z
  rw [fderiv_fun_mul (hc.differentiable (by simp) z) (hH.1.differentiable (by simp) z)]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hH.2 z v]
  ring

/-- `∂_v` of a sum of smooth functions. -/
theorem wr_D_add {f g : ℂ → ℂ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (v : ℂ) :
    (fun z => fderiv ℝ (fun z => f z + g z) z v) = fun z => fderiv ℝ f z v + fderiv ℝ g z v := by
  funext z
  rw [fderiv_fun_add (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  rfl

/-- The Neumann terms are `C_c^∞`. -/
theorem wr_iter_smooth {ν : ℂ → ℂ} (hν : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ν) (hνc : HasCompactSupport ν)
    {s : ℕ → ℂ → ℂ} (hs0 : s 0 = ν) (hs : ∀ n, s (n + 1) = fun z => ν z * hilbertHSmooth (s n) z) (n : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (s n) ∧ HasCompactSupport (s n) := by
  induction n with
  | zero =>
    exact (congrArg (fun f => ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f) hs0).mpr ⟨hν, hνc⟩
  | succ n ih =>
    exact (congrArg (fun f => ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f) (hs n)).mpr
      (wr_mul_hS_smooth hν hνc ih.1 ih.2)

/-- `C_c^∞` functions are in `L^p`. -/
theorem wr_memLp {f : ℂ → ℂ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hfc : HasCompactSupport f) (p : ℝ) :
    MemLp f (ENNReal.ofReal p) :=
  hf.continuous.memLp_of_hasCompactSupport hfc

/-- Bound of one forcing term `c · H(y n)`. -/
theorem wr_term_bound {p : ℝ} (hp : 1 < p) {c : ℂ → ℂ} {y : ℕ → ℂ → ℂ} {B C ρ : ℝ} (hB : 0 ≤ B)
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) (hcB : ∀ z, ‖c z‖ ≤ B)
    (hy : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (y n)) (hyc : ∀ n, HasCompactSupport (y n))
    (hyb : ∀ n, (eLpNorm (y n) (ENNReal.ofReal p)).toReal ≤ C * ρ ^ n) (n : ℕ) :
    (eLpNorm (fun z => c z * hilbertHSmooth (y n) z) (ENNReal.ofReal p)).toReal ≤
      B * hilbertNorm p * C * ρ ^ n := by
  have h := wr_mul_hS_norm_le hp hB hc.continuous.aestronglyMeasurable hcB (hy n) (hyc n)
  have hBΛ : 0 ≤ B * hilbertNorm p := mul_nonneg hB (hilbertNorm_nonneg p)
  have h2 : B * hilbertNorm p * (eLpNorm (y n) (ENNReal.ofReal p)).toReal ≤ B * hilbertNorm p * (C * ρ ^ n) :=
    mul_le_mul_of_nonneg_left (hyb n) hBΛ
  have h3 : B * hilbertNorm p * (C * ρ ^ n) = B * hilbertNorm p * C * ρ ^ n := by ring
  exact h.trans (h2.trans h3.le)

/-- Finishing step of a level: from `wr_level` and the initial bound. -/
theorem wr_level_finish {a L A ρ r G E : ℝ} (hL : 0 ≤ L) (_hrρ : r < ρ) (ha : a ≤ L) (hρ : 0 ≤ ρ)
    (hAG : A / (ρ - r) ≤ G * E) (hLE : L ≤ E) (hG : 0 ≤ G) {b : ℝ} (n : ℕ)
    (hb : b ≤ max a (A / (ρ - r)) * ρ ^ n) : b ≤ E * (1 + G) * ρ ^ n := by
  have hE : 0 ≤ E := hL.trans hLE
  have hm : max a (A / (ρ - r)) ≤ E * (1 + G) := by
    apply max_le
    · nlinarith
    · nlinarith
  calc b ≤ max a (A / (ρ - r)) * ρ ^ n := hb
    _ ≤ E * (1 + G) * ρ ^ n := mul_le_mul_of_nonneg_right hm (pow_nonneg hρ n)

/-- Smooth compact support is preserved by directional derivatives. -/
theorem wr_D_sc {f : ℂ → ℂ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f) (v : ℂ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => fderiv ℝ f z v) ∧
      HasCompactSupport (fun z => fderiv ℝ f z v) :=
  ⟨wr_fderiv_apply_contDiff_top hf.1 v, wr_fderiv_apply_hasCompactSupport hf.2 v⟩

/-- Triangle inequality for three `C_c^∞` summands. -/
theorem wr_norm_add3_le {p : ℝ} (hp : 1 ≤ p) {f g h : ℂ → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧ HasCompactSupport g)
    (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h ∧ HasCompactSupport h) :
    (eLpNorm (fun z => f z + (g z + h z)) (ENNReal.ofReal p)).toReal ≤
      (eLpNorm f (ENNReal.ofReal p)).toReal + (eLpNorm g (ENNReal.ofReal p)).toReal +
        (eLpNorm h (ENNReal.ofReal p)).toReal := by
  have hgh : MemLp (fun z => g z + h z) (ENNReal.ofReal p) :=
    wr_memLp (hg.1.add hh.1) (hg.2.add hh.2) p
  have e1 := wr_norm_add_le hp (wr_memLp hf.1 hf.2 p) hgh
  have e2 := wr_norm_add_le hp (wr_memLp hg.1 hg.2 p) (wr_memLp hh.1 hh.2 p)
  linarith

/-- **Level 0**: `‖s n‖_p ≤ L ρ^n`. -/
theorem wr_lv0 {p : ℝ} (hp : 1 < p) {ν : ℂ → ℂ} (hν : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ν)
    (hνc : HasCompactSupport ν) {k : ℝ} (hk : 0 ≤ k) (hνk : ∀ z, ‖ν z‖ ≤ k) {ρ L : ℝ}
    (hρ : k * hilbertNorm p < ρ) (hL : 0 ≤ L) (hνL : (eLpNorm ν (ENNReal.ofReal p)).toReal ≤ L)
    {s : ℕ → ℂ → ℂ} (hs0 : s 0 = ν) (hs : ∀ n, s (n + 1) = fun z => ν z * hilbertHSmooth (s n) z) (n : ℕ) :
    (eLpNorm (s n) (ENNReal.ofReal p)).toReal ≤ L * ρ ^ n := by
  have hsc := wr_iter_smooth hν hνc hs0 hs
  have hrec : ∀ n, s (n + 1) = fun z => ν z * hilbertHSmooth (s n) z + (fun _ : ℂ => (0 : ℂ)) z := by
    intro n
    refine (hs n).trans ?_
    funext z
    simp only [add_zero]
  have h := wr_level hp hk hν.continuous.aestronglyMeasurable hνk (fun n => (hsc n).1) (fun n => (hsc n).2)
    (fun _ => (by simp [MemLp] : MemLp (fun _ : ℂ => (0 : ℂ)) (ENNReal.ofReal p))) hrec hρ le_rfl
    (fun n => by simp) n
  have h0 : (eLpNorm (s 0) (ENNReal.ofReal p)).toReal ≤ L := by rw [hs0]; exact hνL
  have hρ0 : 0 ≤ ρ := (mul_nonneg hk (hilbertNorm_nonneg p)).trans hρ.le
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ0 n))
  exact max_le h0 (by simp [hL])

/-- Constant bookkeeping for the levels. -/
theorem wr_hAG {B Λ E d m Γ : ℝ} (hB : 0 ≤ B) (hΛ : 0 ≤ Λ) (hE : 0 ≤ E) (hd : 0 < d) (hm : m ≤ 7)
    (hΓ : 7 * B * Λ / d ≤ Γ) : m * (B * Λ * E) / d ≤ Γ * E := by
  have hX : 0 ≤ B * Λ * E := mul_nonneg (mul_nonneg hB hΛ) hE
  have h1 : m * (B * Λ * E) / d ≤ 7 * B * Λ / d * E := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hd.le
    nlinarith
  exact h1.trans (mul_le_mul_of_nonneg_right hΓ hE)

/-- Recursion for `∂_v s`. -/
theorem wr_rec1 {ν : ℂ → ℂ} (hν : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ν) (hνc : HasCompactSupport ν)
    {s : ℕ → ℂ → ℂ} (hs0 : s 0 = ν) (hs : ∀ n, s (n + 1) = fun z => ν z * hilbertHSmooth (s n) z)
    (v : ℂ) (n : ℕ) :
    (fun z => fderiv ℝ (s (n + 1)) z v) = fun z => ν z * hilbertHSmooth (fun z => fderiv ℝ (s n) z v) z +
      (fun z => fderiv ℝ ν z v * hilbertHSmooth (s n) z) z := by
  have hsc := wr_iter_smooth hν hνc hs0 hs n
  have e1 := congrArg (fun f : ℂ → ℂ => fun z => fderiv ℝ f z v) (hs n)
  refine e1.trans ((wr_D_mul_hS hν hsc.1 hsc.2 v).trans ?_)
  funext z
  beta_reduce
  ring

/-- Recursion for `∂_u ∂_v s`. -/
theorem wr_rec2 {ν : ℂ → ℂ} (hν : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ν) (hνc : HasCompactSupport ν)
    {s : ℕ → ℂ → ℂ} (hs0 : s 0 = ν) (hs : ∀ n, s (n + 1) = fun z => ν z * hilbertHSmooth (s n) z)
    (u v : ℂ) (n : ℕ) :
    (fun z => fderiv ℝ (fun z => fderiv ℝ (s (n + 1)) z v) z u) = fun z =>
      ν z * hilbertHSmooth (fun z => fderiv ℝ (fun z => fderiv ℝ (s n) z v) z u) z +
      (fun z => fderiv ℝ ν z u * hilbertHSmooth (fun z => fderiv ℝ (s n) z v) z +
        (fderiv ℝ (fun z => fderiv ℝ ν z v) z u * hilbertHSmooth (s n) z +
          fderiv ℝ ν z v * hilbertHSmooth (fun z => fderiv ℝ (s n) z u) z)) z := by
  have hsc := wr_iter_smooth hν hνc hs0 hs n
  have hd := wr_D_sc hsc v
  have hνv := wr_D_sc ⟨hν, hνc⟩ v
  have e1 := congrArg (fun f : ℂ → ℂ => fun z => fderiv ℝ f z u) (wr_rec1 hν hνc hs0 hs v n)
  have hadd := wr_D_add (f := fun z => ν z * hilbertHSmooth (fun z => fderiv ℝ (s n) z v) z)
    (g := fun z => fderiv ℝ ν z v * hilbertHSmooth (s n) z)
    (wr_mul_hS_smooth hν hνc hd.1 hd.2).1 (wr_mul_hS_smooth hνv.1 hνv.2 hsc.1 hsc.2).1 u
  have m1 := wr_D_mul_hS hν hd.1 hd.2 u
  have m2 := wr_D_mul_hS hνv.1 hsc.1 hsc.2 u
  refine e1.trans (hadd.trans ?_)
  funext z
  have m1z := congrFun m1 z
  have m2z := congrFun m2 z
  beta_reduce at m1z m2z ⊢
  rw [m1z, m2z]
  ring

/-- **Level 1**: `‖∂_v s n‖_p ≤ L (1 + Γ) ρ^n`. -/
theorem wr_lv1 {p : ℝ} (hp : 1 < p) {ν : ℂ → ℂ} (hν : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ν)
    (hνc : HasCompactSupport ν) {k : ℝ} (hk : 0 ≤ k) (hνk : ∀ z, ‖ν z‖ ≤ k) {ρ L B Γ : ℝ}
    (hρ : k * hilbertNorm p < ρ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hΓ : 7 * B * hilbertNorm p / (ρ - k * hilbertNorm p) ≤ Γ)
    (hνL : (eLpNorm ν (ENNReal.ofReal p)).toReal ≤ L)
    {s : ℕ → ℂ → ℂ} (hs0 : s 0 = ν) (hs : ∀ n, s (n + 1) = fun z => ν z * hilbertHSmooth (s n) z)
    {v : ℂ} (hDB : ∀ z, ‖fderiv ℝ ν z v‖ ≤ B)
    (hDL : (eLpNorm (fun z => fderiv ℝ ν z v) (ENNReal.ofReal p)).toReal ≤ L) (n : ℕ) :
    (eLpNorm (fun z => fderiv ℝ (s n) z v) (ENNReal.ofReal p)).toReal ≤ L * (1 + Γ) * ρ ^ n := by
  have hsc := wr_iter_smooth hν hνc hs0 hs
  have h0 := wr_lv0 hp hν hνc hk hνk hρ hL hνL hs0 hs
  have hνv := wr_D_sc ⟨hν, hνc⟩ v
  have hΛ := hilbertNorm_nonneg p
  have hr0 : 0 ≤ k * hilbertNorm p := mul_nonneg hk hΛ
  have hd : 0 < ρ - k * hilbertNorm p := sub_pos.2 hρ
  have hFb : ∀ n, (eLpNorm (fun z => fderiv ℝ ν z v * hilbertHSmooth (s n) z) (ENNReal.ofReal p)).toReal ≤
      1 * (B * hilbertNorm p * L) * ρ ^ n := fun n =>
    (wr_term_bound hp hB hνv.1 hDB (fun n => (hsc n).1) (fun n => (hsc n).2) h0 n).trans (le_of_eq (by ring))
  have h := wr_level (x := fun n => fun z => fderiv ℝ (s n) z v)
    (F := fun n => fun z => fderiv ℝ ν z v * hilbertHSmooth (s n) z) hp hk hν.continuous.aestronglyMeasurable
    hνk (fun n => (wr_D_sc (hsc n) v).1) (fun n => (wr_D_sc (hsc n) v).2)
    (fun n => wr_memLp (wr_mul_hS_smooth hνv.1 hνv.2 (hsc n).1 (hsc n).2).1
      (wr_mul_hS_smooth hνv.1 hνv.2 (hsc n).1 (hsc n).2).2 p)
    (wr_rec1 hν hνc hs0 hs v) hρ (by positivity) hFb n
  have ha : (eLpNorm (fun z => fderiv ℝ (s 0) z v) (ENNReal.ofReal p)).toReal ≤ L := by rw [hs0]; exact hDL
  exact wr_level_finish hL hρ ha (hr0.trans hρ.le) (wr_hAG hB hΛ hL hd (by norm_num) hΓ) le_rfl
    ((div_nonneg (by positivity) hd.le).trans hΓ) n h

/-- **Level 2**: `‖∂_u ∂_v s n‖_p ≤ L (1 + Γ)² ρ^n`. -/
theorem wr_lv2 {p : ℝ} (hp : 1 < p) {ν : ℂ → ℂ} (hν : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ν)
    (hνc : HasCompactSupport ν) {k : ℝ} (hk : 0 ≤ k) (hνk : ∀ z, ‖ν z‖ ≤ k) {ρ L B Γ : ℝ}
    (hρ : k * hilbertNorm p < ρ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hΓ : 7 * B * hilbertNorm p / (ρ - k * hilbertNorm p) ≤ Γ)
    (hνL : (eLpNorm ν (ENNReal.ofReal p)).toReal ≤ L)
    {s : ℕ → ℂ → ℂ} (hs0 : s 0 = ν) (hs : ∀ n, s (n + 1) = fun z => ν z * hilbertHSmooth (s n) z)
    {u v : ℂ} (hDBu : ∀ z, ‖fderiv ℝ ν z u‖ ≤ B) (hDBv : ∀ z, ‖fderiv ℝ ν z v‖ ≤ B)
    (hDBuv : ∀ z, ‖fderiv ℝ (fun z => fderiv ℝ ν z v) z u‖ ≤ B)
    (hDLu : (eLpNorm (fun z => fderiv ℝ ν z u) (ENNReal.ofReal p)).toReal ≤ L)
    (hDLv : (eLpNorm (fun z => fderiv ℝ ν z v) (ENNReal.ofReal p)).toReal ≤ L)
    (hDLuv : (eLpNorm (fun z => fderiv ℝ (fun z => fderiv ℝ ν z v) z u) (ENNReal.ofReal p)).toReal ≤ L)
    (n : ℕ) :
    (eLpNorm (fun z => fderiv ℝ (fun z => fderiv ℝ (s n) z v) z u) (ENNReal.ofReal p)).toReal ≤
      L * (1 + Γ) * (1 + Γ) * ρ ^ n := by
  have hsc := wr_iter_smooth hν hνc hs0 hs
  have hΛ := hilbertNorm_nonneg p
  have hr0 : 0 ≤ k * hilbertNorm p := mul_nonneg hk hΛ
  have hd : 0 < ρ - k * hilbertNorm p := sub_pos.2 hρ
  have hG : 0 ≤ Γ := (div_nonneg (by positivity) hd.le).trans hΓ
  have hE1 : L ≤ L * (1 + Γ) := by nlinarith
  have hρ0 : 0 ≤ ρ := hr0.trans hρ.le
  have h0 := wr_lv0 hp hν hνc hk hνk hρ hL hνL hs0 hs
  have h1u := wr_lv1 hp hν hνc hk hνk hρ hL hB hΓ hνL hs0 hs hDBu hDLu
  have h1v := wr_lv1 hp hν hνc hk hνk hρ hL hB hΓ hνL hs0 hs hDBv hDLv
  have hνu := wr_D_sc ⟨hν, hνc⟩ u
  have hνv := wr_D_sc ⟨hν, hνc⟩ v
  have hνuv := wr_D_sc hνv u
  have hdv : ∀ n, _ := fun n => wr_D_sc (hsc n) v
  have hdu : ∀ n, _ := fun n => wr_D_sc (hsc n) u
  have t1 := wr_term_bound hp hB hνu.1 hDBu (fun n => (hdv n).1) (fun n => (hdv n).2) h1v
  have t2 := wr_term_bound hp hB hνuv.1 hDBuv (fun n => (hsc n).1) (fun n => (hsc n).2) h0
  have t3 := wr_term_bound hp hB hνv.1 hDBv (fun n => (hdu n).1) (fun n => (hdu n).2) h1u
  have hFb : ∀ n, (eLpNorm (fun z => fderiv ℝ ν z u * hilbertHSmooth (fun z => fderiv ℝ (s n) z v) z +
      (fderiv ℝ (fun z => fderiv ℝ ν z v) z u * hilbertHSmooth (s n) z +
        fderiv ℝ ν z v * hilbertHSmooth (fun z => fderiv ℝ (s n) z u) z)) (ENNReal.ofReal p)).toReal ≤
      3 * (B * hilbertNorm p * (L * (1 + Γ))) * ρ ^ n := by
    intro n
    have e := wr_norm_add3_le hp.le (wr_mul_hS_smooth hνu.1 hνu.2 (hdv n).1 (hdv n).2)
      (wr_mul_hS_smooth hνuv.1 hνuv.2 (hsc n).1 (hsc n).2) (wr_mul_hS_smooth hνv.1 hνv.2 (hdu n).1 (hdu n).2)
    have a1 := t1 n
    have a2 := t2 n
    have a3 := t3 n
    have hBΛ : 0 ≤ B * hilbertNorm p := mul_nonneg hB hΛ
    have hp0 : 0 ≤ ρ ^ n := pow_nonneg hρ0 n
    have : B * hilbertNorm p * L * ρ ^ n ≤ B * hilbertNorm p * (L * (1 + Γ)) * ρ ^ n := by
      apply mul_le_mul_of_nonneg_right _ hp0
      exact mul_le_mul_of_nonneg_left hE1 hBΛ
    nlinarith
  have hmem : ∀ n, MemLp (fun z => fderiv ℝ ν z u * hilbertHSmooth (fun z => fderiv ℝ (s n) z v) z +
      (fderiv ℝ (fun z => fderiv ℝ ν z v) z u * hilbertHSmooth (s n) z +
        fderiv ℝ ν z v * hilbertHSmooth (fun z => fderiv ℝ (s n) z u) z)) (ENNReal.ofReal p) := by
    intro n
    have a := wr_mul_hS_smooth hνu.1 hνu.2 (hdv n).1 (hdv n).2
    have b := wr_mul_hS_smooth hνuv.1 hνuv.2 (hsc n).1 (hsc n).2
    have c := wr_mul_hS_smooth hνv.1 hνv.2 (hdu n).1 (hdu n).2
    exact wr_memLp (a.1.add (b.1.add c.1)) (a.2.add (b.2.add c.2)) p
  have h := wr_level (x := fun n => fun z => fderiv ℝ (fun z => fderiv ℝ (s n) z v) z u)
    (F := fun n => fun z => fderiv ℝ ν z u * hilbertHSmooth (fun z => fderiv ℝ (s n) z v) z +
      (fderiv ℝ (fun z => fderiv ℝ ν z v) z u * hilbertHSmooth (s n) z +
        fderiv ℝ ν z v * hilbertHSmooth (fun z => fderiv ℝ (s n) z u) z))
    hp hk hν.continuous.aestronglyMeasurable hνk (fun n => (wr_D_sc (hdv n) u).1)
    (fun n => (wr_D_sc (hdv n) u).2) hmem (wr_rec2 hν hνc hs0 hs u v) hρ (by positivity) hFb n
  have ha : (eLpNorm (fun z => fderiv ℝ (fun z => fderiv ℝ (s 0) z v) z u) (ENNReal.ofReal p)).toReal ≤ L := by
    rw [hs0]; exact hDLuv
  exact wr_level_finish hL hρ ha hρ0 (wr_hAG hB hΛ (hL.trans hE1) hd (by norm_num) hΓ) hE1 hG n h

/-- Recursion for `∂_t ∂_u ∂_v s`. -/
theorem wr_rec3 {ν : ℂ → ℂ} (hν : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ν) (hνc : HasCompactSupport ν)
    {s : ℕ → ℂ → ℂ} (hs0 : s 0 = ν) (hs : ∀ n, s (n + 1) = fun z => ν z * hilbertHSmooth (s n) z)
    (t u v : ℂ) (n : ℕ) :
    (fun z => fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ (s (n + 1)) z v) z u) z t) = fun z =>
      ν z * hilbertHSmooth (fun z => fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ (s n) z v) z u) z t) z +
      (fun z => fderiv ℝ ν z t * hilbertHSmooth (fun z => fderiv ℝ (fun z => fderiv ℝ (s n) z v) z u) z +
        ((fderiv ℝ (fun z => fderiv ℝ ν z u) z t * hilbertHSmooth (fun z => fderiv ℝ (s n) z v) z +
            fderiv ℝ ν z u * hilbertHSmooth (fun z => fderiv ℝ (fun z => fderiv ℝ (s n) z v) z t) z) +
          ((fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ ν z v) z u) z t * hilbertHSmooth (s n) z +
              fderiv ℝ (fun z => fderiv ℝ ν z v) z u * hilbertHSmooth (fun z => fderiv ℝ (s n) z t) z) +
            (fderiv ℝ (fun z => fderiv ℝ ν z v) z t * hilbertHSmooth (fun z => fderiv ℝ (s n) z u) z +
              fderiv ℝ ν z v * hilbertHSmooth (fun z => fderiv ℝ (fun z => fderiv ℝ (s n) z u) z t) z)))) z := by
  have hsc := wr_iter_smooth hν hνc hs0 hs n
  have hdv := wr_D_sc hsc v
  have hdu := wr_D_sc hsc u
  have he := wr_D_sc hdv u
  have hνu := wr_D_sc ⟨hν, hνc⟩ u
  have hνv := wr_D_sc ⟨hν, hνc⟩ v
  have hνuv := wr_D_sc hνv u
  have T1 := wr_mul_hS_smooth hνu.1 hνu.2 hdv.1 hdv.2
  have T2 := wr_mul_hS_smooth hνuv.1 hνuv.2 hsc.1 hsc.2
  have T3 := wr_mul_hS_smooth hνv.1 hνv.2 hdu.1 hdu.2
  have e1 := congrArg (fun f : ℂ → ℂ => fun z => fderiv ℝ f z t) (wr_rec2 hν hνc hs0 hs u v n)
  have hadd := wr_D_add (f := fun z => ν z * hilbertHSmooth (fun z => fderiv ℝ (fun z => fderiv ℝ (s n) z v) z u) z)
    (g := fun z => fderiv ℝ ν z u * hilbertHSmooth (fun z => fderiv ℝ (s n) z v) z +
        (fderiv ℝ (fun z => fderiv ℝ ν z v) z u * hilbertHSmooth (s n) z +
          fderiv ℝ ν z v * hilbertHSmooth (fun z => fderiv ℝ (s n) z u) z))
    (wr_mul_hS_smooth hν hνc he.1 he.2).1 (T1.1.add (T2.1.add T3.1)) t
  have hadd2 := wr_D_add (f := fun z => fderiv ℝ ν z u * hilbertHSmooth (fun z => fderiv ℝ (s n) z v) z)
    (g := fun z => fderiv ℝ (fun z => fderiv ℝ ν z v) z u * hilbertHSmooth (s n) z +
          fderiv ℝ ν z v * hilbertHSmooth (fun z => fderiv ℝ (s n) z u) z) T1.1 (T2.1.add T3.1) t
  have hadd3 := wr_D_add (f := fun z => fderiv ℝ (fun z => fderiv ℝ ν z v) z u * hilbertHSmooth (s n) z)
    (g := fun z => fderiv ℝ ν z v * hilbertHSmooth (fun z => fderiv ℝ (s n) z u) z) T2.1 T3.1 t
  have m1 := wr_D_mul_hS hν he.1 he.2 t
  have m2 := wr_D_mul_hS hνu.1 hdv.1 hdv.2 t
  have m3 := wr_D_mul_hS hνuv.1 hsc.1 hsc.2 t
  have m4 := wr_D_mul_hS hνv.1 hdu.1 hdu.2 t
  refine e1.trans (hadd.trans ?_)
  funext z
  have a2 := congrFun hadd2 z
  have a3 := congrFun hadd3 z
  have b1 := congrFun m1 z
  have b2 := congrFun m2 z
  have b3 := congrFun m3 z
  have b4 := congrFun m4 z
  beta_reduce at a2 a3 b1 b2 b3 b4 ⊢
  rw [a2, a3, b1, b2, b3, b4]
  ring

/-- Triangle inequality for `C_c^∞` summands. -/
theorem wr_norm_add_sc {p : ℝ} (hp : 1 ≤ p) {f g : ℂ → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧ HasCompactSupport g) :
    (eLpNorm (fun z => f z + g z) (ENNReal.ofReal p)).toReal ≤
      (eLpNorm f (ENNReal.ofReal p)).toReal + (eLpNorm g (ENNReal.ofReal p)).toReal :=
  wr_norm_add_le hp (wr_memLp hf.1 hf.2 p) (wr_memLp hg.1 hg.2 p)

/-- Sum of `C_c^∞` functions. -/
theorem wr_sc_add {f g : ℂ → ℂ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧ HasCompactSupport g) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => f z + g z) ∧ HasCompactSupport (fun z => f z + g z) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

/-- **Level 3**: `‖∂_t ∂_u ∂_v s n‖_p ≤ L (1 + Γ)³ ρ^n`. -/
theorem wr_lv3 {p : ℝ} (hp : 1 < p) {ν : ℂ → ℂ} (hν : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ν)
    (hνc : HasCompactSupport ν) {k : ℝ} (hk : 0 ≤ k) (hνk : ∀ z, ‖ν z‖ ≤ k) {ρ L B Γ : ℝ}
    (hρ : k * hilbertNorm p < ρ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hΓ : 7 * B * hilbertNorm p / (ρ - k * hilbertNorm p) ≤ Γ)
    (hνL : (eLpNorm ν (ENNReal.ofReal p)).toReal ≤ L)
    {s : ℕ → ℂ → ℂ} (hs0 : s 0 = ν) (hs : ∀ n, s (n + 1) = fun z => ν z * hilbertHSmooth (s n) z)
    {t u v : ℂ} (hBt : ∀ z, ‖fderiv ℝ ν z t‖ ≤ B) (hBu : ∀ z, ‖fderiv ℝ ν z u‖ ≤ B)
    (hBv : ∀ z, ‖fderiv ℝ ν z v‖ ≤ B)
    (hBtu : ∀ z, ‖fderiv ℝ (fun z => fderiv ℝ ν z u) z t‖ ≤ B)
    (hBtv : ∀ z, ‖fderiv ℝ (fun z => fderiv ℝ ν z v) z t‖ ≤ B)
    (hBuv : ∀ z, ‖fderiv ℝ (fun z => fderiv ℝ ν z v) z u‖ ≤ B)
    (hBtuv : ∀ z, ‖fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ ν z v) z u) z t‖ ≤ B)
    (hLt : (eLpNorm (fun z => fderiv ℝ ν z t) (ENNReal.ofReal p)).toReal ≤ L)
    (hLu : (eLpNorm (fun z => fderiv ℝ ν z u) (ENNReal.ofReal p)).toReal ≤ L)
    (hLv : (eLpNorm (fun z => fderiv ℝ ν z v) (ENNReal.ofReal p)).toReal ≤ L)
    (hLtu : (eLpNorm (fun z => fderiv ℝ (fun z => fderiv ℝ ν z u) z t) (ENNReal.ofReal p)).toReal ≤ L)
    (hLtv : (eLpNorm (fun z => fderiv ℝ (fun z => fderiv ℝ ν z v) z t) (ENNReal.ofReal p)).toReal ≤ L)
    (hLuv : (eLpNorm (fun z => fderiv ℝ (fun z => fderiv ℝ ν z v) z u) (ENNReal.ofReal p)).toReal ≤ L)
    (hLtuv : (eLpNorm (fun z => fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ ν z v) z u) z t)
      (ENNReal.ofReal p)).toReal ≤ L) (n : ℕ) :
    (eLpNorm (fun z => fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ (s n) z v) z u) z t)
      (ENNReal.ofReal p)).toReal ≤ L * (1 + Γ) * (1 + Γ) * (1 + Γ) * ρ ^ n := by
  have hsc := wr_iter_smooth hν hνc hs0 hs
  have hΛ := hilbertNorm_nonneg p
  have hr0 : 0 ≤ k * hilbertNorm p := mul_nonneg hk hΛ
  have hd : 0 < ρ - k * hilbertNorm p := sub_pos.2 hρ
  have hG : 0 ≤ Γ := (div_nonneg (by positivity) hd.le).trans hΓ
  have hρ0 : 0 ≤ ρ := hr0.trans hρ.le
  have hE1 : L ≤ L * (1 + Γ) := by nlinarith
  have hE2 : L * (1 + Γ) ≤ L * (1 + Γ) * (1 + Γ) := by nlinarith
  have h0 := wr_lv0 hp hν hνc hk hνk hρ hL hνL hs0 hs
  have h1t := wr_lv1 hp hν hνc hk hνk hρ hL hB hΓ hνL hs0 hs hBt hLt
  have h1u := wr_lv1 hp hν hνc hk hνk hρ hL hB hΓ hνL hs0 hs hBu hLu
  have h1v := wr_lv1 hp hν hνc hk hνk hρ hL hB hΓ hνL hs0 hs hBv hLv
  have h2uv := wr_lv2 hp hν hνc hk hνk hρ hL hB hΓ hνL hs0 hs hBu hBv hBuv hLu hLv hLuv
  have h2tv := wr_lv2 hp hν hνc hk hνk hρ hL hB hΓ hνL hs0 hs hBt hBv hBtv hLt hLv hLtv
  have h2tu := wr_lv2 hp hν hνc hk hνk hρ hL hB hΓ hνL hs0 hs hBt hBu hBtu hLt hLu hLtu
  have hνt := wr_D_sc ⟨hν, hνc⟩ t
  have hνu := wr_D_sc ⟨hν, hνc⟩ u
  have hνv := wr_D_sc ⟨hν, hνc⟩ v
  have hνtu := wr_D_sc hνu t
  have hνtv := wr_D_sc hνv t
  have hνuv := wr_D_sc hνv u
  have hνtuv := wr_D_sc hνuv t
  have hdt : ∀ n, _ := fun n => wr_D_sc (hsc n) t
  have hdu : ∀ n, _ := fun n => wr_D_sc (hsc n) u
  have hdv : ∀ n, _ := fun n => wr_D_sc (hsc n) v
  have he : ∀ n, _ := fun n => wr_D_sc (hdv n) u
  have hetv : ∀ n, _ := fun n => wr_D_sc (hdv n) t
  have hetu : ∀ n, _ := fun n => wr_D_sc (hdu n) t
  have ta := wr_term_bound hp hB hνt.1 hBt (fun n => (he n).1) (fun n => (he n).2) h2uv
  have tb := wr_term_bound hp hB hνtu.1 hBtu (fun n => (hdv n).1) (fun n => (hdv n).2) h1v
  have tc := wr_term_bound hp hB hνu.1 hBu (fun n => (hetv n).1) (fun n => (hetv n).2) h2tv
  have td := wr_term_bound hp hB hνtuv.1 hBtuv (fun n => (hsc n).1) (fun n => (hsc n).2) h0
  have te := wr_term_bound hp hB hνuv.1 hBuv (fun n => (hdt n).1) (fun n => (hdt n).2) h1t
  have tf := wr_term_bound hp hB hνtv.1 hBtv (fun n => (hdu n).1) (fun n => (hdu n).2) h1u
  have tg := wr_term_bound hp hB hνv.1 hBv (fun n => (hetu n).1) (fun n => (hetu n).2) h2tu
  have Sa : ∀ n, _ := fun n => wr_mul_hS_smooth hνt.1 hνt.2 (he n).1 (he n).2
  have Sb : ∀ n, _ := fun n => wr_mul_hS_smooth hνtu.1 hνtu.2 (hdv n).1 (hdv n).2
  have Sc : ∀ n, _ := fun n => wr_mul_hS_smooth hνu.1 hνu.2 (hetv n).1 (hetv n).2
  have Sd : ∀ n, _ := fun n => wr_mul_hS_smooth hνtuv.1 hνtuv.2 (hsc n).1 (hsc n).2
  have Se : ∀ n, _ := fun n => wr_mul_hS_smooth hνuv.1 hνuv.2 (hdt n).1 (hdt n).2
  have Sf : ∀ n, _ := fun n => wr_mul_hS_smooth hνtv.1 hνtv.2 (hdu n).1 (hdu n).2
  have Sg : ∀ n, _ := fun n => wr_mul_hS_smooth hνv.1 hνv.2 (hetu n).1 (hetu n).2
  have Sall : ∀ n, _ := fun n =>
    wr_sc_add (Sa n) (wr_sc_add (wr_sc_add (Sb n) (Sc n)) (wr_sc_add (wr_sc_add (Sd n) (Se n))
      (wr_sc_add (Sf n) (Sg n))))
  have hFb : ∀ n, (eLpNorm (fun z => fderiv ℝ ν z t *
        hilbertHSmooth (fun z => fderiv ℝ (fun z => fderiv ℝ (s n) z v) z u) z +
      ((fderiv ℝ (fun z => fderiv ℝ ν z u) z t * hilbertHSmooth (fun z => fderiv ℝ (s n) z v) z +
          fderiv ℝ ν z u * hilbertHSmooth (fun z => fderiv ℝ (fun z => fderiv ℝ (s n) z v) z t) z) +
        ((fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ ν z v) z u) z t * hilbertHSmooth (s n) z +
            fderiv ℝ (fun z => fderiv ℝ ν z v) z u * hilbertHSmooth (fun z => fderiv ℝ (s n) z t) z) +
          (fderiv ℝ (fun z => fderiv ℝ ν z v) z t * hilbertHSmooth (fun z => fderiv ℝ (s n) z u) z +
            fderiv ℝ ν z v * hilbertHSmooth (fun z => fderiv ℝ (fun z => fderiv ℝ (s n) z u) z t) z))))
        (ENNReal.ofReal p)).toReal ≤
      7 * (B * hilbertNorm p * (L * (1 + Γ) * (1 + Γ))) * ρ ^ n := by
    intro n
    have q1 := wr_norm_add_sc hp.le (Sa n)
      (wr_sc_add (wr_sc_add (Sb n) (Sc n)) (wr_sc_add (wr_sc_add (Sd n) (Se n)) (wr_sc_add (Sf n) (Sg n))))
    have q2 := wr_norm_add_sc hp.le (wr_sc_add (Sb n) (Sc n))
      (wr_sc_add (wr_sc_add (Sd n) (Se n)) (wr_sc_add (Sf n) (Sg n)))
    have q3 := wr_norm_add_sc hp.le (Sb n) (Sc n)
    have q4 := wr_norm_add_sc hp.le (wr_sc_add (Sd n) (Se n)) (wr_sc_add (Sf n) (Sg n))
    have q5 := wr_norm_add_sc hp.le (Sd n) (Se n)
    have q6 := wr_norm_add_sc hp.le (Sf n) (Sg n)
    have a1 := ta n
    have a2 := tb n
    have a3 := tc n
    have a4 := td n
    have a5 := te n
    have a6 := tf n
    have a7 := tg n
    have hBΛ : 0 ≤ B * hilbertNorm p := mul_nonneg hB hΛ
    have hp0 : 0 ≤ ρ ^ n := pow_nonneg hρ0 n
    have x1 : B * hilbertNorm p * (L * (1 + Γ)) * ρ ^ n ≤
        B * hilbertNorm p * (L * (1 + Γ) * (1 + Γ)) * ρ ^ n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE2 hBΛ) hp0
    have x0 : B * hilbertNorm p * L * ρ ^ n ≤ B * hilbertNorm p * (L * (1 + Γ) * (1 + Γ)) * ρ ^ n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hE1.trans hE2) hBΛ) hp0
    linarith
  have h := wr_level (x := fun n => fun z => fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ (s n) z v) z u) z t)
    (F := fun n => fun z => fderiv ℝ ν z t *
        hilbertHSmooth (fun z => fderiv ℝ (fun z => fderiv ℝ (s n) z v) z u) z +
      ((fderiv ℝ (fun z => fderiv ℝ ν z u) z t * hilbertHSmooth (fun z => fderiv ℝ (s n) z v) z +
          fderiv ℝ ν z u * hilbertHSmooth (fun z => fderiv ℝ (fun z => fderiv ℝ (s n) z v) z t) z) +
        ((fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ ν z v) z u) z t * hilbertHSmooth (s n) z +
            fderiv ℝ (fun z => fderiv ℝ ν z v) z u * hilbertHSmooth (fun z => fderiv ℝ (s n) z t) z) +
          (fderiv ℝ (fun z => fderiv ℝ ν z v) z t * hilbertHSmooth (fun z => fderiv ℝ (s n) z u) z +
            fderiv ℝ ν z v * hilbertHSmooth (fun z => fderiv ℝ (fun z => fderiv ℝ (s n) z u) z t) z))))
    hp hk hν.continuous.aestronglyMeasurable hνk (fun n => (wr_D_sc (he n) t).1)
    (fun n => (wr_D_sc (he n) t).2) (fun n => wr_memLp (Sall n).1 (Sall n).2 p)
    (wr_rec3 hν hνc hs0 hs t u v) hρ (by positivity) hFb n
  have ha : (eLpNorm (fun z => fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ (s 0) z v) z u) z t)
      (ENNReal.ofReal p)).toReal ≤ L := by
    rw [hs0]; exact hLtuv
  exact wr_level_finish hL hρ ha hρ0 (wr_hAG hB hΛ (hL.trans (hE1.trans hE2)) hd le_rfl hΓ)
    (hE1.trans hE2) hG n h

/-- Unit-direction bounds on the derivatives of order `≤ 3` of a smooth function bound its iterated derivatives. -/
theorem wr_iter_bound {f : ℂ → ℂ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) {M : ℝ}
    (h0 : ∀ z, ‖f z‖ ≤ M) (h1 : ∀ z a, ‖a‖ ≤ 1 → ‖fderiv ℝ f z a‖ ≤ M)
    (h2 : ∀ z a b, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖fderiv ℝ (fun y => fderiv ℝ f y b) z a‖ ≤ M)
    (h3 : ∀ z a b c, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖c‖ ≤ 1 →
      ‖fderiv ℝ (fun y => fderiv ℝ (fun w => fderiv ℝ f w c) y b) z a‖ ≤ M) :
    ∀ k ≤ 3, ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (h0 0)
  let i1 : NormedAddCommGroup (ℂ →L[ℝ] ℂ) := inferInstance
  let i2 : NormedSpace ℝ (ℂ →L[ℝ] ℂ) := inferInstance
  let i3 : NormedAddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℂ) := inferInstance
  let i4 : NormedSpace ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℂ) := inferInstance
  let i5 : NormedAddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℂ →L[ℝ] ℂ) := inferInstance
  have hd1 := contDiff_infty_iff_fderiv.mp hf
  have hd2 := contDiff_infty_iff_fderiv.mp hd1.2
  have hd3 := contDiff_infty_iff_fderiv.mp hd2.2
  have e2 : ∀ z a b, fderiv ℝ (fun y => fderiv ℝ f y b) z a = fderiv ℝ (fderiv ℝ f) z a b := by
    intro z a b
    rw [(wr_hasFDerivAt_fderiv_apply (hd2.1 z) b).fderiv]
    rfl
  have e3 : ∀ z a b c, fderiv ℝ (fun y => fderiv ℝ (fun w => fderiv ℝ f w c) y b) z a =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z a b c := by
    intro z a b c
    have hfun : (fun y => fderiv ℝ (fun w => fderiv ℝ f w c) y b) = fun y => fderiv ℝ (fderiv ℝ f) y b c := by
      funext y
      exact e2 y b c
    rw [hfun]
    let L : (ℂ →L[ℝ] ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
      (ContinuousLinearMap.apply ℝ ℂ c).comp (ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℂ) b)
    have hL0 := L.hasFDerivAt.comp z (hd3.1 z).hasFDerivAt
    have hL : HasFDerivAt (fun y => fderiv ℝ (fderiv ℝ f) y b c)
        (L.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z)) z := hL0
    rw [hL.fderiv]
    rfl
  have n1 : ∀ z, ‖fderiv ℝ f z‖ ≤ M := fun z =>
    ContinuousLinearMap.opNorm_le_of_unit_norm hM fun a ha => h1 z a ha.le
  have n2 : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M := fun z =>
    ContinuousLinearMap.opNorm_le_of_unit_norm hM fun a ha =>
      ContinuousLinearMap.opNorm_le_of_unit_norm hM fun b hb => by
        rw [← e2]
        exact h2 z a b ha.le hb.le
  have n3 : ∀ z, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ ≤ M := fun z =>
    ContinuousLinearMap.opNorm_le_of_unit_norm hM fun a ha =>
      ContinuousLinearMap.opNorm_le_of_unit_norm hM fun b hb =>
        ContinuousLinearMap.opNorm_le_of_unit_norm hM fun c hc => by
          rw [← e3]
          exact h3 z a b c ha.le hb.le hc.le
  intro k hk z
  interval_cases k
  · rw [norm_iteratedFDeriv_zero]
    exact h0 z
  · calc ‖iteratedFDeriv ℝ 1 f z‖ = ‖iteratedFDeriv ℝ 0 (fderiv ℝ f) z‖ := by
          rw [norm_iteratedFDeriv_fderiv]
      _ = ‖fderiv ℝ f z‖ := norm_iteratedFDeriv_zero
      _ ≤ M := n1 z
  · calc ‖iteratedFDeriv ℝ 2 f z‖ = ‖iteratedFDeriv ℝ 0 (fderiv ℝ (fderiv ℝ f)) z‖ := by
          rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
      _ = ‖fderiv ℝ (fderiv ℝ f) z‖ := norm_iteratedFDeriv_zero
      _ ≤ M := n2 z
  · calc ‖iteratedFDeriv ℝ 3 f z‖ = ‖iteratedFDeriv ℝ 0 (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) z‖ := by
          rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
      _ = ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ := norm_iteratedFDeriv_zero
      _ ≤ M := n3 z

end TakhtajanTeo
