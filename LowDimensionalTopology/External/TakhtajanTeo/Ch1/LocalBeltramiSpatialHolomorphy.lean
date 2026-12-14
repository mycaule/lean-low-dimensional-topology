/-
Adapted from the complete mixed-derivative and spatial-holomorphy proofs in
TakhtajanTeo/Ch1/WRegFoundation.lean, L613.lean and S7Cor79.lean,
xiaodaonaoyangyang-prog/takhtajan_teo_wp, commit
8f343944cb72613d5e5b76e23e6717ee06079637 (Apache-2.0).
The original [W1], [W2], [W4] owner markers are retained. The source credits
L613 to 下属5 and S7Cor79 to 下属1. All selected original declaration names
and complete proofs are preserved; the module boundary is adapted.
The finite specialization below adapts the off-real branch argument of
s7g_c79_sig and uses the accepted literal finite coefficient and its bounds.
-/
module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.LocalBeltramiFactorization
public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.EichlerWirtinger
public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.FiniteHarmonicComplexCoefficient

/-! # Parameter holomorphy of the actual spatial derivative -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Complex Set MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal ComplexConjugate Classical Real BigOperators

namespace TakhtajanTeo
open LiZhongQC

/-- (B2) `[W4]` Two-variable Cauchy formula on a closed bidisc, from **separate** holomorphy and joint
continuity (no Osgood or Hartogs needed). -/
theorem wr_cauchy_bidisc {f : ℂ × ℂ → ℂ} {c : ℂ × ℂ} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hcont : ContinuousOn f (closedBall c.1 R₁ ×ˢ closedBall c.2 R₂))
    (h₁ : ∀ b ∈ closedBall c.2 R₂, DifferentiableOn ℂ (fun a => f (a, b)) (ball c.1 R₁))
    (h₂ : ∀ a ∈ closedBall c.1 R₁, DifferentiableOn ℂ (fun b => f (a, b)) (ball c.2 R₂))
    {p : ℂ × ℂ} (hp : p ∈ ball c.1 R₁ ×ˢ ball c.2 R₂) :
    f p = ((2 * π * I)⁻¹) ^ 2 * ∮ a in C(c.1, R₁), ∮ b in C(c.2, R₂), f (a, b) / ((a - p.1) * (b - p.2)) := by
  have _hR₂ := hR₂
  obtain ⟨hp1, hp2⟩ := hp
  -- the inner (second-variable) Cauchy formula, for every `a` in the closed disc
  have hin : ∀ a ∈ closedBall c.1 R₁,
      f (a, p.2) = (2 * π * I)⁻¹ * ∮ b in C(c.2, R₂), (b - p.2)⁻¹ * f (a, b) := by
    intro a ha
    have hc : ContinuousOn (fun b => f (a, b)) (closedBall c.2 R₂) :=
      hcont.comp (Continuous.continuousOn (by fun_prop)) fun b hb => ⟨ha, hb⟩
    have hd : ∀ x ∈ ball c.2 R₂ \ (∅ : Set ℂ), DifferentiableAt ℂ (fun b => f (a, b)) x :=
      fun x hx => (h₂ a ha x hx.1).differentiableAt (isOpen_ball.mem_nhds hx.1)
    have h := two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      Set.countable_empty hp2 hc hd
    simpa only [smul_eq_mul] using h.symm
  -- the outer (first-variable) Cauchy formula at `b = p.2`
  have hout : f p = (2 * π * I)⁻¹ * ∮ a in C(c.1, R₁), (a - p.1)⁻¹ * f (a, p.2) := by
    have hb : p.2 ∈ closedBall c.2 R₂ := ball_subset_closedBall hp2
    have hc : ContinuousOn (fun a => f (a, p.2)) (closedBall c.1 R₁) :=
      hcont.comp (Continuous.continuousOn (by fun_prop)) fun a ha => ⟨ha, hb⟩
    have hd : ∀ x ∈ ball c.1 R₁ \ (∅ : Set ℂ), DifferentiableAt ℂ (fun a => f (a, p.2)) x :=
      fun x hx => (h₁ p.2 hb x hx.1).differentiableAt (isOpen_ball.mem_nhds hx.1)
    have h := two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      Set.countable_empty hp1 hc hd
    calc f p = f (p.1, p.2) := rfl
      _ = _ := by simpa only [smul_eq_mul] using h.symm
  rw [hout]
  have hcongr : EqOn (fun a => (a - p.1)⁻¹ * f (a, p.2))
      (fun a => (2 * π * I)⁻¹ * ∮ b in C(c.2, R₂), f (a, b) / ((a - p.1) * (b - p.2))) (sphere c.1 R₁) := by
    intro a ha
    simp only
    rw [hin a (sphere_subset_closedBall ha)]
    have e : (∮ b in C(c.2, R₂), f (a, b) / ((a - p.1) * (b - p.2))) =
        (a - p.1)⁻¹ * ∮ b in C(c.2, R₂), (b - p.2)⁻¹ * f (a, b) := by
      rw [← smul_eq_mul ((a - p.1)⁻¹), ← circleIntegral.integral_smul]
      congr 1
      funext b
      rw [smul_eq_mul, div_eq_mul_inv, mul_inv]
      ring
    rw [e]
    ring
  rw [circleIntegral.integral_congr hR₁.le hcongr]
  have h3 := circleIntegral.integral_smul ((2 * π * I)⁻¹)
    (fun a => ∮ b in C(c.2, R₂), f (a, b) / ((a - p.1) * (b - p.2))) c.1 R₁
  simp only [smul_eq_mul] at h3
  rw [h3]
  ring

/-- Continuity of the `0`-th iterated derivative is continuity of the map. -/
theorem wr_d2a_zero {X E F : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set X} {U : Set E} {a : X → E → F}
    (h : ContinuousOn (fun p : X × E => iteratedFDeriv ℝ 0 (a p.1) p.2) (S ×ˢ U)) :
    ContinuousOn (fun p : X × E => a p.1 p.2) (S ×ˢ U) := by
  refine ((continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn h).congr fun p _ => ?_
  show a p.1 p.2 = continuousMultilinearCurryFin0 ℝ E F (iteratedFDeriv ℝ 0 (a p.1) p.2)
  rw [iteratedFDeriv_zero_eq_comp]
  simp

/-- From the iterated derivatives of `a x` to those of `L ∘ D(a x)`, jointly continuous in the parameter. -/
theorem wr_d2a_der {X E F H : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H] {S : Set X} {U : Set E}
    (hU : IsOpen U) {a : X → E → F} {n : ℕ} (ha : ∀ x ∈ S, ContDiffOn ℝ (n + 1 : ℕ) (a x) U)
    (hac : ∀ i ≤ n + 1, ContinuousOn (fun p : X × E => iteratedFDeriv ℝ i (a p.1) p.2) (S ×ˢ U))
    (L : (E →L[ℝ] F) →L[ℝ] H) :
    (∀ x ∈ S, ContDiffOn ℝ n (fun y => L (fderiv ℝ (a x) y)) U) ∧
      ∀ i ≤ n, ContinuousOn (fun p : X × E => iteratedFDeriv ℝ i (fun y => L (fderiv ℝ (a p.1) y)) p.2)
        (S ×ˢ U) := by
  have hd : ∀ x ∈ S, ContDiffOn ℝ n (fderiv ℝ (a x)) U := fun x hx =>
    (ha x hx).fderiv_of_isOpen hU (by push_cast; exact le_rfl)
  refine ⟨fun x hx => L.contDiff.comp_contDiffOn (hd x hx), fun i hi => ?_⟩
  have hc := hac (i + 1) (by omega)
  have hE := ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin i => E) _ H L).continuous.comp
    (continuousMultilinearCurryRightEquiv' ℝ i E F).continuous).comp_continuousOn hc
  refine hE.congr fun p hp => ?_
  have hat : ContDiffAt ℝ n (fderiv ℝ (a p.1)) p.2 := (hd p.1 hp.1).contDiffAt (hU.mem_nhds hp.2)
  show iteratedFDeriv ℝ i (L ∘ fderiv ℝ (a p.1)) p.2 =
    L.compContinuousMultilinearMap ((continuousMultilinearCurryRightEquiv' ℝ i E F)
      (iteratedFDeriv ℝ (i + 1) (a p.1) p.2))
  rw [L.iteratedFDeriv_comp_left hat (by exact_mod_cast hi), iteratedFDeriv_succ_eq_comp_right,
    Function.comp_apply]
  exact congrArg _ ((continuousMultilinearCurryRightEquiv' ℝ i E F).apply_symm_apply _).symm

/-- **Separate variables.** If the iterated derivatives of `a x` and `b x` are jointly continuous in the parameter,
so are those of `y ↦ B (a x y.1) (b x y.2)`. -/
theorem wr_d2a_sep {X : Type} [TopologicalSpace X] {S : Set X} {E₁ E₂ : Type} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {U₁ : Set E₁} {U₂ : Set E₂} (hU₁ : IsOpen U₁)
    (hU₂ : IsOpen U₂) (n : ℕ) :
    ∀ {F₁ F₂ G : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
      [NormedAddCommGroup G] [NormedSpace ℝ G] (B : F₁ →L[ℝ] F₂ →L[ℝ] G) {a : X → E₁ → F₁} {b : X → E₂ → F₂},
      (∀ x ∈ S, ContDiffOn ℝ n (a x) U₁) → (∀ x ∈ S, ContDiffOn ℝ n (b x) U₂) →
      (∀ i ≤ n, ContinuousOn (fun p : X × E₁ => iteratedFDeriv ℝ i (a p.1) p.2) (S ×ˢ U₁)) →
      (∀ i ≤ n, ContinuousOn (fun p : X × E₂ => iteratedFDeriv ℝ i (b p.1) p.2) (S ×ˢ U₂)) →
      ContinuousOn (fun p : X × (E₁ × E₂) => iteratedFDeriv ℝ n (fun y : E₁ × E₂ => B (a p.1 y.1) (b p.1 y.2)) p.2)
        (S ×ˢ (U₁ ×ˢ U₂)) := by
  induction n with
  | zero =>
    intro F₁ F₂ G _ _ _ _ _ _ B a b _ _ hac hbc
    have h1 := wr_d2a_zero (hac 0 le_rfl)
    have h2 := wr_d2a_zero (hbc 0 le_rfl)
    have h1' : ContinuousOn (fun p : X × (E₁ × E₂) => a p.1 p.2.1) (S ×ˢ (U₁ ×ˢ U₂)) :=
      h1.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
        fun p hp => ⟨hp.1, hp.2.1⟩
    have h2' : ContinuousOn (fun p : X × (E₁ × E₂) => b p.1 p.2.2) (S ×ˢ (U₁ ×ˢ U₂)) :=
      h2.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
        fun p hp => ⟨hp.1, hp.2.2⟩
    have hB : ContinuousOn (fun p : X × (E₁ × E₂) => B (a p.1 p.2.1) (b p.1 p.2.2)) (S ×ˢ (U₁ ×ˢ U₂)) :=
      (B.continuous₂.comp_continuousOn (h1'.prodMk h2'))
    exact ((continuousMultilinearCurryFin0 ℝ (E₁ × E₂) G).symm.continuous.comp_continuousOn hB).congr
      fun p _ => rfl
  | succ n ih =>
    intro F₁ F₂ G _ _ _ _ _ _ B a b ha hb hac hbc
    set L₁ : (E₁ →L[ℝ] F₁) →L[ℝ] (E₁ × E₂ →L[ℝ] F₁) :=
      (ContinuousLinearMap.compL ℝ (E₁ × E₂) E₁ F₁).flip (ContinuousLinearMap.fst ℝ E₁ E₂) with hL₁
    set L₂ : (E₂ →L[ℝ] F₂) →L[ℝ] (E₁ × E₂ →L[ℝ] F₂) :=
      (ContinuousLinearMap.compL ℝ (E₁ × E₂) E₂ F₂).flip (ContinuousLinearMap.snd ℝ E₁ E₂) with hL₂
    obtain ⟨ha', hac'⟩ := wr_d2a_der hU₁ ha hac L₁
    obtain ⟨hb', hbc'⟩ := wr_d2a_der hU₂ hb hbc L₂
    have han : ∀ x ∈ S, ContDiffOn ℝ n (a x) U₁ := fun x hx => (ha x hx).of_le (by exact_mod_cast Nat.le_succ n)
    have hbn : ∀ x ∈ S, ContDiffOn ℝ n (b x) U₂ := fun x hx => (hb x hx).of_le (by exact_mod_cast Nat.le_succ n)
    have hacn : ∀ i ≤ n, ContinuousOn (fun p : X × E₁ => iteratedFDeriv ℝ i (a p.1) p.2) (S ×ˢ U₁) :=
      fun i hi => hac i (by omega)
    have hbcn : ∀ i ≤ n, ContinuousOn (fun p : X × E₂ => iteratedFDeriv ℝ i (b p.1) p.2) (S ×ˢ U₂) :=
      fun i hi => hbc i (by omega)
    have I1 := ih (B.precompR (E₁ × E₂)) (a := a) (b := fun x y => L₂ (fderiv ℝ (b x) y)) han hb' hacn hbc'
    have I2 := ih (B.precompL (E₁ × E₂)) (a := fun x y => L₁ (fderiv ℝ (a x) y)) (b := b) ha' hbn hac' hbcn
    refine ((continuousMultilinearCurryRightEquiv' ℝ n (E₁ × E₂) G).symm.continuous.comp_continuousOn
      (I1.add I2)).congr fun p hp => ?_
    obtain ⟨hpS, hp1, hp2⟩ := hp
    have hda : ∀ y ∈ U₁ ×ˢ U₂, HasFDerivAt (fun y : E₁ × E₂ => a p.1 y.1) (L₁ (fderiv ℝ (a p.1) y.1)) y := by
      intro y hy
      have h := ((ha p.1 hpS).differentiableOn (by simp) y.1 hy.1).differentiableAt (hU₁.mem_nhds hy.1)
      exact h.hasFDerivAt.comp y (hasFDerivAt_fst)
    have hdb : ∀ y ∈ U₁ ×ˢ U₂, HasFDerivAt (fun y : E₁ × E₂ => b p.1 y.2) (L₂ (fderiv ℝ (b p.1) y.2)) y := by
      intro y hy
      have h := ((hb p.1 hpS).differentiableOn (by simp) y.2 hy.2).differentiableAt (hU₂.mem_nhds hy.2)
      exact h.hasFDerivAt.comp y (hasFDerivAt_snd)
    have hev : (fun y => fderiv ℝ (fun y : E₁ × E₂ => B (a p.1 y.1) (b p.1 y.2)) y) =ᶠ[𝓝 p.2]
        fun y => B.precompR (E₁ × E₂) (a p.1 y.1) (L₂ (fderiv ℝ (b p.1) y.2)) +
          B.precompL (E₁ × E₂) (L₁ (fderiv ℝ (a p.1) y.1)) (b p.1 y.2) := by
      filter_upwards [(hU₁.prod hU₂).mem_nhds ⟨hp1, hp2⟩] with y hy
      rw [B.fderiv_of_bilinear (hda y hy).differentiableAt (hdb y hy).differentiableAt, (hda y hy).fderiv,
        (hdb y hy).fderiv]
    have hA : ∀ {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {c : E₁ → F'},
        ContDiffOn ℝ n c U₁ → ContDiffAt ℝ n (fun y : E₁ × E₂ => c y.1) p.2 := fun hc =>
      (hc.contDiffAt (hU₁.mem_nhds hp1)).comp p.2 contDiffAt_fst
    have hB' : ∀ {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {c : E₂ → F'},
        ContDiffOn ℝ n c U₂ → ContDiffAt ℝ n (fun y : E₁ × E₂ => c y.2) p.2 := fun hc =>
      (hc.contDiffAt (hU₂.mem_nhds hp2)).comp p.2 contDiffAt_snd
    have hc1 : ContDiffAt ℝ n (fun y : E₁ × E₂ => B.precompR (E₁ × E₂) (a p.1 y.1) (L₂ (fderiv ℝ (b p.1) y.2))) p.2 :=
      (B.precompR (E₁ × E₂)).isBoundedBilinearMap.contDiff.contDiffAt.comp p.2
        ((hA (han p.1 hpS)).prodMk (hB' (hb' p.1 hpS)))
    have hpair : ContDiffAt ℝ n (fun y : E₁ × E₂ => (L₁ (fderiv ℝ (a p.1) y.1), b p.1 y.2)) p.2 :=
      (hA (ha' p.1 hpS)).prodMk (hB' (hbn p.1 hpS))
    have hbil : ContDiff ℝ n (fun q : (E₁ × E₂ →L[ℝ] F₁) × F₂ => B.precompL (E₁ × E₂) q.1 q.2) :=
      (B.precompL (E₁ × E₂)).isBoundedBilinearMap.contDiff
    have hc2 : ContDiffAt ℝ n (fun y : E₁ × E₂ => B.precompL (E₁ × E₂) (L₁ (fderiv ℝ (a p.1) y.1)) (b p.1 y.2)) p.2 :=
      ContDiffAt.comp (g := fun q : (E₁ × E₂ →L[ℝ] F₁) × F₂ => B.precompL (E₁ × E₂) q.1 q.2)
        (f := fun y : E₁ × E₂ => (L₁ (fderiv ℝ (a p.1) y.1), b p.1 y.2)) p.2 hbil.contDiffAt hpair
    show iteratedFDeriv ℝ (n + 1) (fun y : E₁ × E₂ => B (a p.1 y.1) (b p.1 y.2)) p.2 = _
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, (hev.iteratedFDeriv ℝ n).eq_of_nhds,
      fun_iteratedFDeriv_add_apply hc1 hc2]
    rfl

/-- The Cauchy-kernel factor `a(q, P) = A(q) · ((P - q).1 (P - q).2)⁻¹`, for `q` on the torus and `P` in the half
bidisc: smooth in `P`, with `P`-iterated derivatives jointly continuous. -/
theorem wr_d2a_kernel {c : ℂ × ℂ} {r : ℝ} (hr : 0 < r) (A : ℂ × ℂ → ℂ) (hA : Continuous A) (j : ℕ) :
    (∀ q ∈ sphere c.1 r ×ˢ sphere c.2 r, ContDiffOn ℝ j (fun P : ℂ × ℂ => A q * ((P - q).1 * (P - q).2)⁻¹)
      (ball c (r / 2))) ∧
    ∀ i ≤ j, ContinuousOn (fun p : (ℂ × ℂ) × (ℂ × ℂ) =>
      iteratedFDeriv ℝ i (fun P : ℂ × ℂ => A p.1 * ((P - p.1).1 * (P - p.1).2)⁻¹) p.2)
      ((sphere c.1 r ×ˢ sphere c.2 r) ×ˢ ball c (r / 2)) := by
  have _hr := hr
  have hO : IsOpen {w : ℂ × ℂ | w.1 ≠ 0 ∧ w.2 ≠ 0} :=
    (isOpen_ne_fun continuous_fst continuous_const).inter (isOpen_ne_fun continuous_snd continuous_const)
  have hk : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : ℂ × ℂ => (w.1 * w.2)⁻¹)
      {w : ℂ × ℂ | w.1 ≠ 0 ∧ w.2 ≠ 0} :=
    fun w hw => ((contDiff_fst.mul contDiff_snd).contDiffAt.inv (mul_ne_zero hw.1 hw.2)).contDiffWithinAt
  have hkc : ∀ i : ℕ, ContinuousOn (iteratedFDeriv ℝ i (fun w : ℂ × ℂ => (w.1 * w.2)⁻¹))
      {w : ℂ × ℂ | w.1 ≠ 0 ∧ w.2 ≠ 0} := fun i =>
    (hk.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hO.uniqueDiffOn).congr
      fun w hw => (iteratedFDerivWithin_of_isOpen i hO hw).symm
  have hTO : ∀ q ∈ sphere c.1 r ×ˢ sphere c.2 r, ∀ P ∈ ball c (r / 2),
      P - q ∈ {w : ℂ × ℂ | w.1 ≠ 0 ∧ w.2 ≠ 0} := by
    intro q hq P hP
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at hP
    have hq1 : dist q.1 c.1 = r := hq.1
    have hq2 : dist q.2 c.2 = r := hq.2
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : P.1 = q.1 := sub_eq_zero.mp h
      rw [this, hq1] at hP; linarith [hP.1]
    · have : P.2 = q.2 := sub_eq_zero.mp h
      rw [this, hq2] at hP; linarith [hP.2]
  have hkd : ∀ q ∈ sphere c.1 r ×ˢ sphere c.2 r, ∀ P ∈ ball c (r / 2),
      ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun P : ℂ × ℂ => ((P - q).1 * (P - q).2)⁻¹) P := by
    intro q hq P hP
    have h := hTO q hq P hP
    exact ContDiffAt.comp (g := fun w : ℂ × ℂ => (w.1 * w.2)⁻¹) (f := fun P : ℂ × ℂ => P - q) P
      ((contDiff_fst.mul contDiff_snd).contDiffAt.inv (mul_ne_zero h.1 h.2)) (contDiffAt_id.sub contDiffAt_const)
  have hform : ∀ i : ℕ, ∀ q ∈ sphere c.1 r ×ˢ sphere c.2 r, ∀ P ∈ ball c (r / 2),
      iteratedFDeriv ℝ i (fun P : ℂ × ℂ => A q * ((P - q).1 * (P - q).2)⁻¹) P =
        A q • iteratedFDeriv ℝ i (fun w : ℂ × ℂ => (w.1 * w.2)⁻¹) (P - q) := by
    intro i q hq P hP
    show iteratedFDeriv ℝ i (fun P : ℂ × ℂ => A q • (fun w : ℂ × ℂ => (w.1 * w.2)⁻¹) (P - q)) P = _
    have hs := iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := fun w : ℂ × ℂ => (w.1 * w.2)⁻¹) i q P
    rw [iteratedFDeriv_const_smul_apply' ((hkd q hq P hP).of_le (by exact_mod_cast le_top)), hs]
  refine ⟨fun q hq P hP =>
    (contDiffAt_const.mul ((hkd q hq P hP).of_le (by exact_mod_cast le_top))).contDiffWithinAt, fun i _ => ?_⟩
  have : ContinuousSMul ℂ (ContinuousMultilinearMap ℝ (fun _ : Fin i => ℂ × ℂ) ℂ) :=
    IsBoundedSMul.continuousSMul
  have h1 : ContinuousOn (fun p : (ℂ × ℂ) × (ℂ × ℂ) =>
      A p.1 • iteratedFDeriv ℝ i (fun w : ℂ × ℂ => (w.1 * w.2)⁻¹) (p.2 - p.1))
      ((sphere c.1 r ×ˢ sphere c.2 r) ×ˢ ball c (r / 2)) :=
    (hA.comp continuous_fst).continuousOn.smul ((hkc i).comp (continuous_snd.sub continuous_fst).continuousOn
      fun p hp => hTO p.1 hp.1 p.2 hp.2)
  exact h1.congr fun p hp => hform i p.1 hp.1 p.2 hp.2

/-- (D2a) `[W2]` **Joint `C³` from holomorphy in the parameter and `z`-regularity.** Suppose `u(P, z)`
- is separately holomorphic in `P.1` and in `P.2` on the slices of `W`,
- is jointly continuous on `W ×ˢ Ω`,
- is `C³` in `z` on `Ω` for each `P`, with `z`-iterated derivatives of order `≤ 3` jointly continuous.

Then `u` is jointly `C³` on `W ×ˢ Ω`. Route: the bidisc Cauchy formula in `P` (B2, `wr_bidisc_contDiffOn`), then
differentiation under the torus integral of `K(Q, P) · u(Q, z)`. -/
theorem wr_joint_of_holo_param {u : ℂ × ℂ → ℂ → ℂ} {W : Set (ℂ × ℂ)} (hW : IsOpen W) {Ω : Set ℂ}
    (hΩ : IsOpen Ω)
    (h₁ : ∀ z ∈ Ω, ∀ b : ℂ, DifferentiableOn ℂ (fun a => u (a, b) z) {a | (a, b) ∈ W})
    (h₂ : ∀ z ∈ Ω, ∀ a : ℂ, DifferentiableOn ℂ (fun b => u (a, b) z) {b | (a, b) ∈ W})
    (hc : ContinuousOn (fun q : (ℂ × ℂ) × ℂ => u q.1 q.2) (W ×ˢ Ω))
    (hz : ∀ P ∈ W, ContDiffOn ℝ 3 (u P) Ω)
    (hzc : ∀ j ≤ 3, ContinuousOn (fun q : (ℂ × ℂ) × ℂ => iteratedFDeriv ℝ j (u q.1) q.2) (W ×ˢ Ω)) :
    ContDiffOn ℝ 3 (fun q : (ℂ × ℂ) × ℂ => u q.1 q.2) (W ×ˢ Ω) := by
  refine contDiffOn_of_locally_contDiffOn fun q₀ hq₀ => ?_
  obtain ⟨hP₀, hz₀⟩ := hq₀
  set c := q₀.1 with hcdef
  obtain ⟨R, hR, hRW⟩ := Metric.isOpen_iff.1 hW c hP₀
  set r := R / 2 with hrdef
  have hr : 0 < r := by positivity
  have hsub : closedBall c.1 r ×ˢ closedBall c.2 r ⊆ W := by
    intro P hP
    apply hRW
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_le_of_lt hP.1 (by linarith), lt_of_le_of_lt hP.2 (by linarith)⟩
  set T := sphere c.1 r ×ˢ sphere c.2 r with hTdef
  have hTW : T ⊆ W := fun q hq => hsub ⟨sphere_subset_closedBall hq.1, sphere_subset_closedBall hq.2⟩
  have hTc : IsCompact T := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  set U₁ := ball c (r / 2) with hU₁
  set U := U₁ ×ˢ Ω with hUdef
  have hUo : IsOpen U := isOpen_ball.prod hΩ
  -- the integrand `Φ q (P, z) = (A q · k(P - q)) · u(q, z)`
  set A : ℂ × ℂ → ℂ := fun q => (q.1 - c.1) * I * ((q.2 - c.2) * I) with hAdef
  have hA : Continuous A := by
    rw [hAdef]
    fun_prop
  set a : ℂ × ℂ → ℂ × ℂ → ℂ := fun q P => A q * ((P - q).1 * (P - q).2)⁻¹ with hadef
  have hK := fun j => wr_d2a_kernel (c := c) hr A hA j
  have hsep : ∀ j ≤ 3, ContinuousOn (fun p : (ℂ × ℂ) × ((ℂ × ℂ) × ℂ) =>
      iteratedFDeriv ℝ j (fun y : (ℂ × ℂ) × ℂ => ContinuousLinearMap.mul ℝ ℂ (a p.1 y.1) (u p.1 y.2)) p.2)
      (T ×ˢ U) := by
    intro j hj
    exact wr_d2a_sep (S := T) isOpen_ball hΩ j (ContinuousLinearMap.mul ℝ ℂ) (a := a) (b := u) (hK j).1
      (fun q hq => (hz q (hTW hq)).of_le (by exact_mod_cast hj)) (hK j).2
      (fun i hi => (hzc i (hi.trans hj)).mono (prod_mono hTW subset_rfl))
  -- the torus parametrization
  set qm : ℝ × ℝ → ℂ × ℂ := fun x => (circleMap c.1 r x.1, circleMap c.2 r x.2) with hqm
  have hqc : Continuous qm := ((continuous_circleMap _ _).comp continuous_fst).prodMk
    ((continuous_circleMap _ _).comp continuous_snd)
  have hqT : ∀ x, qm x ∈ T := fun x => ⟨circleMap_mem_sphere _ hr.le _, circleMap_mem_sphere _ hr.le _⟩
  set F : ℝ × ℝ → (ℂ × ℂ) × ℂ → ℂ := fun x y => ContinuousLinearMap.mul ℝ ℂ (a (qm x) y.1) (u (qm x) y.2)
    with hFdef
  set μI : Measure ℝ := volume.restrict (Ioc 0 (2 * π)) with hμI
  have : IsFiniteMeasure μI := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hI : ContDiffOn ℝ ((3 : ℕ) : WithTop ℕ∞) (fun y => ∫ x, F x y ∂(μI.prod μI)) U := by
    refine wr_contDiffOn_integral hUo (fun x => ?_) (fun j hj y hy => ?_) (fun j hj K hK' hKc => ?_)
    · have h1 : ContDiffOn ℝ 3 (fun y : (ℂ × ℂ) × ℂ => a (qm x) y.1) U :=
        ((hK 3).1 _ (hqT x)).comp contDiff_fst.contDiffOn fun y hy => hy.1
      have h2 : ContDiffOn ℝ 3 (fun y : (ℂ × ℂ) × ℂ => u (qm x) y.2) U :=
        (hz _ (hTW (hqT x))).comp contDiff_snd.contDiffOn fun y hy => hy.2
      exact h1.mul h2
    · have hj' : j ≤ 3 := hj
      exact ((hsep j hj').comp_continuous (hqc.prodMk continuous_const)
        fun x => ⟨hqT x, hy⟩).aestronglyMeasurable
    · have hj' : j ≤ 3 := hj
      obtain ⟨C, hC⟩ := (hTc.prod hKc).exists_bound_of_continuousOn
        ((hsep j hj').mono (prod_mono subset_rfl hK'))
      exact ⟨C, fun x y hy => hC (qm x, y) ⟨hqT x, hy⟩⟩
  -- the Cauchy representation
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hd : ∀ (a' : ℂ) (θ : ℝ), deriv (circleMap a' r) θ = circleMap 0 r θ * I := fun a' θ => deriv_circleMap a' r θ
  have hcont0 := wr_d2a_zero (S := T) (U := U)
    (a := fun q (y : (ℂ × ℂ) × ℂ) => ContinuousLinearMap.mul ℝ ℂ (a q y.1) (u q y.2)) (hsep 0 (by norm_num))
  have hrep : ∀ y ∈ U, u y.1 y.2 = ((2 * π * I)⁻¹) ^ 2 * ∫ x, F x y ∂(μI.prod μI) := by
    rintro y ⟨hy1, hy2⟩
    have hy1' := hy1
    rw [hU₁, mem_ball, Prod.dist_eq, max_lt_iff] at hy1'
    have hp' : y.1 ∈ ball c.1 r ×ˢ ball c.2 r :=
      ⟨by rw [mem_ball]; linarith [hy1'.1], by rw [mem_ball]; linarith [hy1'.2]⟩
    have hcB : ContinuousOn (fun P : ℂ × ℂ => u P y.2) (closedBall c.1 r ×ˢ closedBall c.2 r) :=
      hc.comp (continuous_id.prodMk continuous_const).continuousOn fun P hP => ⟨hsub hP, hy2⟩
    rw [wr_cauchy_bidisc (f := fun P : ℂ × ℂ => u P y.2) hr hr hcB
      (fun b hb => (h₁ y.2 hy2 b).mono fun a' ha' => hsub ⟨ball_subset_closedBall ha', hb⟩)
      (fun a' ha' => (h₂ y.2 hy2 a').mono fun b hb => hsub ⟨ha', ball_subset_closedBall hb⟩) hp']
    congr 1
    have hint : Integrable (fun x => F x y) (μI.prod μI) := by
      obtain ⟨C, hC⟩ := (hTc.prod (isCompact_singleton (x := y))).exists_bound_of_continuousOn
        (hcont0.mono (prod_mono subset_rfl (singleton_subset_iff.2 ⟨hy1, hy2⟩)))
      refine Integrable.of_bound ((hcont0.comp_continuous (hqc.prodMk continuous_const)
        fun x => ⟨hqT x, hy1, hy2⟩).aestronglyMeasurable) C (Eventually.of_forall fun x => ?_)
      exact hC (qm x, y) ⟨hqT x, rfl⟩
    rw [integral_prod _ hint]
    simp only [circleIntegral, smul_eq_mul, hd]
    rw [intervalIntegral.integral_of_le h2π]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only
    rw [intervalIntegral.integral_of_le h2π, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    simp only [hFdef, hadef, hAdef, hqm, ContinuousLinearMap.mul_apply', Prod.fst_sub, Prod.snd_sub,
      circleMap_sub_center]
    rw [show (y.1.1 - circleMap c.1 r θ) * (y.1.2 - circleMap c.2 r η) =
      (circleMap c.1 r θ - y.1.1) * (circleMap c.2 r η - y.1.2) by ring]
    ring
  refine ⟨U, hUo, ⟨mem_ball_self (by positivity), hz₀⟩, ?_⟩
  exact ((contDiffOn_const.mul (by exact_mod_cast hI)).congr hrep).mono inter_subset_right

/-- (D2) `[W1]` **Generic joint `C³`**: the two-parameter normalized solution is jointly `C³` on `W ×ˢ Ω`
wherever both coefficients are smooth on `Ω`. -/
theorem wr_local_joint_contDiff {m₁ m₂ : ℂ → ℂ} {k₁ k₂ : ℝ} (hm₁ : IsBeltramiCoeff m₁ univ k₁)
    (hm₂ : IsBeltramiCoeff m₂ univ k₂) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hs₁ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m₁ Ω) (hs₂ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m₂ Ω)
    {W : Set (ℂ × ℂ)} (hW : IsOpen W)
    (hWk : ∀ P ∈ W, ∃ k < 1, IsBeltramiCoeff (fun u => P.1 * m₁ u + P.2 * m₂ u) univ k) :
    ContDiffOn ℝ 3 (fun q : (ℂ × ℂ) × ℂ => normalizedSolution (fun u => q.1.1 * m₁ u + q.1.2 * m₂ u) q.2)
      (W ×ˢ Ω) := by
  obtain ⟨hz, hzc⟩ := wr_ns2_z_regular hm₁ hm₂ hΩ hs₁ hs₂ hW hWk
  exact wr_joint_of_holo_param (u := fun P => normalizedSolution fun u => P.1 * m₁ u + P.2 * m₂ u) hW hΩ
    (fun z _ => (wr_ns2_holo hm₁ hm₂ hW hWk z).1) (fun z _ => (wr_ns2_holo hm₁ hm₂ hW hWk z).2)
    ((wr_ns2_cont hm₁ hm₂ hW hWk).mono (prod_mono subset_rfl (subset_univ _))) hz hzc

theorem l613_dz_congr {u v : ℂ → ℂ} {w : ℂ} (h : u =ᶠ[𝓝 w] v) : dz u w = dz v w := by
  simp only [dz, h.fderiv_eq]

/-- Partial derivatives in the second variable through the full derivative. -/
theorem l613_fderiv_right {W : ℂ × ℂ → ℂ} {e w : ℂ} (hW : DifferentiableAt ℝ W (e, w)) (v : ℂ) :
    fderiv ℝ (fun w' => W (e, w')) w v = fderiv ℝ W (e, w) (0, v) := by
  have hi : HasFDerivAt (fun w' : ℂ => (e, w')) ((0 : ℂ →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ ℂ)) w :=
    (hasFDerivAt_const e w).prodMk (hasFDerivAt_id w)
  have hc := hW.hasFDerivAt.comp w hi
  rw [show (fun w' => W (e, w')) = W ∘ (fun w' : ℂ => (e, w')) from rfl, hc.fderiv]
  simp

/-- Partial derivatives in the first variable through the full derivative. -/
theorem l613_fderiv_left {W : ℂ × ℂ → ℂ} {e w : ℂ} (hW : DifferentiableAt ℝ W (e, w)) (v : ℂ) :
    fderiv ℝ (fun e' => W (e', w)) e v = fderiv ℝ W (e, w) (v, 0) := by
  have hi : HasFDerivAt (fun e' : ℂ => (e', w)) ((ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℂ)) e :=
    (hasFDerivAt_id e).prodMk (hasFDerivAt_const w e)
  have hc := hW.hasFDerivAt.comp e hi
  rw [show (fun e' => W (e', w)) = W ∘ (fun e' : ℂ => (e', w)) from rfl, hc.fderiv]
  simp

/-- `dz`/`dzbar` of `x ↦ a·A x + b·B x`. -/
theorem l613_dz_lin {A B : ℂ → ℂ} {x : ℂ} (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) (a b : ℂ) :
    DifferentiableAt ℝ (fun y => a * A y + b * B y) x ∧
      dz (fun y => a * A y + b * B y) x = a * dz A x + b * dz B x ∧
      dzbar (fun y => a * A y + b * B y) x = a * dzbar A x + b * dzbar B x := by
  have hca : DifferentiableAt ℝ (fun _ : ℂ => a) x := differentiableAt_const _
  have hcb : DifferentiableAt ℝ (fun _ : ℂ => b) x := differentiableAt_const _
  have h1 : DifferentiableAt ℝ (fun y => a * A y) x := hca.mul hA
  have h2 : DifferentiableAt ℝ (fun y => b * B y) x := hcb.mul hB
  refine ⟨h1.add h2, ?_, ?_⟩
  · rw [(l613_dz_add h1 h2).1, dz_mul hca hA, dz_mul hcb hB, (l613_dz_const a x).1, (l613_dz_const b x).1]
    ring
  · rw [(l613_dz_add h1 h2).2, dzbar_mul hca hA, dzbar_mul hcb hB, (l613_dz_const a x).2, (l613_dz_const b x).2]
    ring

/-- Mixed Wirtinger derivatives of a `C²` function of `(ε, z)` commute. -/
theorem l613_wirt_comm {W : ℂ × ℂ → ℂ} {e w : ℂ} (hW : ContDiffAt ℝ 2 W (e, w)) :
    DifferentiableAt ℝ (fun e' => dz (fun w' => W (e', w')) w) e ∧
      dz (fun e' => dz (fun w' => W (e', w')) w) e = dz (fun w' => dz (fun e' => W (e', w')) e) w ∧
      dzbar (fun e' => dz (fun w' => W (e', w')) w) e = dz (fun w' => dzbar (fun e' => W (e', w')) e) w := by
  have hd : ∀ᶠ q in 𝓝 (e, w), DifferentiableAt ℝ W q :=
    (hW.eventually (by norm_num)).mono fun q hq => hq.differentiableAt (by norm_num)
  have hD : DifferentiableAt ℝ (fderiv ℝ W) (e, w) :=
    (hW.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm := hW.isSymmSndFDerivAt (by simp)
  have hl : ∀ᶠ e' in 𝓝 e, DifferentiableAt ℝ W (e', w) :=
    ((continuous_id.prodMk continuous_const).continuousAt (x := e)).eventually hd
  have hr : ∀ᶠ w' in 𝓝 w, DifferentiableAt ℝ W (e, w') :=
    ((continuous_const.prodMk continuous_id).continuousAt (x := w)).eventually hd
  -- derivatives of `fderiv W (γ x) u` along the coordinate embeddings
  have hL : ∀ u : ℂ × ℂ, DifferentiableAt ℝ (fun e' : ℂ => fderiv ℝ W (e', w) u) e ∧
      ∀ v, fderiv ℝ (fun e' : ℂ => fderiv ℝ W (e', w) u) e v = fderiv ℝ (fderiv ℝ W) (e, w) (v, 0) u := by
    intro u
    have hi : HasFDerivAt (fun e' : ℂ => (e', w)) ((ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℂ)) e :=
      (hasFDerivAt_id e).prodMk (hasFDerivAt_const w e)
    have h0 := (hD.hasFDerivAt.comp e hi).clm_apply (hasFDerivAt_const u e)
    have h : HasFDerivAt (fun e' : ℂ => fderiv ℝ W (e', w) u) _ e := h0
    refine ⟨h.differentiableAt, fun v => ?_⟩
    rw [h.fderiv]
    simp
  have hR : ∀ u : ℂ × ℂ, DifferentiableAt ℝ (fun w' : ℂ => fderiv ℝ W (e, w') u) w ∧
      ∀ v, fderiv ℝ (fun w' : ℂ => fderiv ℝ W (e, w') u) w v = fderiv ℝ (fderiv ℝ W) (e, w) (0, v) u := by
    intro u
    have hi : HasFDerivAt (fun w' : ℂ => (e, w')) ((0 : ℂ →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ ℂ)) w :=
      (hasFDerivAt_const e w).prodMk (hasFDerivAt_id w)
    have h0 := (hD.hasFDerivAt.comp w hi).clm_apply (hasFDerivAt_const u w)
    have h : HasFDerivAt (fun w' : ℂ => fderiv ℝ W (e, w') u) _ w := h0
    refine ⟨h.differentiableAt, fun v => ?_⟩
    rw [h.fderiv]
    simp
  -- the germs as linear combinations
  have hgl : (fun e' => dz (fun w' => W (e', w')) w) =ᶠ[𝓝 e]
      fun e' => (1 / 2 : ℂ) * fderiv ℝ W (e', w) (0, 1) + (-(I / 2)) * fderiv ℝ W (e', w) (0, I) := by
    filter_upwards [hl] with e' he'
    simp only [dz, l613_fderiv_right he']
    ring
  have hgr1 : (fun w' => dz (fun e' => W (e', w')) e) =ᶠ[𝓝 w]
      fun w' => (1 / 2 : ℂ) * fderiv ℝ W (e, w') (1, 0) + (-(I / 2)) * fderiv ℝ W (e, w') (I, 0) := by
    filter_upwards [hr] with w' hw'
    simp only [dz, l613_fderiv_left hw']
    ring
  have hgr2 : (fun w' => dzbar (fun e' => W (e', w')) e) =ᶠ[𝓝 w]
      fun w' => (1 / 2 : ℂ) * fderiv ℝ W (e, w') (1, 0) + (I / 2) * fderiv ℝ W (e, w') (I, 0) := by
    filter_upwards [hr] with w' hw'
    simp only [dzbar, l613_fderiv_left hw']
    ring
  obtain ⟨hL1, hL1'⟩ := hL (0, 1)
  obtain ⟨hLI, hLI'⟩ := hL (0, I)
  obtain ⟨hR1, hR1'⟩ := hR (1, 0)
  obtain ⟨hRI, hRI'⟩ := hR (I, 0)
  obtain ⟨hgd, hgz, hgzb⟩ := l613_dz_lin hL1 hLI (1 / 2 : ℂ) (-(I / 2))
  obtain ⟨-, hr1z, -⟩ := l613_dz_lin hR1 hRI (1 / 2 : ℂ) (-(I / 2))
  obtain ⟨-, hr2z, -⟩ := l613_dz_lin hR1 hRI (1 / 2 : ℂ) (I / 2)
  have hdzL : ∀ u : ℂ × ℂ, dz (fun e' : ℂ => fderiv ℝ W (e', w) u) e =
      (fderiv ℝ (fderiv ℝ W) (e, w) (1, 0) u - I * fderiv ℝ (fderiv ℝ W) (e, w) (I, 0) u) / 2 ∧
      dzbar (fun e' : ℂ => fderiv ℝ W (e', w) u) e =
      (fderiv ℝ (fderiv ℝ W) (e, w) (1, 0) u + I * fderiv ℝ (fderiv ℝ W) (e, w) (I, 0) u) / 2 :=
    fun u => ⟨by simp only [dz, (hL u).2], by simp only [dzbar, (hL u).2]⟩
  have hdzR : ∀ u : ℂ × ℂ, dz (fun w' : ℂ => fderiv ℝ W (e, w') u) w =
      (fderiv ℝ (fderiv ℝ W) (e, w) (0, 1) u - I * fderiv ℝ (fderiv ℝ W) (e, w) (0, I) u) / 2 :=
    fun u => by simp only [dz, (hR u).2]
  have hs : ∀ a b : ℂ, fderiv ℝ (fderiv ℝ W) (e, w) (a, 0) (0, b) = fderiv ℝ (fderiv ℝ W) (e, w) (0, b) (a, 0) :=
    fun a b => hsymm _ _
  refine ⟨hgd.congr_of_eventuallyEq hgl, ?_, ?_⟩
  · rw [l613_dz_congr hgl, l613_dz_congr hgr1, hgz, hr1z, (hdzL _).1, (hdzL _).1,
      hdzR, hdzR, hs 1 1, hs 1 I, hs I 1, hs I I]
    ring
  · rw [dzbar_congr_of_eventuallyEq hgl, l613_dz_congr hgr2, hgzb, hr2z, (hdzL _).2, (hdzL _).2,
      hdzR, hdzR, hs 1 1, hs 1 I, hs I 1, hs I I]
    ring

/-- The two-parameter family `P ↦ W_P = w[P₁ m₁ + P₂ m₂]` on an open parameter set `V` where the coefficient stays
`< 1`: joint continuity of `W_P(y)` and `∂W_P(y)` off `ℝ`, injectivity, and holomorphy in `P₁` of both. -/
theorem s7g_c79_slice {m₁ m₂ : ℂ → ℂ} {k₁ k₂ : ℝ} (hm₁ : IsBeltramiCoeff m₁ univ k₁)
    (hm₂ : IsBeltramiCoeff m₂ univ k₂) (hs₁ : ContDiffOn ℝ (⊤ : ℕ∞) m₁ {u : ℂ | u.im ≠ 0})
    (hs₂ : ContDiffOn ℝ (⊤ : ℕ∞) m₂ {u : ℂ | u.im ≠ 0}) {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    (hVk : ∀ P ∈ V, ∃ k < 1, IsBeltramiCoeff (fun u => P.1 * m₁ u + P.2 * m₂ u) univ k) :
    ContinuousOn (fun q : (ℂ × ℂ) × ℂ => normalizedSolution (fun u => q.1.1 * m₁ u + q.1.2 * m₂ u) q.2)
        (V ×ˢ {u : ℂ | u.im ≠ 0}) ∧
      ContinuousOn (fun q : (ℂ × ℂ) × ℂ => dz (normalizedSolution fun u => q.1.1 * m₁ u + q.1.2 * m₂ u) q.2)
        (V ×ˢ {u : ℂ | u.im ≠ 0}) ∧
      (∀ P ∈ V, Function.Injective (normalizedSolution fun u => P.1 * m₁ u + P.2 * m₂ u)) ∧
      ∀ P ∈ V, ∀ y : ℂ, y.im ≠ 0 →
        DifferentiableAt ℂ (fun a => normalizedSolution (fun u => a * m₁ u + P.2 * m₂ u) y) P.1 ∧
        DifferentiableAt ℂ (fun a => dz (normalizedSolution fun u => a * m₁ u + P.2 * m₂ u) y) P.1 := by
  have hΩ : IsOpen {u : ℂ | u.im ≠ 0} := isOpen_ne_fun Complex.continuous_im continuous_const
  have hC := wr_local_joint_contDiff hm₁ hm₂ hΩ hs₁ hs₂ hV hVk
  have hO := hV.prod hΩ
  have hhol : ∀ y : ℂ, ∀ P ∈ V, DifferentiableAt ℂ
      (fun Q : ℂ × ℂ => normalizedSolution (fun u => Q.1 * m₁ u + Q.2 * m₂ u) y) P := by
    intro y P hP
    obtain ⟨k', hk', hP'⟩ := hVk P hP
    exact wr_ns2_diffAt hm₁ hm₂ hk' hP' y
  set F : (ℂ × ℂ) × ℂ → ℂ := fun q => normalizedSolution (fun u => q.1.1 * m₁ u + q.1.2 * m₂ u) q.2 with hF
  have hfd : ContinuousOn (fderiv ℝ F) (V ×ˢ {u : ℂ | u.im ≠ 0}) :=
    hC.continuousOn_fderiv_of_isOpen hO (by norm_num)
  have hpart : ∀ q ∈ V ×ˢ {u : ℂ | u.im ≠ 0}, ∀ v : ℂ,
      fderiv ℝ (normalizedSolution fun u => q.1.1 * m₁ u + q.1.2 * m₂ u) q.2 v = fderiv ℝ F q (0, v) := by
    intro q hq v
    have hFd : DifferentiableAt ℝ F (q.1, q.2) :=
      (hC.contDiffAt (hO.mem_nhds hq)).differentiableAt (by norm_num)
    have hi : HasFDerivAt (fun y : ℂ => (q.1, y)) (ContinuousLinearMap.inr ℝ (ℂ × ℂ) ℂ) q.2 :=
      hasFDerivAt_prodMk_right q.1 q.2
    have hcomp := hFd.hasFDerivAt.comp q.2 hi
    have he : (normalizedSolution fun u => q.1.1 * m₁ u + q.1.2 * m₂ u) = F ∘ fun y : ℂ => (q.1, y) := rfl
    rw [he, hcomp.fderiv]
    rfl
  refine ⟨hC.continuousOn, ?_, ?_, ?_⟩
  · have h2 : ContinuousOn (fun q : (ℂ × ℂ) × ℂ =>
        (fderiv ℝ F q ((0 : ℂ × ℂ), (1 : ℂ)) - I * fderiv ℝ F q ((0 : ℂ × ℂ), I)) / 2)
        (V ×ˢ {u : ℂ | u.im ≠ 0}) :=
      ((hfd.clm_apply continuousOn_const).sub (continuousOn_const.mul (hfd.clm_apply continuousOn_const))).div_const _
    refine h2.congr fun q hq => ?_
    show (fderiv ℝ (normalizedSolution fun u => q.1.1 * m₁ u + q.1.2 * m₂ u) q.2 1 -
      I * fderiv ℝ (normalizedSolution fun u => q.1.1 * m₁ u + q.1.2 * m₂ u) q.2 I) / 2 = _
    rw [hpart q hq, hpart q hq]
  · intro P hP
    obtain ⟨k', hk', hP'⟩ := hVk P hP
    obtain ⟨h0, hk0, hk1⟩ := wr_coeff_nonneg hk' hP'
    have h := wr_ns_qc hk0 hk1 h0 le_rfl
    obtain ⟨e, he⟩ := t1_homeomorph h.1 h.2.1
    intro x y hxy
    apply e.injective
    rw [he]
    exact hxy
  · intro P hP y hy
    have hsl : ∀ w' : ℂ, DifferentiableAt ℂ (fun a => normalizedSolution (fun u => a * m₁ u + P.2 * m₂ u) w') P.1 := by
      intro w'
      have h1 := DifferentiableAt.comp (𝕜 := ℂ) (f := fun a : ℂ => ((a, P.2) : ℂ × ℂ)) P.1 (hhol w' P hP)
        (by fun_prop)
      simp only [Function.comp_def] at h1
      exact h1
    refine ⟨hsl y, ?_⟩
    have hCa : ContDiffAt ℝ 3 F (P, y) := hC.contDiffAt (hO.mem_nhds ⟨hP, hy⟩)
    set G : ℂ × ℂ → ℂ := fun p => normalizedSolution (fun u => p.1 * m₁ u + P.2 * m₂ u) p.2 with hG
    have hGa : ContDiffAt ℝ 2 G (P.1, y) := by
      have hm : ContDiffAt ℝ 3 (fun p : ℂ × ℂ => ((p.1, P.2), p.2)) (P.1, y) :=
        ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd)
      exact (ContDiffAt.comp (g := F) (P.1, y) hCa hm).of_le (by norm_num)
    obtain ⟨hd, -, hbar⟩ := l613_wirt_comm hGa
    have h0 : (fun w' => dzbar (fun e' => G (e', w')) P.1) = fun _ => (0 : ℂ) := by
      funext w'
      exact (cauchyRiemann_iff.1 (hsl w')).2
    rw [h0] at hbar
    have hz : dz (fun _ : ℂ => (0 : ℂ)) y = 0 := by simp [dz]
    rw [hz] at hbar
    exact cauchyRiemann_iff.2 ⟨hd, hbar⟩

/-- The literal finite complexification is smooth away from the real axis,
as a consequence of the actual harmonic frame. -/
theorem finiteHarmonicComplexCoefficient_contDiffOn_offReal {d : ℕ}
    (a φ : Fin d → ℂ → ℂ) (ha : ∀ i, IsHarmonicU (a i) (φ i))
    (Q : (Fin d → ℂ) × (Fin d → ℂ)) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (finiteHarmonicComplexCoefficient a Q) {u : ℂ | u.im ≠ 0} := by
  have hU : IsOpen upperHalf := isOpen_upperHalf
  have hL : IsOpen {u : ℂ | u.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  have hcj : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u : ℂ => conj u) :=
    Complex.conjCLE.contDiff
  intro u hu
  have hu' : u.im ≠ 0 := hu
  refine ContDiffAt.contDiffWithinAt ?_
  rcases lt_or_gt_of_ne hu' with hl | hu
  · have hcu : conj u ∈ upperHalf := by
      change 0 < (conj u).im
      rw [Complex.conj_im]
      exact neg_pos.mpr hl
    have hsum : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun v => ∑ i, Q.2 i * conj (a i (conj v))) u := by
      apply ContDiffAt.sum
      intro i _
      exact contDiffAt_const.mul (hcj.contDiffAt.comp u
        (((wr_isHarmonicU_contDiffOn (ha i)).contDiffAt (hU.mem_nhds hcu)).comp u hcj.contDiffAt))
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [hL.mem_nhds hl] with v hv
    have hv' : v.im < 0 := hv
    have hvU : ¬ 0 < v.im := not_lt.mpr hv'.le
    simp only [finiteHarmonicComplexCoefficient, ite_eq_right hvU, ite_eq_left hv', zero_add]
  · have hsum : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun v => ∑ i, Q.1 i * a i v) u := by
      apply ContDiffAt.sum
      intro i _
      exact contDiffAt_const.mul
        ((wr_isHarmonicU_contDiffOn (ha i)).contDiffAt (hU.mem_nhds hu))
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hu] with v hv
    have hv' : 0 < v.im := hv
    have hvL : ¬ v.im < 0 := not_lt.mpr hv'.le
    simp only [finiteHarmonicComplexCoefficient, ite_eq_left hv', ite_eq_right hvL, add_zero]

/-- The actual normalized finite family and its spatial derivative are
jointly continuous on every bounded two-parameter slice off the real axis.
Both are holomorphic in the first slice parameter. The direction is arbitrary;
the open domain is defined by the proved bound of the combined coefficient. -/
theorem finiteHarmonicComplexCoefficient_solution_spatial_slice {d : ℕ}
    (a φ : Fin d → ℂ → ℂ) (ha : ∀ i, IsHarmonicU (a i) (φ i))
    (C : Fin d → ℝ) (hC0 : ∀ i, 0 ≤ C i)
    (hC : ∀ i u, u ∈ upperHalf → ‖a i u‖ ≤ C i)
    (e Q₀ : (Fin d → ℂ) × (Fin d → ℂ)) :
    let V : Set (ℂ × ℂ) := {P | ‖P.1 • e + P.2 • Q₀‖ * ∑ i, C i < 1}
    let W := fun Q => normalizedSolution (finiteHarmonicComplexCoefficient a Q)
    ContinuousOn (fun q : (ℂ × ℂ) × ℂ => W (q.1.1 • e + q.1.2 • Q₀) q.2)
        (V ×ˢ {u : ℂ | u.im ≠ 0}) ∧
      ContinuousOn (fun q : (ℂ × ℂ) × ℂ => dz (W (q.1.1 • e + q.1.2 • Q₀)) q.2)
        (V ×ˢ {u : ℂ | u.im ≠ 0}) ∧
      (∀ P ∈ V, Function.Injective (W (P.1 • e + P.2 • Q₀))) ∧
      ∀ P ∈ V, ∀ y : ℂ, y.im ≠ 0 →
        DifferentiableAt ℂ (fun t => W (t • e + P.2 • Q₀) y) P.1 ∧
        DifferentiableAt ℂ (fun t => dz (W (t • e + P.2 • Q₀)) y) P.1 := by
  dsimp only
  have hB (Q : (Fin d → ℂ) × (Fin d → ℂ)) :=
    finiteHarmonicComplexCoefficient_isBeltramiCoeff a φ ha C hC0 hC Q
  have hlin (c c' : ℂ) :
      (fun u => c * finiteHarmonicComplexCoefficient a e u +
        c' * finiteHarmonicComplexCoefficient a Q₀ u) =
      finiteHarmonicComplexCoefficient a (c • e + c' • Q₀) := by
    funext u
    by_cases hu : 0 < u.im
    · have hl : ¬ u.im < 0 := not_lt.mpr hu.le
      simp [finiteHarmonicComplexCoefficient, hu, hl, add_mul, mul_assoc,
        Finset.sum_add_distrib, Finset.mul_sum]
    · by_cases hl : u.im < 0
      · simp [finiteHarmonicComplexCoefficient, hu, hl, add_mul, mul_assoc,
          Finset.sum_add_distrib, Finset.mul_sum]
      · simp [finiteHarmonicComplexCoefficient, hu, hl]
  have hV : IsOpen {P : ℂ × ℂ | ‖P.1 • e + P.2 • Q₀‖ * ∑ i, C i < 1} :=
    isOpen_lt (((continuous_fst.smul continuous_const).add
      (continuous_snd.smul continuous_const)).norm.mul continuous_const) continuous_const
  have hVk : ∀ P ∈ {P : ℂ × ℂ | ‖P.1 • e + P.2 • Q₀‖ * ∑ i, C i < 1},
      ∃ k < 1, IsBeltramiCoeff (fun u => P.1 * finiteHarmonicComplexCoefficient a e u +
        P.2 * finiteHarmonicComplexCoefficient a Q₀ u) univ k := by
    intro P hP
    refine ⟨‖P.1 • e + P.2 • Q₀‖ * ∑ i, C i, hP, ?_⟩
    rw [hlin]
    exact hB _
  have hs := s7g_c79_slice (hB e) (hB Q₀)
    (finiteHarmonicComplexCoefficient_contDiffOn_offReal a φ ha e)
    (finiteHarmonicComplexCoefficient_contDiffOn_offReal a φ ha Q₀) hV hVk
  simpa only [hlin] using hs

end TakhtajanTeo
