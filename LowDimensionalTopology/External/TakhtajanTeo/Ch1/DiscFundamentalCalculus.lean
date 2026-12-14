/-
Selected full proofs from xiaodaonaoyangyang-prog/takhtajan_teo_wp,
TakhtajanTeo/Basic.lean,
TakhtajanTeo/Ch1/S1_3_Fuchsian.lean and
TakhtajanTeo/Ch1/S1_4_ResolventCore.lean, commit
8f343944cb72613d5e5b76e23e6717ee06079637. Apache-2.0.
Only the matrix calculus needed for the existing fundamental-domain
comparison is selected; the target LiZhongQC Jacobian interfaces are reused.
-/
module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.DiscFundamentalDomain
public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.DiscNormalization
public import LowDimensionalTopology.External.LiZhongQC.Ch05.S19_Schwarzian
public import LowDimensionalTopology.External.LiZhongQC.Lemmas.Conformal
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Metric Filter Topology
open scoped ENNReal ComplexConjugate Classical Real Matrix

namespace TakhtajanTeo
open LiZhongQC

/-- The source curvature minus one density on both disc models. -/
def rho (z : ℂ) : ℝ := 4 / (1 - ‖z‖ ^ 2) ^ 2

theorem fd_box_isCompact (C : ℝ) :
    IsCompact {g : SL2C | ∀ i j, ‖(g : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤ C} := by
  have hemb : IsClosedEmbedding ((↑) : SL2C → Matrix (Fin 2) (Fin 2) ℂ) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val
  refine (hemb.isEmbedding.isCompact_iff).mpr ?_
  have hbox : IsCompact {A : Matrix (Fin 2) (Fin 2) ℂ | ∀ i j, ‖A i j‖ ≤ C} := by
    have : {A : Matrix (Fin 2) (Fin 2) ℂ | ∀ i j, ‖A i j‖ ≤ C} =
        Set.pi univ fun i => Set.pi univ fun j => closedBall (0 : ℂ) C := by
      ext A
      constructor
      · intro h i _ j _
        simpa [mem_closedBall, dist_zero_right] using h i j
      · intro h i j
        simpa [mem_closedBall, dist_zero_right] using h i (mem_univ i) j (mem_univ j)
    rw [this]
    exact isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_closedBall _ _
  have himg : ((↑) : SL2C → Matrix (Fin 2) (Fin 2) ℂ) ''
      {g : SL2C | ∀ i j, ‖(g : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤ C} =
      range ((↑) : SL2C → Matrix (Fin 2) (Fin 2) ℂ) ∩ {A | ∀ i j, ‖A i j‖ ≤ C} := by
    ext A
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g, rfl⟩, hg⟩
    · rintro ⟨⟨g, rfl⟩, hA⟩
      exact ⟨g, hA, rfl⟩
  have hc : IsCompact (range ((↑) : SL2C → Matrix (Fin 2) (Fin 2) ℂ) ∩ {A : Matrix (Fin 2) (Fin 2) ℂ | ∀ i j, ‖A i j‖ ≤ C}) :=
    hbox.of_isClosed_subset (hemb.isClosed_range.inter hbox.isClosed) inter_subset_right
  exact himg ▸ hc

theorem fd_bounded_finite {Γ : Subgroup SL2C} [DiscreteTopology Γ] (C : ℝ) :
    {g : SL2C | g ∈ Γ ∧ ∀ i j, ‖(g : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤ C}.Finite := by
  have hcl : IsClosed (Γ : Set SL2C) := Subgroup.isClosed_of_discreteTopology
  have hK := (fd_box_isCompact C).inter_left hcl
  have hd : IsDiscrete (Γ : Set SL2C) := isDiscrete_iff_discreteTopology.mpr (inferInstanceAs (DiscreteTopology Γ))
  exact hK.finite (hd.mono inter_subset_left)

theorem fd_countable {Γ : Subgroup SL2C} [DiscreteTopology Γ] : (Γ : Set SL2C).Countable := by
  have : (Γ : Set SL2C) ⊆ ⋃ n : ℕ, {g : SL2C | g ∈ Γ ∧ ∀ i j, ‖(g : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤ n} := by
    intro g hg
    obtain ⟨n, hn⟩ := exists_nat_ge (∑ i, ∑ j, ‖(g : Matrix (Fin 2) (Fin 2) ℂ) i j‖)
    refine mem_iUnion.mpr ⟨n, hg, fun i j => ?_⟩
    refine le_trans ?_ hn
    calc ‖(g : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤ ∑ j', ‖(g : Matrix (Fin 2) (Fin 2) ℂ) i j'‖ :=
          Finset.single_le_sum (f := fun j' => ‖(g : Matrix (Fin 2) (Fin 2) ℂ) i j'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ i', ∑ j', ‖(g : Matrix (Fin 2) (Fin 2) ℂ) i' j'‖ :=
          Finset.single_le_sum (f := fun i' => ∑ j', ‖(g : Matrix (Fin 2) (Fin 2) ℂ) i' j'‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  exact Set.Countable.mono this (Set.countable_iUnion fun n => (fd_bounded_finite (Γ := Γ) n).countable)

theorem fd_su11_det {g : SL2C} (hg : IsSU11 g) :
    ‖g 0 0‖ ^ 2 - ‖g 0 1‖ ^ 2 = 1 := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  rw [hg.1, hg.2, Complex.mul_conj, Complex.mul_conj] at hdet
  have h := congrArg Complex.re hdet
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re, Complex.normSq_eq_norm_sq] at h
  simpa using h

theorem fd_su11_identity {g : SL2C} (hg : IsSU11 g) (z : ℂ) :
    ‖g 0 0 * z + g 0 1‖ ^ 2 = ‖g 1 0 * z + g 1 1‖ ^ 2 + (‖z‖ ^ 2 - 1) := by
  have h1 := fd_su11_det hg
  rw [hg.1, hg.2]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im] at h1 ⊢
  nlinarith [h1]

theorem fd_mul_entries (g h : SL2C) (i j : Fin 2) :
    ((g * h : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) i j = g i 0 * h 0 j + g i 1 * h 1 j := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem fd_mob_mul {g h : SL2C} {z : ℂ} (hh : h 1 0 * z + h 1 1 ≠ 0)
    (_hg : g 1 0 * mob h z + g 1 1 ≠ 0) :
    (g * h : SL2C) 1 0 * z + (g * h : SL2C) 1 1 = (g 1 0 * mob h z + g 1 1) * (h 1 0 * z + h 1 1) ∧
      mob (g * h) z = mob g (mob h z) := by
  have e : ∀ i j, ((g * h : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) i j = g i 0 * h 0 j + g i 1 * h 1 j :=
    fd_mul_entries g h
  have hm : mob h z = (h 0 0 * z + h 0 1) / (h 1 0 * z + h 1 1) := rfl
  constructor
  · rw [e, e, hm]
    field_simp
    ring
  · unfold mob
    rw [e, e, e, e]
    rw [hm] at _hg
    set P := h 0 0 * z + h 0 1 with hP
    set Q := h 1 0 * z + h 1 1 with hQ
    have h1 : g 0 0 * (P / Q) + g 0 1 = (g 0 0 * P + g 0 1 * Q) / Q := by field_simp
    have h2 : g 1 0 * (P / Q) + g 1 1 = (g 1 0 * P + g 1 1 * Q) / Q := by field_simp
    rw [h1, h2, div_div_div_cancel_right₀ hh]
    congr 1 <;> (rw [hP, hQ]; ring)

theorem fd_inv_entries (g : SL2C) :
    ((g⁻¹ : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = g 1 1 ∧ ((g⁻¹ : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -g 0 1 ∧
      ((g⁻¹ : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -g 1 0 ∧ ((g⁻¹ : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = g 0 0 := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

theorem fd_det (g : SL2C) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have := g.det_coe
  rwa [Matrix.det_fin_two] at this

theorem fd_inv_step (g : SL2C) {z : ℂ} (hD : g 1 0 * z + g 1 1 ≠ 0) :
    (g⁻¹ : SL2C) 1 0 * mob g z + (g⁻¹ : SL2C) 1 1 ≠ 0 ∧ mob g⁻¹ (mob g z) = z := by
  obtain ⟨e00, e01, e10, e11⟩ := fd_inv_entries g
  have hdet := fd_det g
  have hm : mob g z = (g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1) := rfl
  have hden : (g⁻¹ : SL2C) 1 0 * mob g z + (g⁻¹ : SL2C) 1 1 = (g 1 0 * z + g 1 1)⁻¹ := by
    rw [e10, e11, hm]
    field_simp
    linear_combination hdet
  refine ⟨by rw [hden]; exact inv_ne_zero hD, ?_⟩
  show ((g⁻¹ : SL2C) 0 0 * mob g z + (g⁻¹ : SL2C) 0 1) /
    ((g⁻¹ : SL2C) 1 0 * mob g z + (g⁻¹ : SL2C) 1 1) = z
  rw [e00, e01, hden, hm]
  have hD2 : z * g 1 0 + g 1 1 ≠ 0 := by rwa [mul_comm]
  field_simp
  linear_combination z * hdet

theorem fd_quad_zero {A B C z1 z2 z3 : ℂ} (h12 : z1 ≠ z2) (h13 : z1 ≠ z3) (h23 : z2 ≠ z3)
    (q1 : A * z1 ^ 2 + B * z1 + C = 0) (q2 : A * z2 ^ 2 + B * z2 + C = 0)
    (q3 : A * z3 ^ 2 + B * z3 + C = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have d12 : z1 - z2 ≠ 0 := sub_ne_zero.mpr h12
  have d13 : z1 - z3 ≠ 0 := sub_ne_zero.mpr h13
  have d23 : z2 - z3 ≠ 0 := sub_ne_zero.mpr h23
  have l12 : A * (z1 + z2) + B = 0 := by
    have : (z1 - z2) * (A * (z1 + z2) + B) = 0 := by linear_combination q1 - q2
    exact (mul_eq_zero.mp this).resolve_left d12
  have l13 : A * (z1 + z3) + B = 0 := by
    have : (z1 - z3) * (A * (z1 + z3) + B) = 0 := by linear_combination q1 - q3
    exact (mul_eq_zero.mp this).resolve_left d13
  have hA : A = 0 := by
    have : A * (z2 - z3) = 0 := by linear_combination l12 - l13
    exact (mul_eq_zero.mp this).resolve_right d23
  have hB : B = 0 := by rw [hA] at l12; simpa using l12
  exact ⟨hA, hB, by rw [hA, hB] at q1; simpa using q1⟩

theorem fd_denom_finite (g : SL2C) : {z : ℂ | g 1 0 * z + g 1 1 = 0}.Finite := by
  by_cases h : g 1 0 = 0
  · have : g 1 1 ≠ 0 := by
      intro h1
      have := fd_det g
      rw [h, h1] at this
      simp at this
    have : {z : ℂ | g 1 0 * z + g 1 1 = 0} = ∅ := by
      ext z; simp [h, this]
    rw [this]; exact Set.finite_empty
  · refine (Set.finite_singleton (-g 1 1 / g 1 0)).subset (fun z hz => ?_)
    have hz' : g 1 0 * z + g 1 1 = 0 := hz
    simp only [mem_singleton_iff]
    field_simp
    linear_combination hz'

theorem fd_mob_eq {k l : SL2C} (h : mob k = mob l) : l = k ∨ l = -k := by
  set m : SL2C := l⁻¹ * k with hm
  have hS : {z : ℂ | k 1 0 * z + k 1 1 ≠ 0 ∧ l 1 0 * z + l 1 1 ≠ 0}.Infinite := by
    have hfin : {z : ℂ | k 1 0 * z + k 1 1 = 0 ∨ l 1 0 * z + l 1 1 = 0}.Finite :=
      (fd_denom_finite k).union (fd_denom_finite l)
    have : ({z : ℂ | k 1 0 * z + k 1 1 ≠ 0 ∧ l 1 0 * z + l 1 1 ≠ 0}) =
        Set.univ \ {z : ℂ | k 1 0 * z + k 1 1 = 0 ∨ l 1 0 * z + l 1 1 = 0} := by
      ext z; simp [not_or]
    rw [this]
    exact Set.infinite_univ.sdiff hfin
  have key : ∀ z, k 1 0 * z + k 1 1 ≠ 0 → l 1 0 * z + l 1 1 ≠ 0 →
      m 1 0 * z ^ 2 + (m 1 1 - m 0 0) * z + (-m 0 1) = 0 := by
    intro z hk hl
    have hkl : mob k z = mob l z := by rw [h]
    obtain ⟨hDi, hback⟩ := fd_inv_step l hl
    rw [← hkl] at hDi hback
    have hmul := fd_mob_mul (g := l⁻¹) (h := k) hk hDi
    have hmz : mob m z = z := by rw [hm, hmul.2, hback]
    have hDm : m 1 0 * z + m 1 1 ≠ 0 := by
      rw [hm, hmul.1]; exact mul_ne_zero hDi hk
    unfold mob at hmz
    rw [div_eq_iff hDm] at hmz
    linear_combination (-1 : ℂ) * hmz
  obtain ⟨s, hs, hcard⟩ := hS.exists_subset_card_eq 3
  obtain ⟨z1, z2, z3, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hcard
  have p1 := key z1 (hs (by simp)).1 (hs (by simp)).2
  have p2 := key z2 (hs (by simp)).1 (hs (by simp)).2
  have p3 := key z3 (hs (by simp)).1 (hs (by simp)).2
  obtain ⟨c10, c11, c01⟩ := fd_quad_zero h12 h13 h23 p1 p2 p3
  have hm10 : m 1 0 = 0 := c10
  have hm01 : m 0 1 = 0 := by simpa using c01
  have hm11 : m 1 1 = m 0 0 := by linear_combination c11 + (0 : ℂ) * c10
  have hdet := fd_det m
  rw [hm10, hm01, hm11] at hdet
  have hsq : m 0 0 * m 0 0 = 1 := by linear_combination hdet
  have : m 0 0 = 1 ∨ m 0 0 = -1 := mul_self_eq_one_iff.mp hsq
  have hkm : k = l * m := by rw [hm]; group
  rcases this with h1 | h1
  · left
    have : m = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hm10, hm01, hm11, h1]
    rw [hkm, this, mul_one]
  · right
    have : m = -1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hm10, hm01, hm11, h1]
    rw [hkm, this]
    simp

theorem fd_mob_neg (g : SL2C) : mob (-g) = mob g := by
  funext z
  unfold mob
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, neg_mul]
  rw [← neg_add, ← neg_add, neg_div_neg_eq]

theorem fd_measurable_mob (g : SL2C) : Measurable (mob g) := by
  unfold mob; fun_prop

theorem fd_mob_differentiableAt (h : SL2C) {w : ℂ} (hD : h 1 0 * w + h 1 1 ≠ 0) :
    DifferentiableAt ℂ (mob h) w := by
  unfold mob
  exact ((differentiableAt_const _ |>.mul differentiableAt_id).add (differentiableAt_const _)).div
    ((differentiableAt_const _ |>.mul differentiableAt_id).add (differentiableAt_const _)) hD

theorem fd_lintegral_image (h : SL2C) {s : Set ℂ} (hs : MeasurableSet s)
    (hgen : ∀ w ∈ s, h 1 0 * w + h 1 1 ≠ 0) (hinj : InjOn (mob h) s) (φ : ℂ → ℝ≥0∞) :
    ∫⁻ z in mob h '' s, φ z =
      ∫⁻ w in s, ENNReal.ofReal (‖deriv (mob h) w‖ ^ 2) * φ (mob h w) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (f' := fun x => (ContinuousLinearMap.toSpanSingleton ℂ (deriv (mob h) x)).restrictScalars ℝ)
    (fun x hx => ((fd_mob_differentiableAt h (hgen x hx)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
    hinj φ]
  refine setLIntegral_congr_fun hs fun w _ => ?_
  simp only [det_restrictScalars_toSpanSingleton]
  rw [abs_of_nonneg (sq_nonneg _)]

theorem isSU11_inv {g : SL2C} (hg : IsSU11 g) : IsSU11 g⁻¹ := by
  obtain ⟨e00, e01, e10, e11⟩ := fd_inv_entries g
  refine ⟨?_, ?_⟩
  · rw [e10, e01, hg.1]; simp
  · rw [e11, e00, hg.2]; simp

theorem fd_measurableSet_gen (h : SL2C) : MeasurableSet {w : ℂ | h 1 0 * w + h 1 1 ≠ 0} :=
  (measurableSet_eq_fun (by fun_prop) measurable_const).compl

theorem fd_inv_neg (k : SL2C) : (-k)⁻¹ = -k⁻¹ := by
  refine inv_eq_of_mul_eq_one_right ?_
  ext i j
  simp

/-- Hyperbolic density denominator under a finite source action. -/
theorem su11_one_sub_norm_mob (g : SL2C) (hg : IsSU11 g) (z : ℂ)
    (hz : g 1 0 * z + g 1 1 ≠ 0) :
    1 - ‖mob g z‖ ^ 2 = (1 - ‖z‖ ^ 2) / ‖g 1 0 * z + g 1 1‖ ^ 2 := by
  have hn : ‖g 1 0 * z + g 1 1‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
  rw [mob, norm_div, div_pow]
  calc
    _ = (‖g 1 0 * z + g 1 1‖ ^ 2 - ‖g 0 0 * z + g 0 1‖ ^ 2) /
        ‖g 1 0 * z + g 1 1‖ ^ 2 := by rw [sub_div, div_self hn]
    _ = _ := by rw [fd_su11_identity hg z]; ring

theorem rho_inv_jacobian {w : ℂ} (hw : w ≠ 0) :
    rho w⁻¹ * ‖deriv (fun z : ℂ => z⁻¹) w‖ ^ 2 = rho w := by
  rw [(hasDerivAt_inv hw).deriv]
  simp only [rho, norm_inv, norm_neg, norm_pow]
  field_simp [norm_ne_zero_iff.mpr hw]
  ring

end TakhtajanTeo
