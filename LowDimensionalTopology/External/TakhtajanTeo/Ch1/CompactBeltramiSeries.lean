/-
Adapted from the complete compact-coefficient series and directional-bound
proofs in TakhtajanTeo/Ch1/WRegFoundation.lean, together with
S1_5_Variational.vz_plane_solution_unique, from
xiaodaonaoyangyang-prog/takhtajan_teo_wp, commit
8f343944cb72613d5e5b76e23e6717ee06079637 (Apache-2.0).
The source's owner markers [W1], [W2], [W3], [W4] and its explicit series
attribution to 下属3 are retained. Original declaration names and complete
proofs are preserved; only module imports and deprecated conditional syntax
are adapted. The consumer is the actual local finite harmonic family.
-/
module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.CompactBeltramiOperators
public import LowDimensionalTopology.External.LiZhongQC.Ch02.S13_Representation
public import LowDimensionalTopology.External.LiZhongQC.Ch05.S21_UniversalTeichmuller

/-! # Compact smooth Beltrami coefficients: normalized Neumann series -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Complex Set MeasureTheory Metric Filter Topology
open scoped ENNReal ComplexConjugate Classical Real

namespace TakhtajanTeo
open LiZhongQC

/-- Uniqueness of the same normalized plane solution. -/
theorem vz_plane_solution_unique {m W V : ℂ → ℂ}
    (hW : IsNormalizedSolution W m) (hV : IsNormalizedSolution V m) : W = V := by
  apply thm13_5_uniqueness_plane hW.1 hV.1 hW.2.1 hV.2.1 ?_
    hW.2.2.1 hW.2.2.2.1 hV.2.2.1 hV.2.2.2.1
  filter_upwards [hW.2.2.2.2, hV.2.2.2.2] with z hw hv using hw.trans hv.symm

/-- (A3-S1) `[W4]` **C³ of a series from directional bounds, with parameter continuity.** Each term `g x n` is
smooth. Unit-direction derivatives of order `≤ 3` are bounded by a summable `u n`, uniformly for `x ∈ S`. The
`z`-iterated derivatives of each term are jointly continuous. Then the sum is `C³` in `z`, and its `z`-iterated
derivatives are jointly continuous on `S ×ˢ univ`. -/
theorem wr_tsum_contDiff {X : Type*} [TopologicalSpace X] {S : Set X} {g : X → ℕ → ℂ → ℂ}
    (hg : ∀ x n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g x n)) {u : ℕ → ℝ} (hu : Summable u)
    (h0 : ∀ x ∈ S, ∀ n z, ‖g x n z‖ ≤ u n)
    (h1 : ∀ x ∈ S, ∀ n z a, ‖a‖ ≤ 1 → ‖fderiv ℝ (g x n) z a‖ ≤ u n)
    (h2 : ∀ x ∈ S, ∀ n z a b, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      ‖fderiv ℝ (fun y => fderiv ℝ (g x n) y b) z a‖ ≤ u n)
    (h3 : ∀ x ∈ S, ∀ n z a b c, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖c‖ ≤ 1 →
      ‖fderiv ℝ (fun y => fderiv ℝ (fun w => fderiv ℝ (g x n) w c) y b) z a‖ ≤ u n)
    (hc : ∀ n, ∀ j ≤ 3, ContinuousOn (fun q : X × ℂ => iteratedFDeriv ℝ j (g q.1 n) q.2) (S ×ˢ univ)) :
    (∀ x ∈ S, ContDiff ℝ 3 (fun z => ∑' n, g x n z)) ∧
      ∀ j ≤ 3, ContinuousOn (fun q : X × ℂ => iteratedFDeriv ℝ j (fun z => ∑' n, g q.1 n z) q.2)
        (S ×ˢ univ) := by
  have hB : ∀ x ∈ S, ∀ n, ∀ k ≤ 3, ∀ z, ‖iteratedFDeriv ℝ k (g x n) z‖ ≤ u n := fun x hx n =>
    wr_iter_bound (hg x n) (h0 x hx n) (h1 x hx n) (h2 x hx n) (h3 x hx n)
  have hg3 : ∀ x n, ContDiff ℝ ((3 : ℕ∞) : WithTop ℕ∞) (g x n) := fun x n =>
    (hg x n).of_le (WithTop.coe_le_coe.mpr le_top)
  have hT : ∀ x ∈ S, ∀ k ≤ 3, iteratedFDeriv ℝ k (fun z => ∑' n, g x n z) =
      fun z => ∑' n, iteratedFDeriv ℝ k (g x n) z := fun x hx k hk =>
    iteratedFDeriv_tsum (N := 3) (v := fun _ n => u n) (hg3 x) (fun _ _ => hu)
      (fun k' n z hk' => hB x hx n k' (by exact_mod_cast hk') z) (by exact_mod_cast hk)
  refine ⟨fun x hx => ?_, fun j hj => ?_⟩
  · have h := contDiff_tsum (N := 3) (v := fun _ n => u n) (hg3 x) (fun _ _ => hu)
      (fun k n z hk => hB x hx n k (by exact_mod_cast hk) z)
    exact_mod_cast h
  · have he : EqOn (fun q : X × ℂ => iteratedFDeriv ℝ j (fun z => ∑' n, g q.1 n z) q.2)
        (fun q => ∑' n, iteratedFDeriv ℝ j (g q.1 n) q.2) (S ×ˢ univ) := by
      intro q hq
      show iteratedFDeriv ℝ j (fun z => ∑' n, g q.1 n z) q.2 = ∑' n, iteratedFDeriv ℝ j (g q.1 n) q.2
      rw [hT q.1 hq.1 j hj]
    refine ContinuousOn.congr ?_ he
    exact continuousOn_tsum (fun n => hc n j hj) hu (fun n q hq => hB q.1 hq.1 n j hj q.2)

/-- The Cauchy kernel against a `C_c^∞` function is integrable. -/
theorem wr_s2_kernel_int {c : ℂ → ℂ} (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) (hcc : HasCompactSupport c)
    (z : ℂ) : Integrable (fun ζ => c ζ / (ζ - z)) volume := by
  obtain ⟨R, hR⟩ := hcc.isCompact.isBounded.subset_closedBall 0
  have hsupp : ∀ w, max R 1 < ‖w‖ → c w = 0 := by
    intro w hw
    by_contra hne
    have := hR (subset_tsupport _ hne)
    rw [mem_closedBall, dist_zero_right] at this
    linarith [le_max_left R 1]
  exact integrable_cauchyT_kernel (p := 3) (by norm_num) (lt_of_lt_of_le one_pos (le_max_right R 1))
    (wr_memLp hc hcc 3) hsupp z

/-- `T` of a finite combination of `C_c^∞` functions. -/
theorem wr_s2_cauchyT_sum {ι : Type} (t : Finset ι) (a : ι → ℂ) (c : ι → ℂ → ℂ)
    (hc : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (c i) ∧ HasCompactSupport (c i)) :
    cauchyT (fun z => ∑ i ∈ t, a i * c i z) = fun z => ∑ i ∈ t, a i * cauchyT (c i) z := by
  funext z
  show -(1 / π : ℂ) * ∫ ζ, (∑ i ∈ t, a i * c i ζ) / (ζ - z) =
    ∑ i ∈ t, a i * (-(1 / π : ℂ) * ∫ ζ, c i ζ / (ζ - z))
  have hint : ∀ i ∈ t, Integrable (fun ζ => a i * c i ζ / (ζ - z)) volume := fun i _ => by
    have := (wr_s2_kernel_int (hc i).1 (hc i).2 z).const_mul (a i)
    refine this.congr (Eventually.of_forall fun ζ => ?_)
    show a i * (c i ζ / (ζ - z)) = a i * c i ζ / (ζ - z)
    ring
  have hsum : (fun ζ => (∑ i ∈ t, a i * c i ζ) / (ζ - z)) = fun ζ => ∑ i ∈ t, a i * c i ζ / (ζ - z) := by
    funext ζ
    rw [Finset.sum_div]
  rw [hsum, integral_finsetSum t hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ∫ ζ, a i * c i ζ / (ζ - z) = a i * ∫ ζ, c i ζ / (ζ - z) := by
    rw [← integral_const_mul]
    congr 1
    funext ζ
    ring
  rw [this]
  ring

/-- `H` of a finite combination of `C_c^∞` functions (and the combination is `C_c^∞`). -/
theorem wr_s2_hS_sum {ι : Type} (t : Finset ι) (a : ι → ℂ) (c : ι → ℂ → ℂ)
    (hc : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (c i) ∧ HasCompactSupport (c i)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => ∑ i ∈ t, a i * c i z) ∧
      HasCompactSupport (fun z => ∑ i ∈ t, a i * c i z) ∧
      hilbertHSmooth (fun z => ∑ i ∈ t, a i * c i z) = fun z => ∑ i ∈ t, a i * hilbertHSmooth (c i) z := by
  induction t using Finset.induction_on with
  | empty =>
    have h0 := hilbertHSmooth_smul 0 (φ := fun _ => (0 : ℂ)) contDiff_const HasCompactSupport.zero
    simp only [zero_mul] at h0
    simp only [Finset.sum_empty]
    exact ⟨contDiff_const, HasCompactSupport.zero, h0⟩
  | insert i t hi ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    have hm1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => a i * c i z) := contDiff_const.mul (hc i).1
    have hm2 : HasCompactSupport (fun z => a i * c i z) := (hc i).2.mul_left
    simp only [Finset.sum_insert hi]
    refine ⟨hm1.add ih1, hm2.add ih2, ?_⟩
    rw [hilbertHSmooth_add hm1 hm2 ih1 ih2, hilbertHSmooth_smul (a i) (hc i).1 (hc i).2, ih3]

/-- `ν_P = P.1 ν₁ + P.2 ν₂` with real coefficients `Re Pₖ`, `Im Pₖ` and `C_c^∞` functions `νₖ`, `i νₖ`. -/
theorem wr_s2_nu (ν₁ ν₂ : ℂ → ℂ) (P : ℂ × ℂ) (z : ℂ) :
    P.1 * ν₁ z + P.2 * ν₂ z = ∑ b : Bool × Bool,
      ((cond b.2 (cond b.1 P.1 P.2).re (cond b.1 P.1 P.2).im : ℝ) : ℂ) * (cond b.2 1 I * cond b.1 (ν₁ z) (ν₂ z)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [cond]
  conv_lhs => rw [← Complex.re_add_im P.1, ← Complex.re_add_im P.2]
  ring

/-- The Neumann term `s P n` is a finite combination `Σ aᵢ(P) cᵢ` with continuous real `aᵢ` and `C_c^∞` `cᵢ`. -/
theorem wr_s2_rep {ν₁ ν₂ : ℂ → ℂ} (h₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ν₁) (hc₁ : HasCompactSupport ν₁)
    (h₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ν₂) (hc₂ : HasCompactSupport ν₂) {s : ℂ × ℂ → ℕ → ℂ → ℂ}
    (hs0 : ∀ P, s P 0 = fun z => P.1 * ν₁ z + P.2 * ν₂ z)
    (hs : ∀ P n, s P (n + 1) = fun z => (P.1 * ν₁ z + P.2 * ν₂ z) * hilbertHSmooth (s P n) z) (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℂ × ℂ → ℝ) (c : ι → ℂ → ℂ), (∀ i, Continuous (a i)) ∧
      (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (c i) ∧ HasCompactSupport (c i)) ∧
      ∀ P, s P n = fun z => ∑ i, (a i P : ℂ) * c i z := by
  have he : ∀ b : Bool × Bool, Continuous fun P : ℂ × ℂ => cond b.2 (cond b.1 P.1 P.2).re (cond b.1 P.1 P.2).im := by
    rintro ⟨b1, b2⟩
    cases b1 <;> cases b2
    · exact Complex.continuous_im.comp continuous_snd
    · exact Complex.continuous_re.comp continuous_snd
    · exact Complex.continuous_im.comp continuous_fst
    · exact Complex.continuous_re.comp continuous_fst
  have hd : ∀ b : Bool × Bool, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => cond b.2 1 I * cond b.1 (ν₁ z) (ν₂ z)) ∧
      HasCompactSupport (fun z => cond b.2 1 I * cond b.1 (ν₁ z) (ν₂ z)) := by
    rintro ⟨b1, b2⟩
    cases b1
    · exact ⟨contDiff_const.mul h₂, hc₂.mul_left⟩
    · exact ⟨contDiff_const.mul h₁, hc₁.mul_left⟩
  induction n with
  | zero =>
    refine ⟨Bool × Bool, inferInstance, fun b P => cond b.2 (cond b.1 P.1 P.2).re (cond b.1 P.1 P.2).im,
      fun b z => cond b.2 1 I * cond b.1 (ν₁ z) (ν₂ z), he, hd, fun P => ?_⟩
    rw [hs0 P]
    funext z
    exact wr_s2_nu ν₁ ν₂ P z
  | succ n ih =>
    obtain ⟨ι, hι, a, c, ha, hc, hrep⟩ := ih
    refine ⟨(Bool × Bool) × ι, inferInstance,
      fun bi P => cond bi.1.2 (cond bi.1.1 P.1 P.2).re (cond bi.1.1 P.1 P.2).im * a bi.2 P,
      fun bi z => (cond bi.1.2 1 I * cond bi.1.1 (ν₁ z) (ν₂ z)) * hilbertHSmooth (c bi.2) z, ?_, ?_, ?_⟩
    · rintro ⟨b, i⟩
      exact (he b).mul (ha i)
    · rintro ⟨b, i⟩
      exact wr_mul_hS_smooth (hd b).1 (hd b).2 (hc i).1 (hc i).2
    · intro P
      rw [hs P n, hrep P, (wr_s2_hS_sum Finset.univ (fun i => (a i P : ℂ)) c hc).2.2]
      funext z
      rw [wr_s2_nu ν₁ ν₂ P z, Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
      apply Finset.sum_congr rfl
      rintro ⟨b, i⟩ _
      push_cast
      ring

/-- (A3-S2) `[W2]` **Continuity of each Neumann term in the parameter.** For the two-parameter coefficient
`ν_P = P.1 ν₁ + P.2 ν₂` (`C_c^∞`), the `n`-th smooth Neumann term `s P n` is a polynomial in `P` with `C_c^∞`
coefficients. Hence the `z`-iterated derivatives of `cauchyT (s P n)` are jointly continuous in `(P, z)`. -/
theorem wr_iter_term_cont {ν₁ ν₂ : ℂ → ℂ} (h₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ν₁) (hc₁ : HasCompactSupport ν₁)
    (h₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ν₂) (hc₂ : HasCompactSupport ν₂) {s : ℂ × ℂ → ℕ → ℂ → ℂ}
    (hs0 : ∀ P, s P 0 = fun z => P.1 * ν₁ z + P.2 * ν₂ z)
    (hs : ∀ P n, s P (n + 1) = fun z => (P.1 * ν₁ z + P.2 * ν₂ z) * hilbertHSmooth (s P n) z) (n j : ℕ) :
    Continuous (fun q : (ℂ × ℂ) × ℂ => iteratedFDeriv ℝ j (cauchyT (s q.1 n)) q.2) := by
  obtain ⟨ι, hι, a, c, ha, hc, hrep⟩ := wr_s2_rep h₁ hc₁ h₂ hc₂ hs0 hs n
  have hT : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cauchyT (c i)) := fun i =>
    wr_cauchyT_contDiff_top (hc i).1 (hc i).2
  have hTj : ∀ i, ContDiff ℝ j (cauchyT (c i)) := fun i => (hT i).of_le (by exact_mod_cast le_top)
  have key : ∀ q : (ℂ × ℂ) × ℂ, iteratedFDeriv ℝ j (cauchyT (s q.1 n)) q.2 =
      ∑ i, a i q.1 • iteratedFDeriv ℝ j (cauchyT (c i)) q.2 := by
    intro q
    rw [hrep q.1, wr_s2_cauchyT_sum Finset.univ (fun i => (a i q.1 : ℂ)) c hc]
    have hfun : (fun z => ∑ i, (a i q.1 : ℂ) * cauchyT (c i) z) = ∑ i, fun z => a i q.1 • cauchyT (c i) z := by
      funext z
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.real_smul]
    rw [hfun, iteratedFDeriv_sum_apply fun i _ => ((hTj i).const_smul (a i q.1)).contDiffAt]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact iteratedFDeriv_const_smul_apply' (hTj i).contDiffAt
  rw [show (fun q : (ℂ × ℂ) × ℂ => iteratedFDeriv ℝ j (cauchyT (s q.1 n)) q.2) =
    fun q => ∑ i, a i q.1 • iteratedFDeriv ℝ j (cauchyT (c i)) q.2 from funext key]
  refine continuous_finsetSum _ fun i _ => ((ha i).comp continuous_fst).smul ?_
  exact ((hT i).continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp continuous_snd
/-! ### Series representation of the normalized solution (下属3) -/

/-- A `C_c^∞` coefficient with `sup |ν| ≤ k` is a compactly supported Beltrami coefficient. -/
theorem wr_compactBeltrami {ν : ℂ → ℂ} (hν : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ν) (hνc : HasCompactSupport ν)
    {k : ℝ} (hνk : ∀ z, ‖ν z‖ ≤ k) : IsCompactBeltramiCoeff ν k := by
  refine ⟨⟨hν.continuous.aestronglyMeasurable, Eventually.of_forall hνk⟩, ?_⟩
  obtain ⟨R, hR⟩ := hνc.isCompact.isBounded.subset_closedBall 0
  refine ⟨R, fun z hz => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
  have := mem_closedBall_zero_iff.mp (hR h)
  linarith

/-- A sequence with `‖x n‖ ≤ C rⁿ`, `r < 1`, is summable. -/
theorem wr_summable_geom {x : ℕ → ℂ} {C r : ℝ} (hr : r < 1) (h : ∀ n, ‖x n‖ ≤ C * r ^ n) : Summable x := by
  by_cases hr0 : 0 ≤ r
  · exact Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr).mul_left C) h
  · -- `r < 0`: the bounds at `n = 0, 1` force `C = 0`, hence `x = 0`
    have h0 := h 0
    have h1 := h 1
    simp only [pow_zero, mul_one, pow_one] at h0 h1
    have hC : C = 0 := by
      have a := norm_nonneg (x 0)
      have b := norm_nonneg (x 1)
      nlinarith
    have hx : x = 0 := by
      funext n
      have := h n
      rw [hC, zero_mul] at this
      exact norm_le_zero_iff.mp this
    rw [hx]
    exact summable_zero

/-- Normalization at `0, 1` of a q.c. plane homeomorphism `w` with dilatation `ν` gives `f_ν`. -/
theorem wr_ns_eq_affine {ν w : ℂ → ℂ} {K : ℝ} (hw : IsKQC w univ K) (hws : ∃ e : ℂ ≃ₜ ℂ, ⇑e = w)
    (hdil : ∀ᵐ z, complexDilatation w z = ν z) :
    w 1 - w 0 ≠ 0 ∧ normalizedSolution ν = fun z => (w z - w 0) / (w 1 - w 0) := by
  obtain ⟨e, he⟩ := hws
  have hne : w 1 - w 0 ≠ 0 := by
    intro h
    have h' : e 1 = e 0 := by rw [he]; exact sub_eq_zero.mp h
    exact one_ne_zero (e.injective h')
  set g : ℂ → ℂ := fun u => (u - w 0) / (w 1 - w 0) with hgd
  have hgc : IsConformalOnto g univ (g '' univ) := by
    refine ⟨fun u _ => ((differentiableAt_id.sub_const _).div_const _).differentiableWithinAt, ?_, rfl⟩
    intro a _ b _ hab
    have := (div_left_inj₀ hne).mp hab
    exact sub_left_inj.mp this
  have hgK : IsKQC g univ 1 := isKQC_one_of_conformal isOpen_univ hgc
  have hF : IsNormalizedSolution (g ∘ w) ν := by
    refine ⟨⟨K * 1, thm7_1_comp hw hgK (subset_univ _)⟩, ?_, ?_, ?_, ?_⟩
    · rw [image_comp, show w '' univ = univ by rw [← he, image_univ, e.surjective.range_eq]]
      apply eq_univ_of_forall
      intro v
      refine ⟨v * (w 1 - w 0) + w 0, mem_univ _, ?_⟩
      show (v * (w 1 - w 0) + w 0 - w 0) / (w 1 - w 0) = v
      rw [add_sub_cancel_right, mul_div_cancel_right₀ _ hne]
    · show (w 0 - w 0) / (w 1 - w 0) = 0
      rw [sub_self, zero_div]
    · show (w 1 - w 0) / (w 1 - w 0) = 1
      exact div_self hne
    · filter_upwards [hdil] with z hz
      rw [← hz]
      exact nxE_complexDilatation_affine hne z
  refine ⟨hne, ?_⟩
  show (if h : ∃ f : ℂ → ℂ, IsNormalizedSolution f ν then h.choose else id) = g ∘ w
  have hex : ∃ f : ℂ → ℂ, IsNormalizedSolution f ν := ⟨_, hF⟩
  rw [dite_eq_left hex]
  exact vz_plane_solution_unique hex.choose_spec hF

/-- (A3-S3) `[W3]` **Series representation of the normalized solution** for a `C_c^∞` coefficient with
`sup |ν| ≤ k < 1`. Here `s n` are the smooth Neumann terms (`s 0 = ν`, `s (n+1) = ν · H_smooth(s n)`). The
proof goes through `thm13_1_representation`; `beltramiIter ν n` is a.e. equal to `s n`, by
`hilbertH_eq_ae_smooth` and `hilbertH_congr_ae`. Then `thm12_1`/`thm12_2` and the normalization at `0, 1`. -/
theorem wr_ns_series {ν : ℂ → ℂ} (hν : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ν) (hνc : HasCompactSupport ν)
    {k : ℝ} (hk0 : 0 ≤ k) (hk : k < 1) (hνk : ∀ z, ‖ν z‖ ≤ k) {s : ℕ → ℂ → ℂ} (hs0 : s 0 = ν)
    (hs : ∀ n, s (n + 1) = fun z => ν z * hilbertHSmooth (s n) z) :
    (∀ z, Summable fun n => cauchyT (s n) z) ∧
      (1 + ∑' n, cauchyT (s n) 1) - ∑' n, cauchyT (s n) 0 ≠ 0 ∧
      normalizedSolution ν = fun z =>
        ((z + ∑' n, cauchyT (s n) z) - ∑' n, cauchyT (s n) 0) /
          ((1 + ∑' n, cauchyT (s n) 1) - ∑' n, cauchyT (s n) 0) := by
  have hcb := wr_compactBeltrami hν hνc hνk
  obtain ⟨p, hp, hkp, ω, hω, hsol, hgen, -⟩ := thm12_1 hk0 hk hcb
  obtain ⟨⟨C, r, hr, hbd⟩, hconv⟩ := thm13_1_representation hk0 hk hcb hp hkp hω hsol
  -- the `L^p` Neumann iterates are a.e. the smooth ones
  have hae : ∀ n, beltramiIter ν n =ᵐ[volume] s n := by
    intro n
    induction n with
    | zero =>
      rw [hs0]
      rfl
    | succ n ih =>
      obtain ⟨hsm, hsc⟩ := wr_iter_smooth hν hνc hs0 hs n
      have h1 : hilbertH (beltramiIter ν n) = hilbertH (s n) := hilbertH_congr_ae ih
      rw [rep_beltramiIter_succ, hs n, h1]
      filter_upwards [hilbertH_eq_ae_smooth hsm hsc] with z hz
      rw [hz]
  have hiter : ∀ n, cauchyT (beltramiIter ν n) = cauchyT (s n) := fun n => cauchyT_congr_ae (hae n)
  have hsum : ∀ z, Summable fun n => cauchyT (s n) z := fun z =>
    wr_summable_geom hr (fun n => by rw [← hiter n]; exact hbd n z)
  have htsum : ∀ z, ∑' n, cauchyT (s n) z = cauchyT ω z := by
    intro z
    have h1 : Tendsto (fun N => ∑ n ∈ Finset.range N, cauchyT (s n) z) atTop (𝓝 (cauchyT ω z)) := by
      have h := (hconv.tendsto_at z).sub_const z
      simp only [add_sub_cancel_left, hiter] at h
      exact h
    exact tendsto_nhds_unique (hsum z).hasSum.tendsto_sum_nat h1
  obtain ⟨hkqc, e, he⟩ := thm12_1_isKQC hk0 hk hcb hp hkp hω hsol
  obtain ⟨hne, hN⟩ := wr_ns_eq_affine hkqc ⟨e, he⟩ (t2_complexDilatation_ae hkqc hp hgen)
  simp only [zero_add] at hne hN
  refine ⟨hsum, ?_, ?_⟩
  · rw [htsum, htsum]
    exact hne
  · rw [hN]
    funext z
    rw [htsum, htsum, htsum]

/-- `∂_a` of a complex linear combination. -/
theorem wr_D_lin {f g : ℂ → ℂ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (c d a : ℂ) :
    (fun z => fderiv ℝ (fun z => c * f z + d * g z) z a) = fun z => c * fderiv ℝ f z a + d * fderiv ℝ g z a := by
  funext z
  have h : HasFDerivAt (fun z => c * f z + d * g z) (c • fderiv ℝ f z + d • fderiv ℝ g z) z :=
    ((hf.differentiable (by simp) z).hasFDerivAt.const_mul c).add
      ((hg.differentiable (by simp) z).hasFDerivAt.const_mul d)
  rw [h.fderiv]
  simp

/-- Real `L^p` norm of a function dominated pointwise by an `L^p` function. -/
theorem wr_norm_mono {p : ℝ} {f : ℂ → ℂ} {g : ℂ → ℝ} (hf : Continuous f) (hg : MemLp g (ENNReal.ofReal p))
    (h : ∀ z, ‖f z‖ ≤ g z) :
    (eLpNorm f (ENNReal.ofReal p)).toReal ≤ (eLpNorm g (ENNReal.ofReal p)).toReal := by
  have hle : eLpNorm f (ENNReal.ofReal p) ≤ eLpNorm g (ENNReal.ofReal p) :=
    eLpNorm_mono_real hf.aestronglyMeasurable h
  exact ENNReal.toReal_mono hg.eLpNorm_ne_top hle

/-- The innermost direction decomposes along `1, I`. -/
theorem wr_D_basis (f : ℂ → ℂ) (c : ℂ) :
    (fun z => fderiv ℝ f z c) = fun z => (c.re : ℂ) * fderiv ℝ f z 1 + (c.im : ℂ) * fderiv ℝ f z I := by
  funext z
  have hc : c = c.re • (1 : ℂ) + c.im • I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hc]
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

/-- `‖x.re · u + x.im · v‖ ≤ ‖u‖ + ‖v‖` for `‖x‖ ≤ 1`. -/
theorem wr_reim_le {x : ℂ} (hx : ‖x‖ ≤ 1) (u v : ℂ) : ‖(x.re : ℂ) * u + (x.im : ℂ) * v‖ ≤ ‖u‖ + ‖v‖ := by
  have hre : ‖(x.re : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact (Complex.abs_re_le_norm x).trans hx
  have him : ‖(x.im : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact (Complex.abs_im_le_norm x).trans hx
  calc ‖(x.re : ℂ) * u + (x.im : ℂ) * v‖ ≤ ‖(x.re : ℂ)‖ * ‖u‖ + ‖(x.im : ℂ)‖ * ‖v‖ := by
        rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
    _ ≤ ‖u‖ + ‖v‖ := by nlinarith [norm_nonneg u, norm_nonneg v, norm_nonneg (x.re : ℂ), norm_nonneg (x.im : ℂ)]

/-- Outer direction: `‖∂_a h‖ ≤ ‖∂_1 h‖ + ‖∂_I h‖`. -/
theorem wr_D_le1 (h : ℂ → ℂ) {a : ℂ} (ha : ‖a‖ ≤ 1) (z : ℂ) :
    ‖fderiv ℝ h z a‖ ≤ ‖fderiv ℝ h z 1‖ + ‖fderiv ℝ h z I‖ := by
  have e := congrFun (wr_D_basis h a) z
  beta_reduce at e
  rw [e]
  exact wr_reim_le ha _ _

/-- Middle direction: `‖∂_e ∂_b g‖ ≤ ‖∂_e ∂_1 g‖ + ‖∂_e ∂_I g‖`. -/
theorem wr_D_mid {g : ℂ → ℂ} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) {b : ℂ} (hb : ‖b‖ ≤ 1) (e z : ℂ) :
    ‖fderiv ℝ (fun z => fderiv ℝ g z b) z e‖ ≤
      ‖fderiv ℝ (fun z => fderiv ℝ g z 1) z e‖ + ‖fderiv ℝ (fun z => fderiv ℝ g z I) z e‖ := by
  have l := congrFun (wr_D_lin (wr_fderiv_apply_contDiff_top hg 1) (wr_fderiv_apply_contDiff_top hg I)
    (b.re : ℂ) (b.im : ℂ) e) z
  beta_reduce at l
  rw [wr_D_basis g b, l]
  exact wr_reim_le hb _ _

/-- Inner direction: `‖∂_e ∂_e' ∂_c f‖ ≤ ‖∂_e ∂_e' ∂_1 f‖ + ‖∂_e ∂_e' ∂_I f‖`. -/
theorem wr_D_inner {f : ℂ → ℂ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) {c : ℂ} (hc : ‖c‖ ≤ 1) (e e' z : ℂ) :
    ‖fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ f z c) z e') z e‖ ≤
      ‖fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ f z 1) z e') z e‖ +
        ‖fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ f z I) z e') z e‖ := by
  have g1 := wr_fderiv_apply_contDiff_top hf 1
  have gI := wr_fderiv_apply_contDiff_top hf I
  have l1 := wr_D_lin g1 gI (c.re : ℂ) (c.im : ℂ) e'
  have l2 := congrFun (wr_D_lin (wr_fderiv_apply_contDiff_top g1 e') (wr_fderiv_apply_contDiff_top gI e')
    (c.re : ℂ) (c.im : ℂ) e) z
  beta_reduce at l2
  rw [wr_D_basis f c, l1, l2]
  exact wr_reim_le hc _ _

/-- A `C_c^∞` function is bounded. -/
theorem wr_sc_bound {g : ℂ → ℂ} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧ HasCompactSupport g) :
    ∃ C, 0 ≤ C ∧ ∀ z, ‖g z‖ ≤ C := by
  obtain ⟨C, hC⟩ := hg.1.continuous.bounded_above_of_compact_support hg.2
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

/-- Uniform bounds (sup and `L^p`) for the directional derivatives of order `≤ 3`, over unit directions, of a
`C_c^∞` function. -/
theorem wr_word_bounds {f : ℂ → ℂ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hfc : HasCompactSupport f)
    (p : ℝ) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ a b c : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖c‖ ≤ 1 →
      (∀ z, ‖fderiv ℝ f z a‖ ≤ β ∧ ‖fderiv ℝ (fun z => fderiv ℝ f z b) z a‖ ≤ β ∧
        ‖fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ f z c) z b) z a‖ ≤ β) ∧
      (eLpNorm f (ENNReal.ofReal p)).toReal ≤ β ∧
      (eLpNorm (fun z => fderiv ℝ f z a) (ENNReal.ofReal p)).toReal ≤ β ∧
      (eLpNorm (fun z => fderiv ℝ (fun z => fderiv ℝ f z b) z a) (ENNReal.ofReal p)).toReal ≤ β ∧
      (eLpNorm (fun z => fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ f z c) z b) z a)
        (ENNReal.ofReal p)).toReal ≤ β := by
  have S : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f := ⟨hf, hfc⟩
  -- order 1 basis functions
  set d1 := fun z => fderiv ℝ f z 1 with hd1
  set dI := fun z => fderiv ℝ f z I with hdI
  have S1 := wr_D_sc S 1
  have SI := wr_D_sc S I
  -- order 2
  have S11 := wr_D_sc S1 1
  have SI1 := wr_D_sc S1 I
  have S1I := wr_D_sc SI 1
  have SII := wr_D_sc SI I
  -- order 3
  have S111 := wr_D_sc S11 1
  have SI11 := wr_D_sc S11 I
  have S1I1 := wr_D_sc SI1 1
  have SII1 := wr_D_sc SI1 I
  have S11I := wr_D_sc S1I 1
  have SI1I := wr_D_sc S1I I
  have S1II := wr_D_sc SII 1
  have SIII := wr_D_sc SII I
  -- dominating functions
  set g1 : ℂ → ℝ := fun z => ‖fderiv ℝ f z 1‖ + ‖fderiv ℝ f z I‖ with hg1
  set g2 : ℂ → ℝ := fun z =>
    ‖fderiv ℝ (fun z => fderiv ℝ f z 1) z 1‖ + ‖fderiv ℝ (fun z => fderiv ℝ f z I) z 1‖ +
      (‖fderiv ℝ (fun z => fderiv ℝ f z 1) z I‖ + ‖fderiv ℝ (fun z => fderiv ℝ f z I) z I‖) with hg2
  set g3 : ℂ → ℝ := fun z =>
    ‖fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ f z 1) z 1) z 1‖ +
        ‖fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ f z I) z 1) z 1‖ +
      (‖fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ f z 1) z I) z 1‖ +
        ‖fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ f z I) z I) z 1‖) +
      (‖fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ f z 1) z 1) z I‖ +
          ‖fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ f z I) z 1) z I‖ +
        (‖fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ f z 1) z I) z I‖ +
          ‖fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ f z I) z I) z I‖)) with hg3
  have P1 : ∀ a, ‖a‖ ≤ 1 → ∀ z, ‖fderiv ℝ f z a‖ ≤ g1 z := fun a ha z => wr_D_le1 f ha z
  have P2 : ∀ a b, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ∀ z, ‖fderiv ℝ (fun z => fderiv ℝ f z b) z a‖ ≤ g2 z := by
    intro a b ha hb z
    have h1 := wr_D_le1 (fun z => fderiv ℝ f z b) ha z
    have h2 := wr_D_mid hf hb 1 z
    have h3 := wr_D_mid hf hb I z
    simp only [hg2]
    linarith
  have P3 : ∀ a b c, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖c‖ ≤ 1 → ∀ z,
      ‖fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ f z c) z b) z a‖ ≤ g3 z := by
    intro a b c ha hb hc z
    have h1 := wr_D_le1 (fun z => fderiv ℝ (fun z => fderiv ℝ f z c) z b) ha z
    have hcs := wr_fderiv_apply_contDiff_top hf c
    have m1 := wr_D_mid hcs hb 1 z
    have m2 := wr_D_mid hcs hb I z
    have i1 := wr_D_inner hf hc 1 1 z
    have i2 := wr_D_inner hf hc 1 I z
    have i3 := wr_D_inner hf hc I 1 z
    have i4 := wr_D_inner hf hc I I z
    simp only [hg3]
    linarith
  have hc1 : Continuous g1 := (S1.1.continuous.norm.add SI.1.continuous.norm)
  have hc2 : Continuous g2 :=
    (S11.1.continuous.norm.add S1I.1.continuous.norm).add (SI1.1.continuous.norm.add SII.1.continuous.norm)
  have hc3 : Continuous g3 :=
    ((S111.1.continuous.norm.add S11I.1.continuous.norm).add (S1I1.1.continuous.norm.add S1II.1.continuous.norm)).add
      ((SI11.1.continuous.norm.add SI1I.1.continuous.norm).add (SII1.1.continuous.norm.add SIII.1.continuous.norm))
  have hs1 : HasCompactSupport g1 := S1.2.norm.add SI.2.norm
  have hs2 : HasCompactSupport g2 := (S11.2.norm.add S1I.2.norm).add (SI1.2.norm.add SII.2.norm)
  have hs3 : HasCompactSupport g3 :=
    ((S111.2.norm.add S11I.2.norm).add (S1I1.2.norm.add S1II.2.norm)).add
      ((SI11.2.norm.add SI1I.2.norm).add (SII1.2.norm.add SIII.2.norm))
  obtain ⟨C1, hC1⟩ := hc1.bounded_above_of_compact_support hs1
  obtain ⟨C2, hC2⟩ := hc2.bounded_above_of_compact_support hs2
  obtain ⟨C3, hC3⟩ := hc3.bounded_above_of_compact_support hs3
  have hC1' : ∀ z, g1 z ≤ C1 := fun z => (Real.le_norm_self _).trans (hC1 z)
  have hC2' : ∀ z, g2 z ≤ C2 := fun z => (Real.le_norm_self _).trans (hC2 z)
  have hC3' : ∀ z, g3 z ≤ C3 := fun z => (Real.le_norm_self _).trans (hC3 z)
  have hC1n : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0)
  have hC2n : 0 ≤ C2 := (norm_nonneg _).trans (hC2 0)
  have hC3n : 0 ≤ C3 := (norm_nonneg _).trans (hC3 0)
  have m1 : MemLp g1 (ENNReal.ofReal p) := hc1.memLp_of_hasCompactSupport hs1
  have m2 : MemLp g2 (ENNReal.ofReal p) := hc2.memLp_of_hasCompactSupport hs2
  have m3 : MemLp g3 (ENNReal.ofReal p) := hc3.memLp_of_hasCompactSupport hs3
  obtain ⟨N0, hN0, hN0e⟩ : ∃ N, 0 ≤ N ∧ (eLpNorm f (ENNReal.ofReal p)).toReal = N :=
    ⟨_, ENNReal.toReal_nonneg, rfl⟩
  obtain ⟨N1, hN1, hN1e⟩ : ∃ N, 0 ≤ N ∧ (eLpNorm g1 (ENNReal.ofReal p)).toReal = N :=
    ⟨_, ENNReal.toReal_nonneg, rfl⟩
  obtain ⟨N2, hN2, hN2e⟩ : ∃ N, 0 ≤ N ∧ (eLpNorm g2 (ENNReal.ofReal p)).toReal = N :=
    ⟨_, ENNReal.toReal_nonneg, rfl⟩
  obtain ⟨N3, hN3, hN3e⟩ : ∃ N, 0 ≤ N ∧ (eLpNorm g3 (ENNReal.ofReal p)).toReal = N :=
    ⟨_, ENNReal.toReal_nonneg, rfl⟩
  refine ⟨C1 + C2 + C3 + N0 + N1 + N2 + N3, by linarith, fun a b c ha hb hc => ?_⟩
  have q1 := wr_norm_mono (wr_D_sc S a).1.continuous m1 (P1 a ha)
  have q2 := wr_norm_mono (wr_D_sc (wr_D_sc S b) a).1.continuous m2 (P2 a b ha hb)
  have q3 := wr_norm_mono (wr_D_sc (wr_D_sc (wr_D_sc S c) b) a).1.continuous m3 (P3 a b c ha hb hc)
  rw [hN1e] at q1
  rw [hN2e] at q2
  rw [hN3e] at q3
  refine ⟨fun z => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have := (P1 a ha z).trans (hC1' z); linarith
  · have := (P2 a b ha hb z).trans (hC2' z); linarith
  · have := (P3 a b c ha hb hc z).trans (hC3' z); linarith
  · rw [hN0e]; linarith
  · linarith
  · linarith
  · linarith

/-- Directional derivatives of `T g` are `T` of the directional derivatives. -/
theorem wr_D_cauchyT {g : ℂ → ℂ} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hgc : HasCompactSupport g) (a : ℂ) :
    (fun z => fderiv ℝ (cauchyT g) z a) = cauchyT (fun z => fderiv ℝ g z a) := by
  funext z
  exact fderiv_cauchyT_apply (hg.of_le (by simp)) hgc z a

/-- `‖c X + d Y‖_p ≤ |c| ‖X‖_p + |d| ‖Y‖_p`. -/
theorem wr_norm_lin {p : ℝ} (hp : 1 ≤ p) {X Y : ℂ → ℂ} (hX : MemLp X (ENNReal.ofReal p))
    (hY : MemLp Y (ENNReal.ofReal p)) (c d : ℂ) :
    (eLpNorm (fun z => c * X z + d * Y z) (ENNReal.ofReal p)).toReal ≤
      ‖c‖ * (eLpNorm X (ENNReal.ofReal p)).toReal + ‖d‖ * (eLpNorm Y (ENNReal.ofReal p)).toReal := by
  have ec : eLpNorm (fun z => c * X z) (ENNReal.ofReal p) = ‖c‖ₑ * eLpNorm X (ENNReal.ofReal p) :=
    eLpNorm_const_smul c X _ _
  have ed : eLpNorm (fun z => d * Y z) (ENNReal.ofReal p) = ‖d‖ₑ * eLpNorm Y (ENNReal.ofReal p) :=
    eLpNorm_const_smul d Y _ _
  have mc : MemLp (fun z => c * X z) (ENNReal.ofReal p) := by
    show eLpNorm (fun z => c * X z) (ENNReal.ofReal p) < ⊤
    rw [ec]; exact ENNReal.mul_lt_top eNorm_lt_top hX
  have md : MemLp (fun z => d * Y z) (ENNReal.ofReal p) := by
    show eLpNorm (fun z => d * Y z) (ENNReal.ofReal p) < ⊤
    rw [ed]; exact ENNReal.mul_lt_top eNorm_lt_top hY
  have h := wr_norm_add_le hp mc md
  rw [ec, ed, ENNReal.toReal_mul, ENNReal.toReal_mul, show ‖c‖ₑ.toReal = ‖c‖ by simp,
    show ‖d‖ₑ.toReal = ‖d‖ by simp] at h
  exact h

end TakhtajanTeo
