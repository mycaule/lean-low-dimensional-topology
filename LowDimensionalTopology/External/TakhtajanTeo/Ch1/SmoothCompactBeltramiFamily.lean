/-
Adapted from the complete smooth compact-family proof block in
TakhtajanTeo/Ch1/WRegFoundation.lean, xiaodaonaoyangyang-prog/takhtajan_teo_wp,
commit 8f343944cb72613d5e5b76e23e6717ee06079637 (Apache-2.0).
The source's [W1] attribution to 下属1 is retained, together with all seven
original declaration names and complete proofs. Only the module boundary is
adapted. This is the compact-cutoff dependency of the actual finite harmonic
family's local spatial regularity; it adds no premise to that target.
-/
module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.CompactBeltramiSeries

/-! # Smooth compact Beltrami families and continuous spatial derivatives -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Complex Set MeasureTheory Metric Filter Topology
open scoped ENNReal ComplexConjugate Classical Real

namespace TakhtajanTeo
open LiZhongQC

/-- Word bounds for a linear combination `c ν₁ + d ν₂`. -/
theorem wr_lin_bounds {ν₁ ν₂ : ℂ → ℂ} (h₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ν₁) (hc₁ : HasCompactSupport ν₁)
    (h₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ν₂) (hc₂ : HasCompactSupport ν₂) {p β₁ β₂ R : ℝ} (hp : 1 ≤ p)
    (hb₁ : ∀ a b c : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖c‖ ≤ 1 →
      (∀ z, ‖fderiv ℝ ν₁ z a‖ ≤ β₁ ∧ ‖fderiv ℝ (fun z => fderiv ℝ ν₁ z b) z a‖ ≤ β₁ ∧
        ‖fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ ν₁ z c) z b) z a‖ ≤ β₁) ∧
      (eLpNorm ν₁ (ENNReal.ofReal p)).toReal ≤ β₁ ∧
      (eLpNorm (fun z => fderiv ℝ ν₁ z a) (ENNReal.ofReal p)).toReal ≤ β₁ ∧
      (eLpNorm (fun z => fderiv ℝ (fun z => fderiv ℝ ν₁ z b) z a) (ENNReal.ofReal p)).toReal ≤ β₁ ∧
      (eLpNorm (fun z => fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ ν₁ z c) z b) z a)
        (ENNReal.ofReal p)).toReal ≤ β₁)
    (hb₂ : ∀ a b c : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖c‖ ≤ 1 →
      (∀ z, ‖fderiv ℝ ν₂ z a‖ ≤ β₂ ∧ ‖fderiv ℝ (fun z => fderiv ℝ ν₂ z b) z a‖ ≤ β₂ ∧
        ‖fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ ν₂ z c) z b) z a‖ ≤ β₂) ∧
      (eLpNorm ν₂ (ENNReal.ofReal p)).toReal ≤ β₂ ∧
      (eLpNorm (fun z => fderiv ℝ ν₂ z a) (ENNReal.ofReal p)).toReal ≤ β₂ ∧
      (eLpNorm (fun z => fderiv ℝ (fun z => fderiv ℝ ν₂ z b) z a) (ENNReal.ofReal p)).toReal ≤ β₂ ∧
      (eLpNorm (fun z => fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ ν₂ z c) z b) z a)
        (ENNReal.ofReal p)).toReal ≤ β₂)
    {c d : ℂ} (hc : ‖c‖ ≤ R) (hd : ‖d‖ ≤ R) :
    ∀ a b e : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖e‖ ≤ 1 →
      (∀ z, ‖fderiv ℝ (fun z => c * ν₁ z + d * ν₂ z) z a‖ ≤ R * (β₁ + β₂) ∧
        ‖fderiv ℝ (fun z => fderiv ℝ (fun z => c * ν₁ z + d * ν₂ z) z b) z a‖ ≤ R * (β₁ + β₂) ∧
        ‖fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ (fun z => c * ν₁ z + d * ν₂ z) z e) z b) z a‖ ≤
          R * (β₁ + β₂)) ∧
      (eLpNorm (fun z => c * ν₁ z + d * ν₂ z) (ENNReal.ofReal p)).toReal ≤ R * (β₁ + β₂) ∧
      (eLpNorm (fun z => fderiv ℝ (fun z => c * ν₁ z + d * ν₂ z) z a) (ENNReal.ofReal p)).toReal ≤
        R * (β₁ + β₂) ∧
      (eLpNorm (fun z => fderiv ℝ (fun z => fderiv ℝ (fun z => c * ν₁ z + d * ν₂ z) z b) z a)
        (ENNReal.ofReal p)).toReal ≤ R * (β₁ + β₂) ∧
      (eLpNorm (fun z => fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ (fun z => c * ν₁ z + d * ν₂ z) z e) z b) z a)
        (ENNReal.ofReal p)).toReal ≤ R * (β₁ + β₂) := by
  intro a b e ha hb he
  obtain ⟨s1, n01, n11, n21, n31⟩ := hb₁ a b e ha hb he
  obtain ⟨s2, n02, n12, n22, n32⟩ := hb₂ a b e ha hb he
  have S1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ν₁ ∧ HasCompactSupport ν₁ := ⟨h₁, hc₁⟩
  have S2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ν₂ ∧ HasCompactSupport ν₂ := ⟨h₂, hc₂⟩
  have hR : 0 ≤ R := (norm_nonneg _).trans hc
  -- identities
  have e1 : (fun z => fderiv ℝ (fun z => c * ν₁ z + d * ν₂ z) z a) =
      fun z => c * fderiv ℝ ν₁ z a + d * fderiv ℝ ν₂ z a := wr_D_lin h₁ h₂ c d a
  have e2 : (fun z => fderiv ℝ (fun z => fderiv ℝ (fun z => c * ν₁ z + d * ν₂ z) z b) z a) =
      fun z => c * fderiv ℝ (fun z => fderiv ℝ ν₁ z b) z a + d * fderiv ℝ (fun z => fderiv ℝ ν₂ z b) z a := by
    exact (congrArg (fun f : ℂ → ℂ => fun z => fderiv ℝ f z a) (wr_D_lin h₁ h₂ c d b)).trans
      (wr_D_lin (wr_D_sc S1 b).1 (wr_D_sc S2 b).1 c d a)
  have e3 : (fun z => fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ (fun z => c * ν₁ z + d * ν₂ z) z e) z b) z a) =
      fun z => c * fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ ν₁ z e) z b) z a +
        d * fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ ν₂ z e) z b) z a := by
    exact (congrArg (fun f : ℂ → ℂ => fun z => fderiv ℝ f z a)
      ((congrArg (fun f : ℂ → ℂ => fun z => fderiv ℝ f z b) (wr_D_lin h₁ h₂ c d e)).trans
        (wr_D_lin (wr_D_sc S1 e).1 (wr_D_sc S2 e).1 c d b))).trans
      (wr_D_lin (wr_D_sc (wr_D_sc S1 e) b).1 (wr_D_sc (wr_D_sc S2 e) b).1 c d a)
  have pt : ∀ x y : ℂ, ‖x‖ ≤ β₁ → ‖y‖ ≤ β₂ → ‖c * x + d * y‖ ≤ R * (β₁ + β₂) := by
    intro x y hx hy
    calc ‖c * x + d * y‖ ≤ ‖c‖ * ‖x‖ + ‖d‖ * ‖y‖ := by
          rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
      _ ≤ R * β₁ + R * β₂ := by
          gcongr
      _ = R * (β₁ + β₂) := by ring
  have nl : ∀ X Y : ℂ → ℂ, (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) X ∧ HasCompactSupport X) →
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Y ∧ HasCompactSupport Y) →
      (eLpNorm X (ENNReal.ofReal p)).toReal ≤ β₁ → (eLpNorm Y (ENNReal.ofReal p)).toReal ≤ β₂ →
      (eLpNorm (fun z => c * X z + d * Y z) (ENNReal.ofReal p)).toReal ≤ R * (β₁ + β₂) := by
    intro X Y hX hY hXb hYb
    have h := wr_norm_lin hp (wr_memLp hX.1 hX.2 p) (wr_memLp hY.1 hY.2 p) c d
    have hXn : 0 ≤ (eLpNorm X (ENNReal.ofReal p)).toReal := ENNReal.toReal_nonneg
    have hYn : 0 ≤ (eLpNorm Y (ENNReal.ofReal p)).toReal := ENNReal.toReal_nonneg
    have h2 : ‖c‖ * (eLpNorm X (ENNReal.ofReal p)).toReal + ‖d‖ * (eLpNorm Y (ENNReal.ofReal p)).toReal ≤
        R * β₁ + R * β₂ := add_le_add (mul_le_mul hc hXb hXn hR) (mul_le_mul hd hYb hYn hR)
    exact h.trans (h2.trans (le_of_eq (by ring)))
  refine ⟨fun z => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [show fderiv ℝ (fun z => c * ν₁ z + d * ν₂ z) z a = c * fderiv ℝ ν₁ z a + d * fderiv ℝ ν₂ z a from
      congrFun e1 z]
    exact pt _ _ (s1 z).1 (s2 z).1
  · rw [show fderiv ℝ (fun z => fderiv ℝ (fun z => c * ν₁ z + d * ν₂ z) z b) z a =
        c * fderiv ℝ (fun z => fderiv ℝ ν₁ z b) z a + d * fderiv ℝ (fun z => fderiv ℝ ν₂ z b) z a from
      congrFun e2 z]
    exact pt _ _ (s1 z).2.1 (s2 z).2.1
  · rw [show fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ (fun z => c * ν₁ z + d * ν₂ z) z e) z b) z a =
        c * fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ ν₁ z e) z b) z a +
          d * fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ ν₂ z e) z b) z a from congrFun e3 z]
    exact pt _ _ (s1 z).2.2 (s2 z).2.2
  · exact nl ν₁ ν₂ S1 S2 n01 n02
  · rw [e1]; exact nl _ _ (wr_D_sc S1 a) (wr_D_sc S2 a) n11 n12
  · rw [e2]; exact nl _ _ (wr_D_sc (wr_D_sc S1 b) a) (wr_D_sc (wr_D_sc S2 b) a) n21 n22
  · rw [e3]
    exact nl _ _ (wr_D_sc (wr_D_sc (wr_D_sc S1 e) b) a) (wr_D_sc (wr_D_sc (wr_D_sc S2 e) b) a) n31 n32

/-- All four levels at once, with the common constant `E = L (1 + Γ)³`. -/
theorem wr_all_levels {p : ℝ} (hp : 1 < p) {ν : ℂ → ℂ} (hν : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ν)
    (hνc : HasCompactSupport ν) {k : ℝ} (hk : 0 ≤ k) (hνk : ∀ z, ‖ν z‖ ≤ k) {ρ L B Γ : ℝ}
    (hρ : k * hilbertNorm p < ρ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hΓ : 7 * B * hilbertNorm p / (ρ - k * hilbertNorm p) ≤ Γ) (hΓ0 : 0 ≤ Γ)
    (hw : ∀ a b c : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖c‖ ≤ 1 →
      (∀ z, ‖fderiv ℝ ν z a‖ ≤ B ∧ ‖fderiv ℝ (fun z => fderiv ℝ ν z b) z a‖ ≤ B ∧
        ‖fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ ν z c) z b) z a‖ ≤ B) ∧
      (eLpNorm ν (ENNReal.ofReal p)).toReal ≤ L ∧
      (eLpNorm (fun z => fderiv ℝ ν z a) (ENNReal.ofReal p)).toReal ≤ L ∧
      (eLpNorm (fun z => fderiv ℝ (fun z => fderiv ℝ ν z b) z a) (ENNReal.ofReal p)).toReal ≤ L ∧
      (eLpNorm (fun z => fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ ν z c) z b) z a)
        (ENNReal.ofReal p)).toReal ≤ L)
    {s : ℕ → ℂ → ℂ} (hs0 : s 0 = ν) (hs : ∀ n, s (n + 1) = fun z => ν z * hilbertHSmooth (s n) z)
    {a b c : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (n : ℕ) :
    (eLpNorm (s n) (ENNReal.ofReal p)).toReal ≤ L * (1 + Γ) * (1 + Γ) * (1 + Γ) * ρ ^ n ∧
    (eLpNorm (fun z => fderiv ℝ (s n) z a) (ENNReal.ofReal p)).toReal ≤
      L * (1 + Γ) * (1 + Γ) * (1 + Γ) * ρ ^ n ∧
    (eLpNorm (fun z => fderiv ℝ (fun z => fderiv ℝ (s n) z b) z a) (ENNReal.ofReal p)).toReal ≤
      L * (1 + Γ) * (1 + Γ) * (1 + Γ) * ρ ^ n ∧
    (eLpNorm (fun z => fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ (s n) z c) z b) z a)
      (ENNReal.ofReal p)).toReal ≤ L * (1 + Γ) * (1 + Γ) * (1 + Γ) * ρ ^ n := by
  have w1 := hw a b c ha hb hc
  have w2 := hw b c c hb hc hc
  have w3 := hw c c c hc hc hc
  have w4 := hw a c c ha hc hc
  have hνL := w1.2.1
  have hρ0 : 0 ≤ ρ := (mul_nonneg hk (hilbertNorm_nonneg p)).trans hρ.le
  have hp0 : 0 ≤ ρ ^ n := pow_nonneg hρ0 n
  have g1 : L ≤ L * (1 + Γ) := by nlinarith
  have g2 : L * (1 + Γ) ≤ L * (1 + Γ) * (1 + Γ) := by nlinarith
  have g3 : L * (1 + Γ) * (1 + Γ) ≤ L * (1 + Γ) * (1 + Γ) * (1 + Γ) := by nlinarith
  have l0 := wr_lv0 hp hν hνc hk hνk hρ hL hνL hs0 hs n
  have l1 := wr_lv1 hp hν hνc hk hνk hρ hL hB hΓ hνL hs0 hs (fun z => ((w1.1 z).1)) w1.2.2.1 n
  have l2 := wr_lv2 hp hν hνc hk hνk hρ hL hB hΓ hνL hs0 hs (fun z => (w1.1 z).1) (fun z => (w2.1 z).1)
    (fun z => (w1.1 z).2.1) w1.2.2.1 w2.2.2.1 w1.2.2.2.1 n
  have l3 := wr_lv3 hp hν hνc hk hνk hρ hL hB hΓ hνL hs0 hs (fun z => (w1.1 z).1) (fun z => (w2.1 z).1)
    (fun z => (w3.1 z).1) (fun z => (w1.1 z).2.1) (fun z => (w4.1 z).2.1) (fun z => (w2.1 z).2.1)
    (fun z => (w1.1 z).2.2) w1.2.2.1 w2.2.2.1 w3.2.2.1 w1.2.2.2.1 w4.2.2.2.1 w2.2.2.2.1 w1.2.2.2.2 n
  refine ⟨?_, ?_, ?_, l3⟩
  · exact l0.trans (mul_le_mul_of_nonneg_right ((g1.trans g2).trans g3) hp0)
  · exact l1.trans (mul_le_mul_of_nonneg_right (g2.trans g3) hp0)
  · exact l2.trans (mul_le_mul_of_nonneg_right g3 hp0)

/-- Derivatives vanish where the function vanishes on an open set. -/
theorem wr_D_zero_on {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hg : ∀ y ∈ U, g y = 0) (v : ℂ) :
    ∀ y ∈ U, fderiv ℝ g y v = 0 := by
  intro y hy
  have h : g =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
    filter_upwards [hU.mem_nhds hy] with x hx
    exact hg x hx
  rw [h.fderiv_eq]
  simp


/-- Joint continuity of the `z`-derivatives survives the affine normalization `(z + F z − c₀)/D`. -/
theorem wr_affine_iter_cont {X : Type*} [TopologicalSpace X] {S : Set X} {F : X → ℂ → ℂ} {c0 D : X → ℂ}
    (hF : ∀ x ∈ S, ContDiff ℝ 3 (F x))
    (hFc : ∀ j ≤ 3, ContinuousOn (fun q : X × ℂ => iteratedFDeriv ℝ j (F q.1) q.2) (S ×ˢ univ))
    (hc0 : ContinuousOn c0 S) (hD : ContinuousOn D S) (hD0 : ∀ x ∈ S, D x ≠ 0) :
    ∀ j ≤ 3, ContinuousOn (fun q : X × ℂ => iteratedFDeriv ℝ j (fun z => ((z + F q.1 z) - c0 q.1) / D q.1) q.2)
      (S ×ˢ univ) := by
  have hfst : ContinuousOn (fun q : X × ℂ => q.1) (S ×ˢ univ) := continuous_fst.continuousOn
  have hmaps : MapsTo (fun q : X × ℂ => q.1) (S ×ˢ univ) S := fun q hq => hq.1
  have hc0' : ContinuousOn (fun q : X × ℂ => c0 q.1) (S ×ˢ univ) := hc0.comp hfst hmaps
  have hD' : ContinuousOn (fun q : X × ℂ => D q.1) (S ×ˢ univ) := hD.comp hfst hmaps
  have hFv : ContinuousOn (fun q : X × ℂ => F q.1 q.2) (S ×ˢ univ) := by
    have h0 := hFc 0 (by norm_num)
    refine ((continuousMultilinearCurryFin0 ℝ ℂ ℂ).continuous.comp_continuousOn h0).congr ?_
    intro q _
    simp [iteratedFDeriv_zero_eq_comp]
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have hval : ContinuousOn (fun q : X × ℂ => ((q.2 + F q.1 q.2) - c0 q.1) / D q.1) (S ×ˢ univ) :=
      ((continuous_snd.continuousOn.add hFv).sub hc0').div hD' (fun q hq => hD0 q.1 hq.1)
    refine ((continuousMultilinearCurryFin0 ℝ ℂ ℂ).symm.continuous.comp_continuousOn hval).congr ?_
    intro q _
    simp [iteratedFDeriv_zero_eq_comp]
  · have : ContinuousSMul ℂ (ContinuousMultilinearMap ℝ (fun _ : Fin j => ℂ) ℂ) := IsBoundedSMul.continuousSMul
    have hjn : ((j : ℕ) : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
    have hid : Continuous (fun z : ℂ => iteratedFDeriv ℝ j (fun z : ℂ => z) z) :=
      (contDiff_id (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)
    have htarget : ContinuousOn (fun q : X × ℂ => (D q.1)⁻¹ •
        (iteratedFDeriv ℝ j (fun z : ℂ => z) q.2 + iteratedFDeriv ℝ j (F q.1) q.2)) (S ×ˢ univ) :=
      (hD'.inv₀ (fun q hq => hD0 q.1 hq.1)).smul ((hid.comp continuous_snd).continuousOn.add (hFc j hj))
    refine htarget.congr ?_
    intro q hq
    have hx := hq.1
    have hFj : ContDiff ℝ j (F q.1) := (hF q.1 hx).of_le hjn
    have e : (fun z => ((z + F q.1 z) - c0 q.1) / D q.1) =
        (D q.1)⁻¹ • ((fun z : ℂ => z) + F q.1) + fun _ => -(c0 q.1 / D q.1) := by
      funext z
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hD0 q.1 hx]
      ring
    have hG : ContDiff ℝ j ((fun z : ℂ => z) + F q.1) := contDiff_id.add hFj
    have hs : ContDiffAt ℝ j ((D q.1)⁻¹ • ((fun z : ℂ => z) + F q.1)) q.2 := (hG.const_smul (D q.1)⁻¹).contDiffAt
    have hk : ContDiffAt ℝ j (fun _ : ℂ => -(c0 q.1 / D q.1)) q.2 := contDiff_const.contDiffAt
    have hi : ContDiffAt ℝ j (fun z : ℂ => z) q.2 := contDiff_id.contDiffAt
    beta_reduce
    rw [e, iteratedFDeriv_add_apply hs hk,
      iteratedFDeriv_const_smul_apply hG.contDiffAt,
      iteratedFDeriv_add_apply hi hFj.contDiffAt,
      iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.1 hj0)]
    simp


/-- A complex linear combination of `C_c^∞` functions is `C_c^∞`. -/
theorem wr_lin_sc {ν₁ ν₂ : ℂ → ℂ} (h₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ν₁) (hc₁ : HasCompactSupport ν₁)
    (h₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ν₂) (hc₂ : HasCompactSupport ν₂) (c d : ℂ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => c * ν₁ z + d * ν₂ z) ∧
      HasCompactSupport (fun z => c * ν₁ z + d * ν₂ z) := by
  refine ⟨(contDiff_const.mul h₁).add (contDiff_const.mul h₂), ?_⟩
  refine HasCompactSupport.intro (hc₁.isCompact.union hc₂.isCompact) (fun x hx => ?_)
  have h1 : ν₁ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (Or.inl h))
  have h2 : ν₂ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (Or.inr h))
  show c * ν₁ x + d * ν₂ x = 0
  rw [h1, h2]; ring

/-- Local version of A3 at a parameter `P₀ ∈ W`: on a small ball the series `Σ' T(s P n)` is `C³` in `z` with
jointly continuous `z`-derivatives. -/
theorem wr_A3_local {ν₁ ν₂ : ℂ → ℂ} (h₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ν₁) (hc₁ : HasCompactSupport ν₁)
    (h₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ν₂) (hc₂ : HasCompactSupport ν₂) {W : Set (ℂ × ℂ)} (hW : IsOpen W)
    (hWk : ∀ P ∈ W, ∃ k < 1, ∀ z, ‖P.1 * ν₁ z + P.2 * ν₂ z‖ ≤ k) {s : ℂ × ℂ → ℕ → ℂ → ℂ}
    (hs0 : ∀ P, s P 0 = fun z => P.1 * ν₁ z + P.2 * ν₂ z)
    (hs : ∀ P n, s P (n + 1) = fun z => (P.1 * ν₁ z + P.2 * ν₂ z) * hilbertHSmooth (s P n) z)
    {P₀ : ℂ × ℂ} (hP₀ : P₀ ∈ W) :
    ∃ δ > 0, ball P₀ δ ⊆ W ∧ (∀ P ∈ ball P₀ δ, ContDiff ℝ 3 (fun z => ∑' n, cauchyT (s P n) z)) ∧
      ∀ j ≤ 3, ContinuousOn (fun q : (ℂ × ℂ) × ℂ => iteratedFDeriv ℝ j (fun z => ∑' n, cauchyT (s q.1 n) z) q.2)
        (ball P₀ δ ×ˢ univ) := by
  have S1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ν₁ ∧ HasCompactSupport ν₁ := ⟨h₁, hc₁⟩
  have S2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ν₂ ∧ HasCompactSupport ν₂ := ⟨h₂, hc₂⟩
  have SP : ∀ P : ℂ × ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => P.1 * ν₁ z + P.2 * ν₂ z) ∧
      HasCompactSupport (fun z => P.1 * ν₁ z + P.2 * ν₂ z) := fun P => wr_lin_sc h₁ hc₁ h₂ hc₂ P.1 P.2
  have hsc : ∀ P n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (s P n) ∧ HasCompactSupport (s P n) := fun P n =>
    wr_iter_smooth (SP P).1 (SP P).2 (hs0 P) (hs P) n
  obtain ⟨k₀, hk₀1, hk₀⟩ := hWk P₀ hP₀
  have hk₀0 : 0 ≤ k₀ := (norm_nonneg _).trans (hk₀ 0)
  obtain ⟨M₁, hM₁0, hM₁⟩ := wr_sc_bound S1
  obtain ⟨M₂, hM₂0, hM₂⟩ := wr_sc_bound S2
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.1 hW P₀ hP₀
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₁ ∧ δ * (M₁ + M₂ + 1) ≤ (1 - k₀) / 2 := by
    refine ⟨min δ₁ ((1 - k₀) / (2 * (M₁ + M₂ + 1))), lt_min hδ₁ (div_pos (by linarith) (by positivity)),
      min_le_left _ _, ?_⟩
    have h := min_le_right δ₁ ((1 - k₀) / (2 * (M₁ + M₂ + 1)))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨k', hk'def⟩ : ∃ k' : ℝ, k' = (k₀ + 1) / 2 := ⟨_, rfl⟩
  have hk'1 : k' < 1 := by rw [hk'def]; linarith
  have hk'0 : 0 ≤ k' := by rw [hk'def]; positivity
  have hcomp : ∀ P ∈ ball P₀ δ, ‖P.1 - P₀.1‖ < δ ∧ ‖P.2 - P₀.2‖ < δ := by
    intro P hP
    rw [mem_ball, Prod.dist_eq] at hP
    have h1 : dist P.1 P₀.1 < δ := (le_max_left _ _).trans_lt hP
    have h2 : dist P.2 P₀.2 < δ := (le_max_right _ _).trans_lt hP
    rw [dist_eq_norm] at h1 h2
    exact ⟨h1, h2⟩
  have hνP : ∀ P ∈ ball P₀ δ, ∀ z, ‖P.1 * ν₁ z + P.2 * ν₂ z‖ ≤ k' := by
    intro P hP z
    obtain ⟨h1, h2⟩ := hcomp P hP
    have e : P.1 * ν₁ z + P.2 * ν₂ z =
        (P₀.1 * ν₁ z + P₀.2 * ν₂ z) + ((P.1 - P₀.1) * ν₁ z + (P.2 - P₀.2) * ν₂ z) := by ring
    rw [e]
    have t1 := norm_add_le (P₀.1 * ν₁ z + P₀.2 * ν₂ z) ((P.1 - P₀.1) * ν₁ z + (P.2 - P₀.2) * ν₂ z)
    have t2 := norm_add_le ((P.1 - P₀.1) * ν₁ z) ((P.2 - P₀.2) * ν₂ z)
    rw [norm_mul, norm_mul] at t2
    have t3 : ‖P.1 - P₀.1‖ * ‖ν₁ z‖ ≤ δ * M₁ := mul_le_mul h1.le (hM₁ z) (norm_nonneg _) hδ.le
    have t4 : ‖P.2 - P₀.2‖ * ‖ν₂ z‖ ≤ δ * M₂ := mul_le_mul h2.le (hM₂ z) (norm_nonneg _) hδ.le
    have t5 := hk₀ z
    have t6 : δ * M₁ + δ * M₂ ≤ δ * (M₁ + M₂ + 1) := by nlinarith
    rw [hk'def]
    linarith
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = ‖P₀.1‖ + ‖P₀.2‖ + δ := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hRdef]; positivity
  have hR : ∀ P ∈ ball P₀ δ, ‖P.1‖ ≤ R ∧ ‖P.2‖ ≤ R := by
    intro P hP
    obtain ⟨h1, h2⟩ := hcomp P hP
    have e1 : P.1 = P₀.1 + (P.1 - P₀.1) := by ring
    have e2 : P.2 = P₀.2 + (P.2 - P₀.2) := by ring
    have n1 := norm_add_le P₀.1 (P.1 - P₀.1)
    have n2 := norm_add_le P₀.2 (P.2 - P₀.2)
    rw [← e1] at n1
    rw [← e2] at n2
    have := norm_nonneg P₀.1
    have := norm_nonneg P₀.2
    rw [hRdef]
    constructor <;> linarith
  obtain ⟨p, hp2, -, hkp⟩ := eq12_1_exists_exponent hk'1 (p₁ := 3) (by norm_num)
  have hp1 : 1 < p := by linarith
  have hΛ := hilbertNorm_nonneg p
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = (k' * hilbertNorm p + 1) / 2 := ⟨_, rfl⟩
  have hρ : k' * hilbertNorm p < ρ := by rw [hρdef]; linarith
  have hρ1 : ρ < 1 := by rw [hρdef]; linarith
  have hρ0 : 0 ≤ ρ := (mul_nonneg hk'0 hΛ).trans hρ.le
  obtain ⟨β₁, hβ₁0, hβ₁⟩ := wr_word_bounds h₁ hc₁ p
  obtain ⟨β₂, hβ₂0, hβ₂⟩ := wr_word_bounds h₂ hc₂ p
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = R * (β₁ + β₂) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  obtain ⟨Γ, hΓdef⟩ : ∃ Γ : ℝ, Γ = 7 * B * hilbertNorm p / (ρ - k' * hilbertNorm p) := ⟨_, rfl⟩
  have hΓ0 : 0 ≤ Γ := by rw [hΓdef]; exact div_nonneg (by positivity) (by linarith)
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = B * (1 + Γ) * (1 + Γ) * (1 + Γ) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hEdef]; positivity
  have hwP : ∀ P ∈ ball P₀ δ, ∀ a b e : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖e‖ ≤ 1 →
      (∀ z, ‖fderiv ℝ (fun z => P.1 * ν₁ z + P.2 * ν₂ z) z a‖ ≤ B ∧
        ‖fderiv ℝ (fun z => fderiv ℝ (fun z => P.1 * ν₁ z + P.2 * ν₂ z) z b) z a‖ ≤ B ∧
        ‖fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ (fun z => P.1 * ν₁ z + P.2 * ν₂ z) z e) z b) z a‖ ≤ B) ∧
      (eLpNorm (fun z => P.1 * ν₁ z + P.2 * ν₂ z) (ENNReal.ofReal p)).toReal ≤ B ∧
      (eLpNorm (fun z => fderiv ℝ (fun z => P.1 * ν₁ z + P.2 * ν₂ z) z a) (ENNReal.ofReal p)).toReal ≤ B ∧
      (eLpNorm (fun z => fderiv ℝ (fun z => fderiv ℝ (fun z => P.1 * ν₁ z + P.2 * ν₂ z) z b) z a)
        (ENNReal.ofReal p)).toReal ≤ B ∧
      (eLpNorm (fun z => fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ (fun z => P.1 * ν₁ z + P.2 * ν₂ z) z e) z b) z a)
        (ENNReal.ofReal p)).toReal ≤ B := by
    intro P hP
    rw [hBdef]
    exact wr_lin_bounds h₁ hc₁ h₂ hc₂ hp1.le hβ₁ hβ₂ (hR P hP).1 (hR P hP).2
  have hΓ : 7 * B * hilbertNorm p / (ρ - k' * hilbertNorm p) ≤ Γ := hΓdef.ge
  have hlev : ∀ P ∈ ball P₀ δ, ∀ a b c : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖c‖ ≤ 1 → ∀ n,
      (eLpNorm (s P n) (ENNReal.ofReal p)).toReal ≤ E * ρ ^ n ∧
      (eLpNorm (fun z => fderiv ℝ (s P n) z a) (ENNReal.ofReal p)).toReal ≤ E * ρ ^ n ∧
      (eLpNorm (fun z => fderiv ℝ (fun z => fderiv ℝ (s P n) z b) z a) (ENNReal.ofReal p)).toReal ≤ E * ρ ^ n ∧
      (eLpNorm (fun z => fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ (s P n) z c) z b) z a)
        (ENNReal.ofReal p)).toReal ≤ E * ρ ^ n := by
    intro P hP a b c ha hb hc n
    rw [hEdef]
    exact wr_all_levels hp1 (SP P).1 (SP P).2 hk'0 (hνP P hP) hρ hB0 hB0 hΓ hΓ0 (hwP P hP) (hs0 P) (hs P)
      ha hb hc n
  -- supports
  have hK : IsCompact (tsupport ν₁ ∪ tsupport ν₂) := hc₁.isCompact.union hc₂.isCompact
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨R₀, hR₀def⟩ : ∃ R₀ : ℝ, R₀ = max r 1 := ⟨_, rfl⟩
  have hR₀ : 0 < R₀ := by rw [hR₀def]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  have hU : IsOpen (tsupport ν₁ ∪ tsupport ν₂)ᶜ := ((isClosed_tsupport _).union (isClosed_tsupport _)).isOpen_compl
  have hout : ∀ y : ℂ, R₀ < ‖y‖ → y ∈ (tsupport ν₁ ∪ tsupport ν₂)ᶜ := by
    intro y hy hyK
    have h := hr hyK
    rw [mem_closedBall_zero_iff] at h
    have : r ≤ R₀ := by rw [hR₀def]; exact le_max_left _ _
    linarith
  have hνz : ∀ P : ℂ × ℂ, ∀ y ∈ (tsupport ν₁ ∪ tsupport ν₂)ᶜ, P.1 * ν₁ y + P.2 * ν₂ y = 0 := by
    intro P y hy
    have h1 : ν₁ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (Or.inl h))
    have h2 : ν₂ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (Or.inr h))
    rw [h1, h2]; ring
  have hz : ∀ P n, ∀ y ∈ (tsupport ν₁ ∪ tsupport ν₂)ᶜ, s P n y = 0 := by
    intro P n
    induction n with
    | zero =>
      intro y hy
      have e := congrFun (hs0 P) y
      beta_reduce at e
      rw [e]; exact hνz P y hy
    | succ n ih =>
      intro y hy
      have e := congrFun (hs P n) y
      beta_reduce at e
      rw [e, hνz P y hy, zero_mul]
  have hz1 : ∀ P n a, ∀ y ∈ (tsupport ν₁ ∪ tsupport ν₂)ᶜ, fderiv ℝ (s P n) y a = 0 :=
    fun P n a => wr_D_zero_on hU (hz P n) a
  have hz2 : ∀ P n a b, ∀ y ∈ (tsupport ν₁ ∪ tsupport ν₂)ᶜ,
      fderiv ℝ (fun z => fderiv ℝ (s P n) z b) y a = 0 :=
    fun P n a b => wr_D_zero_on hU (hz1 P n b) a
  have hz3 : ∀ P n a b c, ∀ y ∈ (tsupport ν₁ ∪ tsupport ν₂)ᶜ,
      fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ (s P n) z c) z b) y a = 0 :=
    fun P n a b c => wr_D_zero_on hU (hz2 P n b c) a
  obtain ⟨M, hM⟩ := lemma11_1 hp2 hR₀
  have hM'0 : 0 ≤ max M 0 := le_max_right _ _
  have hTb : ∀ ω : ℂ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω → HasCompactSupport ω →
      (∀ y ∈ (tsupport ν₁ ∪ tsupport ν₂)ᶜ, ω y = 0) → ∀ z,
      ‖cauchyT ω z‖ ≤ max M 0 * (eLpNorm ω (ENNReal.ofReal p)).toReal := by
    intro ω hω hωc hωU z
    have h := hM ω (wr_memLp hω hωc p) (fun y hy => hωU y (hout y hy)) z
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg)
  have hfin : ∀ {N : ℝ} (n : ℕ), N ≤ E * ρ ^ n → max M 0 * N ≤ max M 0 * E * ρ ^ n := by
    intro N n hN
    have := mul_le_mul_of_nonneg_left hN hM'0
    linarith [this, show max M 0 * (E * ρ ^ n) = max M 0 * E * ρ ^ n by ring]
  have hT1 : ∀ P n a, (fun z => fderiv ℝ (cauchyT (s P n)) z a) = cauchyT (fun z => fderiv ℝ (s P n) z a) :=
    fun P n a => wr_D_cauchyT (hsc P n).1 (hsc P n).2 a
  have hT2 : ∀ P n a b, (fun z => fderiv ℝ (fun y => fderiv ℝ (cauchyT (s P n)) y b) z a) =
      cauchyT (fun z => fderiv ℝ (fun z => fderiv ℝ (s P n) z b) z a) := fun P n a b =>
    (congrArg (fun f : ℂ → ℂ => fun z => fderiv ℝ f z a) (hT1 P n b)).trans
      (wr_D_cauchyT (wr_D_sc (hsc P n) b).1 (wr_D_sc (hsc P n) b).2 a)
  have hT3 : ∀ P n a b c, (fun z => fderiv ℝ (fun y => fderiv ℝ (fun w => fderiv ℝ (cauchyT (s P n)) w c) y b) z a) =
      cauchyT (fun z => fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ (s P n) z c) z b) z a) := fun P n a b c =>
    (congrArg (fun f : ℂ → ℂ => fun z => fderiv ℝ f z a) (hT2 P n b c)).trans
      (wr_D_cauchyT (wr_D_sc (wr_D_sc (hsc P n) c) b).1 (wr_D_sc (wr_D_sc (hsc P n) c) b).2 a)
  have hu : Summable (fun n : ℕ => max M 0 * E * ρ ^ n) :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left (max M 0 * E)
  have one1 : ‖(1 : ℂ)‖ ≤ 1 := by simp
  obtain ⟨hcd, hcont⟩ := wr_tsum_contDiff (X := ℂ × ℂ) (S := ball P₀ δ) (g := fun P n => cauchyT (s P n))
    (fun P n => wr_cauchyT_contDiff_top (hsc P n).1 (hsc P n).2) hu
    (fun P hP n z => (hTb _ (hsc P n).1 (hsc P n).2 (hz P n) z).trans
      (hfin n (hlev P hP 1 1 1 one1 one1 one1 n).1))
    (fun P hP n z a ha => by
      rw [show fderiv ℝ (cauchyT (s P n)) z a = cauchyT (fun z => fderiv ℝ (s P n) z a) z from congrFun (hT1 P n a) z]
      exact (hTb _ (wr_D_sc (hsc P n) a).1 (wr_D_sc (hsc P n) a).2 (hz1 P n a) z).trans
        (hfin n (hlev P hP a 1 1 ha one1 one1 n).2.1))
    (fun P hP n z a b ha hb => by
      rw [show fderiv ℝ (fun y => fderiv ℝ (cauchyT (s P n)) y b) z a =
          cauchyT (fun z => fderiv ℝ (fun z => fderiv ℝ (s P n) z b) z a) z from congrFun (hT2 P n a b) z]
      exact (hTb _ (wr_D_sc (wr_D_sc (hsc P n) b) a).1 (wr_D_sc (wr_D_sc (hsc P n) b) a).2 (hz2 P n a b) z).trans
        (hfin n (hlev P hP a b 1 ha hb one1 n).2.2.1))
    (fun P hP n z a b c ha hb hc => by
      rw [show fderiv ℝ (fun y => fderiv ℝ (fun w => fderiv ℝ (cauchyT (s P n)) w c) y b) z a =
          cauchyT (fun z => fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ (s P n) z c) z b) z a) z from
        congrFun (hT3 P n a b c) z]
      exact (hTb _ (wr_D_sc (wr_D_sc (wr_D_sc (hsc P n) c) b) a).1
        (wr_D_sc (wr_D_sc (wr_D_sc (hsc P n) c) b) a).2 (hz3 P n a b c) z).trans
        (hfin n (hlev P hP a b c ha hb hc n).2.2.2))
    (fun n j _ => (wr_iter_term_cont h₁ hc₁ h₂ hc₂ hs0 hs n j).continuousOn)
  exact ⟨δ, hδ, (ball_subset_ball hδ1).trans hball, hcd, hcont⟩

/-- (A3) `[W1]` **Smooth compactly supported two-parameter family.** On an open parameter set `W` where the
coefficient has sup norm `< 1`, every normalized solution is `C³` in `z`, and its `z`-derivatives of order `≤ 3`
are jointly continuous in `(P, z)`. -/
theorem wr_smooth_family {ν₁ ν₂ : ℂ → ℂ} (h₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ν₁) (hc₁ : HasCompactSupport ν₁)
    (h₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ν₂) (hc₂ : HasCompactSupport ν₂) {W : Set (ℂ × ℂ)} (hW : IsOpen W)
    (hWk : ∀ P ∈ W, ∃ k < 1, ∀ z, ‖P.1 * ν₁ z + P.2 * ν₂ z‖ ≤ k) :
    (∀ P ∈ W, ContDiff ℝ 3 (normalizedSolution fun u => P.1 * ν₁ u + P.2 * ν₂ u)) ∧
      ∀ j ≤ 3, ContinuousOn (fun q : (ℂ × ℂ) × ℂ =>
        iteratedFDeriv ℝ j (normalizedSolution fun u => q.1.1 * ν₁ u + q.1.2 * ν₂ u) q.2) (W ×ˢ univ) := by
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℂ × ℂ → ℕ → ℂ → ℂ, (∀ P, s P 0 = fun z => P.1 * ν₁ z + P.2 * ν₂ z) ∧
      ∀ P n, s P (n + 1) = fun z => (P.1 * ν₁ z + P.2 * ν₂ z) * hilbertHSmooth (s P n) z :=
    ⟨fun P n => Nat.rec (motive := fun _ => ℂ → ℂ) (fun z => P.1 * ν₁ z + P.2 * ν₂ z)
      (fun _ g => fun z => (P.1 * ν₁ z + P.2 * ν₂ z) * hilbertHSmooth g z) n, fun _ => rfl, fun _ _ => rfl⟩
  have SP : ∀ P : ℂ × ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => P.1 * ν₁ z + P.2 * ν₂ z) ∧
      HasCompactSupport (fun z => P.1 * ν₁ z + P.2 * ν₂ z) := fun P => wr_lin_sc h₁ hc₁ h₂ hc₂ P.1 P.2
  have hrep : ∀ P ∈ W, (∀ z, Summable fun n => cauchyT (s P n) z) ∧
      (1 + ∑' n, cauchyT (s P n) 1) - ∑' n, cauchyT (s P n) 0 ≠ 0 ∧
      (normalizedSolution fun u => P.1 * ν₁ u + P.2 * ν₂ u) = fun z =>
        ((z + ∑' n, cauchyT (s P n) z) - ∑' n, cauchyT (s P n) 0) /
          ((1 + ∑' n, cauchyT (s P n) 1) - ∑' n, cauchyT (s P n) 0) := by
    intro P hP
    obtain ⟨k, hk1, hk⟩ := hWk P hP
    exact wr_ns_series (SP P).1 (SP P).2 ((norm_nonneg _).trans (hk 0)) hk1 hk (hs0 P) (hs P)
  refine ⟨fun P hP => ?_, fun j hj => ?_⟩
  · obtain ⟨δ, hδ, -, hcd, -⟩ := wr_A3_local h₁ hc₁ h₂ hc₂ hW hWk hs0 hs hP
    rw [(hrep P hP).2.2]
    exact ((contDiff_id.add (hcd P (mem_ball_self hδ))).sub contDiff_const).div_const _
  · intro q hq
    obtain ⟨δ, hδ, hsub, hcd, hcont⟩ := wr_A3_local h₁ hc₁ h₂ hc₂ hW hWk hs0 hs hq.1
    have hFv : ContinuousOn (fun q : (ℂ × ℂ) × ℂ => ∑' n, cauchyT (s q.1 n) q.2) (ball q.1 δ ×ˢ univ) := by
      refine ((continuousMultilinearCurryFin0 ℝ ℂ ℂ).continuous.comp_continuousOn (hcont 0 (by norm_num))).congr ?_
      intro q' _
      simp [iteratedFDeriv_zero_eq_comp]
    have hpt : ∀ w : ℂ, ContinuousOn (fun P : ℂ × ℂ => ∑' n, cauchyT (s P n) w) (ball q.1 δ) := fun w =>
      hFv.comp (continuous_id.prodMk continuous_const).continuousOn (fun P hP => ⟨hP, mem_univ _⟩)
    have hDc : ContinuousOn (fun P : ℂ × ℂ => (1 + ∑' n, cauchyT (s P n) 1) - ∑' n, cauchyT (s P n) 0)
        (ball q.1 δ) := (continuousOn_const.add (hpt 1)).sub (hpt 0)
    have haff := wr_affine_iter_cont (S := ball q.1 δ) (F := fun P z => ∑' n, cauchyT (s P n) z)
      (c0 := fun P => ∑' n, cauchyT (s P n) 0) (D := fun P => (1 + ∑' n, cauchyT (s P n) 1) - ∑' n, cauchyT (s P n) 0)
      hcd hcont (hpt 0) hDc (fun P hP => (hrep P (hsub hP)).2.1) j hj
    have hnhds : ball q.1 δ ×ˢ (univ : Set ℂ) ∈ 𝓝 q :=
      (isOpen_ball.prod isOpen_univ).mem_nhds ⟨mem_ball_self hδ, mem_univ _⟩
    refine ((haff.congr ?_).continuousAt hnhds).continuousWithinAt
    intro q' hq'
    show iteratedFDeriv ℝ j (normalizedSolution fun u => q'.1.1 * ν₁ u + q'.1.2 * ν₂ u) q'.2 = _
    rw [(hrep q'.1 (hsub hq'.1)).2.2]

end TakhtajanTeo
