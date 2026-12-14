module

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Contractible
public import LowDimensionalTopology.External.LiZhongQC.Ch07.S26_TeichmullerUniqueness

/-!
# Continuous roots along a punctured complex arc

Mathlib supplies the continuous root on the open interval. Its norm identity
extends continuity to the zero endpoint. Local roots differ by one sign,
and a ray for the root fixes the original arc's direction by the existing
finite-root constancy theorem.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller

/-- A continuous arc with no interior zero has a continuous square root of
its positive integral power on the interval including the zero endpoint. -/
theorem complex_arc_exists_continuous_squareRoot
    {u : ℝ → ℂ} {d : ℝ} {n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hc : ContinuousOn u (Icc 0 d)) (h0 : u 0 = 0)
    (hne : ∀ t ∈ Ioo (0 : ℝ) d, u t ≠ 0) :
    ∃ F : ℝ → ℂ, (∀ t, F t ^ 2 = u t ^ n) ∧ F 0 = 0 ∧
      ContinuousOn F (Ico 0 d) := by
  let : ContractibleSpace (Ioo (0 : ℝ) d) :=
    (convex_Ioo 0 d).contractibleSpace ⟨d / 2, by constructor <;> linarith⟩
  have hsc : IsSimplyConnected (Ioo (0 : ℝ) d) := by
    change SimplyConnectedSpace (Ioo (0 : ℝ) d)
    infer_instance
  obtain ⟨F, hFc, hFsq⟩ := Complex.exists_continuousOn_pow_eq hsc isOpen_Ioo
    (g := fun t => u t ^ n)
    ((hc.mono Ioo_subset_Icc_self).pow n)
    (by rintro ⟨t, ht, he⟩; exact pow_ne_zero n (hne t ht) he) two_ne_zero
  have hF0 : F 0 = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 2)
    rw [hFsq, h0, zero_pow hn.ne']
  have hnorm (t : ℝ) : ‖F t‖ = Real.sqrt (‖u t‖ ^ n) := by
    calc
      ‖F t‖ = Real.sqrt (‖F t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt (‖u t‖ ^ n) := by rw [← norm_pow, hFsq, norm_pow]
  refine ⟨F, hFsq, hF0, ?_⟩
  intro t ht
  by_cases ht0 : t = 0
  · subst t
    change Tendsto F (𝓝[Ico 0 d] 0) (𝓝 (F 0))
    rw [hF0, tendsto_zero_iff_norm_tendsto_zero]
    have huc := (hc 0 ⟨le_rfl, hd.le⟩).mono Ico_subset_Icc_self
    have hlim : Tendsto (fun x => Real.sqrt (‖u x‖ ^ n))
        (𝓝[Ico 0 d] 0) (𝓝 (Real.sqrt (‖u 0‖ ^ n))) :=
      Real.continuous_sqrt.continuousAt.comp_continuousWithinAt (huc.norm.pow n)
    have hlim0 : Tendsto (fun x => Real.sqrt (‖u x‖ ^ n))
        (𝓝[Ico 0 d] 0) (𝓝 0) := by
      simpa only [h0, norm_zero, zero_pow hn.ne', Real.sqrt_zero] using hlim
    simpa only [hnorm] using hlim0
  · exact (hFc.continuousAt
      (isOpen_Ioo.mem_nhds ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩)).continuousWithinAt

/-- Two continuous nonzero square roots agree up to one fixed local sign. -/
theorem complex_squareRoots_local_sign
    {F G : ℝ → ℂ} {t : ℝ} (hF : ContinuousAt F t) (hG : ContinuousAt G t)
    (hFne : F t ≠ 0) (hsq : ∀ᶠ u in 𝓝 t, F u ^ 2 = G u ^ 2) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ ∀ᶠ u in 𝓝 t, F u = s * G u := by
  obtain ⟨s, hs, hvalue⟩ : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ F t = s * G t := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq.self_of_nhds with h | h
    · exact ⟨1, Or.inl rfl, by simpa only [one_mul] using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa only [neg_one_mul] using h⟩
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsum : F t + s * G t ≠ 0 := by
    rw [← hvalue, ← two_mul]
    exact mul_ne_zero two_ne_zero hFne
  refine ⟨s, hs, ?_⟩
  filter_upwards [hsq, (hF.add (hG.const_mul s)).eventually_ne hsum] with u hu hne
  have hprod : (F u - s * G u) * (F u + s * G u) = 0 := by
    calc
      _ = F u ^ 2 - s ^ 2 * G u ^ 2 := by ring
      _ = 0 := by rw [hu, hs2, one_mul, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hne)

/-- A positive ray for a continuous square root of `u^n` fixes the original
nonzero arc's unit direction, without any derivative or speed hypothesis. -/
theorem complex_arc_ray_of_squareRoot_ray
    {u F : ℝ → ℂ} {d : ℝ} {n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hc : ContinuousOn u (Icc 0 d)) (h0 : u 0 = 0)
    (hne : ∀ t ∈ Ioc (0 : ℝ) d, u t ≠ 0)
    (hsq : ∀ t ∈ Icc (0 : ℝ) d, F t ^ 2 = u t ^ n)
    (v : ℂ) (hv : ‖v‖ = 1)
    (hRay : ∀ t ∈ Icc (0 : ℝ) d, ∃ ρ : ℝ, 0 ≤ ρ ∧ F t = (ρ : ℂ) * v) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ t ∈ Icc (0 : ℝ) d,
      ∃ ρ : ℝ, 0 ≤ ρ ∧ u t = (ρ : ℂ) * w := by
  let D : ℝ → ℂ := fun t => u t / (‖u t‖ : ℂ)
  have hnormne (t : ℝ) (ht : t ∈ Ioc 0 d) : (‖u t‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne t ht))
  have hDne (t : ℝ) (ht : t ∈ Ioc 0 d) : D t ≠ 0 :=
    div_ne_zero (hne t ht) (hnormne t ht)
  have hDc : ContinuousOn D (Ioc 0 d) :=
    (hc.mono Ioc_subset_Icc_self).div
      (Complex.continuous_ofReal.comp_continuousOn (hc.mono Ioc_subset_Icc_self).norm)
      hnormne
  have hDpow (t : ℝ) (ht : t ∈ Ioc 0 d) : D t ^ n = v ^ 2 := by
    obtain ⟨ρ, hρ, hFt⟩ := hRay t (Ioc_subset_Icc_self ht)
    have hnorm : ρ ^ 2 = ‖u t‖ ^ n := by
      have h := congrArg norm (hsq t (Ioc_subset_Icc_self ht))
      rw [hFt, norm_pow, norm_mul, hv, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hρ, norm_pow] at h
      exact h
    have hnormC : (‖u t‖ : ℂ) ^ n = (ρ : ℂ) ^ 2 := by exact_mod_cast hnorm.symm
    dsimp only [D]
    rw [div_pow, ← hsq t (Ioc_subset_Icc_self ht), hFt, mul_pow, ← hnormC]
    exact mul_div_cancel_left₀ _ (pow_ne_zero n (hnormne t ht))
  have hdI : d ∈ Ioc (0 : ℝ) d := ⟨hd, le_rfl⟩
  have hvne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  have hsame (t : ℝ) (ht : t ∈ Ioc 0 d) : D t = D d := by
    have hroot : ∀ s ∈ Ioc (0 : ℝ) d, (D s / D d) ^ n = 1 := by
      intro s hs
      rw [div_pow, hDpow s hs, hDpow d hdI, div_self (pow_ne_zero 2 hvne)]
    have h := LiZhongQC.s26v_b_root_const (convex_Ioc 0 d).isPreconnected
      (hDc.div_const (D d)) hn hroot ht hdI
    have hquot : D t / D d = 1 := h.trans (div_self (hDne d hdI))
    exact (div_eq_one_iff_eq (hDne d hdI)).mp hquot
  refine ⟨D d, ?_, ?_⟩
  · dsimp only [D]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (hne d hdI))]
  · intro t ht
    by_cases ht0 : t = 0
    · subst t
      exact ⟨0, le_rfl, by rw [h0, Complex.ofReal_zero, zero_mul]⟩
    have htI : t ∈ Ioc (0 : ℝ) d := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
    refine ⟨‖u t‖, norm_nonneg _, ?_⟩
    calc
      u t = D t * (‖u t‖ : ℂ) := (div_mul_cancel₀ _ (hnormne t htI)).symm
      _ = (‖u t‖ : ℂ) * D d := by rw [hsame t htI]; ring

end LowDimensionalTopology.Geometry.Teichmuller
