/-
Copyright (c) 2026 Wu Xiaobin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from Li-Zhong-QC-formalization, commit
1c0d5473c020b66ed5106331a38a61536760b9b2,
LiZhongQC/Lemmas/StdGenLink2.lean. The coordinate lemmas below use the
native Cayley homeomorphism; the compactified-loop proof is retained.
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.ModelMaps.CayleyIdealBoundary
public import LowDimensionalTopology.External.LiZhongQC.Lemmas.CaratheodoryJordan

/-!
# Jordan closure of a normalized line

An injective line in the upper half-plane with Cayley limits at the two
opposite real boundary points closes to a Jordan curve with either semicircle.
The resulting curve retains the original line as its whole open-disc part.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Metric Filter Topology
open scoped Real UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.CanonicalAxisSeparation
open Hyperbolic LiZhongQC

/-- Continuity of the original Cayley coordinate on the upper half-plane. -/
theorem continuous_cayley :
    Continuous (fun z : UpperHalfPlane => ((z : ℂ) - I) / ((z : ℂ) + I)) :=
  Complex.UnitDisc.continuous_coe.comp continuous_halfPlaneToDisc

/-- Injectivity of the original Cayley coordinate. -/
theorem cayley_injective {z w : UpperHalfPlane}
    (h : ((z : ℂ) - I) / ((z : ℂ) + I) = ((w : ℂ) - I) / ((w : ℂ) + I)) : z = w :=
  cayleyHomeomorph.injective (Complex.UnitDisc.coe_injective h)

/-- The Cayley coordinate is open as a map to the complex plane. -/
theorem cayley_isOpenMap :
    IsOpenMap (fun z : UpperHalfPlane => ((z : ℂ) - I) / ((z : ℂ) + I)) := by
  have hco : IsOpenMap ((↑) : Complex.UnitDisc → ℂ) := by
    change IsOpenMap (Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ)
    exact Metric.isOpen_ball.isOpenMap_subtype_val
  exact hco.comp cayleyHomeomorph.isOpenMap

/-- Exponentials of angles in a half circle. -/
private theorem halfCircle_exp_injective {ε u v : ℝ} (hε : ε = 1 ∨ ε = -1) (hu : u ∈ Ico (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1)
    (h : Complex.exp (Complex.I * ((ε * Real.pi * u : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((ε * Real.pi * v : ℝ) : ℂ))) : u = v := by
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have h2 : ((ε * Real.pi * u : ℝ) : ℂ) = ((ε * Real.pi * v : ℝ) : ℂ) + n * (2 * Real.pi) := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    apply mul_left_cancel₀ hI
    linear_combination hn
  have h3 : ε * Real.pi * u = ε * Real.pi * v + n * (2 * Real.pi) := by exact_mod_cast h2
  have hpi := Real.pi_pos
  have h4 : ε * (u - v) = 2 * n := by
    have : Real.pi * (ε * (u - v) - 2 * n) = 0 := by linear_combination h3
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hpi.ne'
    · linarith
  have h5 : ((2 : ℝ) * n) ^ 2 = (u - v) ^ 2 := by
    rw [← h4]
    rcases hε with rfl | rfl <;> ring
  have h6 : (u - v) ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2, hv.1, hv.2]
  have h7 : (n : ℝ) < 1 ∧ -1 < (n : ℝ) := by
    constructor <;> nlinarith
  have h8 : n = 0 := by
    have h9 : n < 1 := by exact_mod_cast h7.1
    have h10 : -1 < n := by exact_mod_cast h7.2
    omega
  have hne0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have h11 : ε * (u - v) = 0 := by rw [h4, h8]; simp
  have := (mul_eq_zero.1 h11).resolve_left hne0
  linarith




/-- The loop `L̄_a ∪ (half circle)` is a Jordan curve (the Cayley picture of a line from `0` to `∞` in `ℍ`
closed up by a half of the real line). -/
theorem exists_jordan_closure (a : ℝ → UpperHalfPlane) (ha : Continuous a) (hai : Function.Injective a)
    (hap : Tendsto (fun t => ((a t : ℂ) - I) / ((a t : ℂ) + I)) atTop (𝓝 1))
    (ham : Tendsto (fun t => ((a t : ℂ) - I) / ((a t : ℂ) + I)) atBot (𝓝 (-1)))
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ J : Set ℂ, IsJordanCurve (toExt J) ∧
      (∀ s, ((a s : ℂ) - I) / ((a s : ℂ) + I) ∈ J) ∧
      (∀ z ∈ J, ‖z‖ < 1 → ∃ s, z = ((a s : ℂ) - I) / ((a s : ℂ) + I)) ∧
      (∀ z ∈ J, ‖z‖ = 1 → 0 ≤ ε * z.im) ∧ (∀ z ∈ J, ‖z‖ ≤ 1) := by
  set G : ℝ → ℂ := fun s => ((a s : ℂ) - I) / ((a s : ℂ) + I) with hGdef
  have hG : Continuous G := continuous_cayley.comp ha
  set φ : ℝ → ℝ := fun t => Real.tan (2 * Real.pi * t - Real.pi / 2) with hφdef
  set f₀ : ℝ → ℂ := fun t => G (φ t) with hf₀def
  have hpi := Real.pi_pos
  have hmaps : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), 2 * Real.pi * t - Real.pi / 2 ∈
      Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro t ht
    constructor <;> nlinarith [ht.1, ht.2]
  have hφc : ContinuousOn φ (Ioo 0 (1 / 2)) := by
    have h1 : ContinuousOn (fun t : ℝ => 2 * Real.pi * t - Real.pi / 2) (Ioo 0 (1 / 2)) := by fun_prop
    exact Real.continuousOn_tan_Ioo.comp h1 hmaps
  have hf₀c : ContinuousOn f₀ (Ioo 0 (1 / 2)) := hG.comp_continuousOn hφc
  have hlim0 : Tendsto f₀ (𝓝[>] 0) (𝓝 (-1)) := by
    have h1 : Tendsto (fun t : ℝ => 2 * Real.pi * t - Real.pi / 2) (𝓝[>] 0) (𝓝[>] (-(Real.pi / 2))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ => 2 * Real.pi * t - Real.pi / 2) (𝓝 0) (𝓝 (2 * Real.pi * 0 - Real.pi / 2)) :=
          (by fun_prop : Continuous fun t : ℝ => 2 * Real.pi * t - Real.pi / 2).tendsto 0
        simp only [mul_zero, zero_sub] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        show -(Real.pi / 2) < 2 * Real.pi * t - Real.pi / 2
        have : (0 : ℝ) < t := ht
        nlinarith
    exact ham.comp (Real.tendsto_tan_neg_pi_div_two.comp h1)
  have hlim1 : Tendsto f₀ (𝓝[<] (1 / 2)) (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ => 2 * Real.pi * t - Real.pi / 2) (𝓝[<] (1 / 2)) (𝓝[<] (Real.pi / 2)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ => 2 * Real.pi * t - Real.pi / 2) (𝓝 (1 / 2))
            (𝓝 (2 * Real.pi * (1 / 2) - Real.pi / 2)) :=
          (by fun_prop : Continuous fun t : ℝ => 2 * Real.pi * t - Real.pi / 2).tendsto _
        have e : 2 * Real.pi * (1 / 2) - Real.pi / 2 = Real.pi / 2 := by ring
        rw [e] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        show 2 * Real.pi * t - Real.pi / 2 < Real.pi / 2
        have : t < 1 / 2 := ht
        nlinarith
    exact hap.comp (Real.tendsto_tan_pi_div_two.comp h1)
  have hext : ContinuousOn (extendFrom (Ioo 0 (1 / 2)) f₀) (Icc 0 (1 / 2)) :=
    continuousOn_Icc_extendFrom_Ioo hf₀c hlim0 hlim1
  have e0 : extendFrom (Ioo (0 : ℝ) (1 / 2)) f₀ 0 = -1 :=
    extendFrom_eq (by rw [closure_Ioo (by norm_num)]; simp)
      (hlim0.mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self))
  have e1 : extendFrom (Ioo (0 : ℝ) (1 / 2)) f₀ (1 / 2) = 1 :=
    extendFrom_eq (by rw [closure_Ioo (by norm_num)]; simp)
      (hlim1.mono_left (nhdsWithin_mono _ Ioo_subset_Iio_self))
  have em : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), extendFrom (Ioo 0 (1 / 2)) f₀ t = f₀ t := by
    intro t ht
    exact extendFrom_eq (subset_closure ht) ((hf₀c.continuousAt (Ioo_mem_nhds ht.1 ht.2)).tendsto.mono_left
      nhdsWithin_le_nhds)
  set F : ℝ → ℂ := fun t => if t ≤ 1 / 2 then extendFrom (Ioo 0 (1 / 2)) f₀ t
    else Complex.exp (Complex.I * ((ε * Real.pi * (2 * t - 1) : ℝ) : ℂ)) with hFdef
  have hFA : ∀ t, t ≤ 1 / 2 → F t = extendFrom (Ioo 0 (1 / 2)) f₀ t := fun t ht => by
    simp only [hFdef]
    rw [ite_eq_left ht]
  have hFB : ∀ t, 1 / 2 ≤ t →
      F t = Complex.exp (Complex.I * ((ε * Real.pi * (2 * t - 1) : ℝ) : ℂ)) := by
    intro t ht
    rcases eq_or_lt_of_le ht with h | h
    · rw [← h, hFA _ le_rfl, e1]
      simp
    · simp only [hFdef]
      rw [ite_eq_right (not_le.2 h)]
  have hFcont : ContinuousOn F (Icc 0 1) := by
    have hA : ContinuousOn F (Icc 0 (1 / 2)) := hext.congr fun t ht => hFA t ht.2
    have hB : ContinuousOn F (Icc (1 / 2) 1) := by
      have : Continuous fun t : ℝ => Complex.exp (Complex.I * ((ε * Real.pi * (2 * t - 1) : ℝ) : ℂ)) := by
        fun_prop
      exact this.continuousOn.congr fun t ht => hFB t ht.1
    have := hA.union_of_isClosed hB isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at this
  have hFmid : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), F t = G (φ t) := fun t ht => by
    rw [hFA t ht.2.le, em t ht]
  have hF0 : F 0 = -1 := by
    rw [hFA 0 (by norm_num), e0]
  have hnorm_mid : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), ‖F t‖ < 1 := fun t ht => by
    rw [hFmid t ht]
    exact cayley_mem_disc _
  have hnorm_arc : ∀ t, 1 / 2 ≤ t → ‖F t‖ = 1 := fun t ht => by
    rw [hFB t ht]
    exact Complex.norm_exp_I_mul_ofReal _
  have hexp1 : Complex.exp (Complex.I * ((ε * Real.pi * 1 : ℝ) : ℂ)) = -1 := by
    rcases hε with rfl | rfl
    · rw [show Complex.I * (((1 : ℝ) * Real.pi * 1 : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I by push_cast; ring]
      exact Complex.exp_pi_mul_I
    · rw [show Complex.I * ((((-1 : ℝ)) * Real.pi * 1 : ℝ) : ℂ) = -((Real.pi : ℂ) * Complex.I) by
        push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
  have hF01 : F 0 = F 1 := by
    rw [hF0, hFB 1 (by norm_num)]
    rw [show (2 * (1 : ℝ) - 1) = 1 by norm_num, hexp1]
  have hz : ∀ r ∈ Ico (0 : ℝ) 1, r = 0 ∨ r ∈ Ioo (0 : ℝ) (1 / 2) ∨ (1 / 2 ≤ r ∧ r < 1) := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with h | h
    · left; exact h.symm
    · rcases lt_or_ge r (1 / 2) with h2 | h2
      · right; left; exact ⟨h, h2⟩
      · right; right; exact ⟨h2, hr.2⟩
  have hz' : ∀ r ∈ Icc (0 : ℝ) 1, r = 0 ∨ r ∈ Ioo (0 : ℝ) (1 / 2) ∨ 1 / 2 ≤ r := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with h | h
    · left; exact h.symm
    · rcases lt_or_ge r (1 / 2) with h2 | h2
      · right; left; exact ⟨h, h2⟩
      · right; right; exact h2
  have harc : ∀ r : ℝ, 1 / 2 ≤ r → r < 1 → (2 * r - 1) ∈ Ico (0 : ℝ) 1 := fun r h1 h2 =>
    ⟨by linarith, by linarith⟩
  have hFinj : InjOn F (Ico 0 1) := by
    intro s hs t ht hst
    rcases hz s hs with rfl | hs1 | hs1 <;> rcases hz t ht with rfl | ht1 | ht1
    · rfl
    · exfalso
      have := hnorm_mid t ht1
      rw [← hst, hF0] at this
      simp at this
    · exfalso
      have h := hst
      rw [hF0, hFB t ht1.1] at h
      have h' : Complex.exp (Complex.I * ((ε * Real.pi * (2 * t - 1) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((ε * Real.pi * 1 : ℝ) : ℂ)) := by rw [hexp1]; exact h.symm
      have := halfCircle_exp_injective hε (harc t ht1.1 ht1.2) ⟨zero_le_one, le_rfl⟩ h'
      linarith [ht1.2]
    · exfalso
      have := hnorm_mid s hs1
      rw [hst, hF0] at this
      simp at this
    · have h1 : G (φ s) = G (φ t) := by rw [← hFmid s hs1, ← hFmid t ht1]; exact hst
      have h2 := hai (cayley_injective h1)
      have hm1 := hmaps s hs1
      have hm2 := hmaps t ht1
      have h3 := Real.strictMonoOn_tan.injOn hm1 hm2 h2
      nlinarith [Real.pi_pos]
    · exfalso
      have h1 := hnorm_mid s hs1
      rw [hst, hnorm_arc t ht1.1] at h1
      exact lt_irrefl _ h1
    · exfalso
      have h := hst
      rw [hF0, hFB s hs1.1] at h
      have h' : Complex.exp (Complex.I * ((ε * Real.pi * (2 * s - 1) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((ε * Real.pi * 1 : ℝ) : ℂ)) := by rw [hexp1]; exact h
      have := halfCircle_exp_injective hε (harc s hs1.1 hs1.2) ⟨zero_le_one, le_rfl⟩ h'
      linarith [hs1.2]
    · exfalso
      have h1 := hnorm_mid t ht1
      rw [← hst, hnorm_arc s hs1.1] at h1
      exact lt_irrefl _ h1
    · rw [hFB s hs1.1, hFB t ht1.1] at hst
      have := halfCircle_exp_injective hε (harc s hs1.1 hs1.2)
        ⟨(harc t ht1.1 ht1.2).1, (harc t ht1.1 ht1.2).2.le⟩ hst
      linarith
  have hJ := isJordanCurve_of_loop hFcont hFinj hF01
  refine ⟨F '' Icc 0 1, hJ, ?_, ?_, ?_, ?_⟩
  · intro s
    have hs := Real.arctan_mem_Ioo s
    set t : ℝ := (Real.arctan s + Real.pi / 2) / (2 * Real.pi) with ht
    have ht0 : 0 < t := by rw [ht]; apply div_pos <;> linarith [hs.1]
    have ht1 : t < 1 / 2 := by
      rw [ht, div_lt_iff₀ (by positivity)]
      linarith [hs.2]
    refine ⟨t, ⟨ht0.le, by linarith⟩, ?_⟩
    rw [hFmid t ⟨ht0, ht1⟩]
    have : φ t = s := by
      show Real.tan (2 * Real.pi * t - Real.pi / 2) = s
      have : 2 * Real.pi * t - Real.pi / 2 = Real.arctan s := by
        rw [ht]
        field_simp
        ring
      rw [this, Real.tan_arctan]
    rw [this]
  · rintro _ ⟨t, ht, rfl⟩ hlt
    rcases hz' t ht with h | h | h
    · exfalso
      rw [h, hF0] at hlt
      simp at hlt
    · exact ⟨φ t, hFmid t h⟩
    · exfalso
      rw [hnorm_arc t h] at hlt
      exact lt_irrefl _ hlt
  · rintro _ ⟨t, ht, rfl⟩ hn
    rcases hz' t ht with h | h | h
    · rw [h, hF0]
      simp
    · exfalso
      have := hnorm_mid t h
      rw [hn] at this
      exact lt_irrefl _ this
    · rw [hFB t h, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
      have hu : 0 ≤ 2 * t - 1 ∧ 2 * t - 1 ≤ 1 := ⟨by linarith, by linarith [ht.2]⟩
      have hs : 0 ≤ Real.sin (Real.pi * (2 * t - 1)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      rcases hε with rfl | rfl
      · simpa using hs
      · have : Real.sin (-1 * Real.pi * (2 * t - 1)) = - Real.sin (Real.pi * (2 * t - 1)) := by
          rw [← Real.sin_neg]; congr 1; ring
        rw [this]; linarith
  · rintro _ ⟨t, ht, rfl⟩
    rcases hz' t ht with h | h | h
    · rw [h, hF0]; simp
    · exact (hnorm_mid t h).le
    · exact (hnorm_arc t h).le

end LowDimensionalTopology.Geometry.Teichmuller.CanonicalAxisSeparation
