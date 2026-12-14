/-
Copyright (c) 2026 Wu Xiaobin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wu Xiaobin, the gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.SensePreservingLocalWinding

/-!
# Positive local winding of the actual local inverse

The logarithmic loop homotopy adapts the argument in Wu Xiaobin's
`LiZhongQC/Ch01/S08_Compactness.lean`, pinned upstream commit
`1c0d5473c020b66ed5106331a38a61536760b9b2`, Apache-2.0. Here its direction is
reversed: a known positive image circle is deformed to an arbitrary small
target circle, and the given local inverse is applied throughout.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Metric Filter Topology
open scoped Real

namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis
open LiZhongQC

private theorem inverseWindingCircle_dist (p : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    dist (p + ρ * Complex.exp (2 * π * I * t)) p = ρ := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_exp]
  simp [abs_of_pos hρ]

/-- A positive local homeomorphism has a positive actual local inverse at
the corresponding point. The homotopy stays inside the stated target. -/
theorem HasPositiveLocalWindingAt.localInverse
    {e : OpenPartialHomeomorph ℂ ℂ} {p : ℂ}
    (hf : HasPositiveLocalWindingAt e p) (hp : p ∈ e.source) :
    HasPositiveLocalWindingAt e.symm (e p) := by
  let q := e p
  obtain ⟨rF, hrF, hFw⟩ := hf
  obtain ⟨R, hR, hRV⟩ := Metric.isOpen_iff.mp e.open_target q (e.map_source hp)
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hrV : closedBall q r ⊆ e.target :=
    (closedBall_subset_ball (half_lt_self hR)).trans hRV
  have hfc : ContinuousAt e p := e.continuousOn.continuousAt (e.open_source.mem_nhds hp)
  obtain ⟨δ, hδ, hδmap⟩ := Metric.continuousAt_iff.mp hfc r hr
  obtain ⟨η, hη, hηU⟩ := Metric.isOpen_iff.mp e.open_source p hp
  let ε := min rF (min δ η) / 2
  have hmin : 0 < min rF (min δ η) := lt_min hrF (lt_min hδ hη)
  have hε : 0 < ε := half_pos hmin
  have hεmin : ε < min rF (min δ η) := half_lt_self hmin
  have hεF : ε < rF := hεmin.trans_le (min_le_left _ _)
  have hεδ : ε < δ := hεmin.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεη : ε < η := hεmin.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let c : ℝ → ℂ := fun t => p + ε * Complex.exp (2 * π * I * t)
  have hcU (t : ℝ) : c t ∈ e.source := by
    apply hηU
    rw [mem_ball, inverseWindingCircle_dist p hε]
    exact hεη
  have hcne (t : ℝ) : c t ≠ p := by
    intro he
    have hd := inverseWindingCircle_dist p hε t
    change dist (c t) p = ε at hd
    rw [he, dist_self] at hd
    exact hε.ne' hd.symm
  let α : ℝ → ℂ := fun t => e (c t)
  have hαc : ContinuousOn α (Icc 0 1) :=
    e.continuousOn.comp (by dsimp [c]; fun_prop) (fun t _ => hcU t)
  have hαne (t : ℝ) : α t ≠ q := fun he => hcne t (e.injOn (hcU t) hp he)
  have hαr (t : ℝ) : dist (α t) q < r :=
    hδmap (by rw [inverseWindingCircle_dist p hε]; exact hεδ)
  obtain ⟨L, hLc, hLe⟩ := exists_continuousOn_log_lift hαc (fun t _ => hαne t)
  have hLchange : L 1 - L 0 = 2 * π * I := hFw ε hε hεF L hLc hLe
  have hLper : L 1 = L 0 + 2 * π * I := by linear_combination hLchange
  have hLbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (L t).re ≤ Real.log r := by
    have hn : Real.exp (L t).re = ‖α t - q‖ := by
      rw [← Complex.norm_exp, hLe t ht]
    calc
      (L t).re = Real.log ‖α t - q‖ := by rw [← hn, Real.log_exp]
      _ ≤ Real.log r := Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr (hαne t)))
        (by simpa only [dist_eq_norm] using (hαr t).le)
  refine ⟨r, hr, ?_⟩
  intro ρ hρ hρr N hNc hNe
  let Z : ℝ → ℝ → ℂ := fun s t =>
    (1 - (s : ℂ)) * L t + (s : ℂ) * ((Real.log ρ : ℂ) + 2 * π * I * t)
  let H : ℝ → ℝ → ℂ := fun s t => q + Complex.exp (Z s t)
  have hZc : ContinuousOn (Function.uncurry Z) (Icc 0 1 ×ˢ Icc 0 1) := by
    have hs : Continuous (fun st : ℝ × ℝ => (st.1 : ℂ)) := by fun_prop
    have ht : Continuous (fun st : ℝ × ℝ =>
        (Real.log ρ : ℂ) + 2 * π * I * (st.2 : ℂ)) := by fun_prop
    have hL : ContinuousOn (fun st : ℝ × ℝ => L st.2) (Icc 0 1 ×ˢ Icc 0 1) :=
      hLc.comp continuous_snd.continuousOn (fun st hst => hst.2)
    exact ((continuousOn_const.sub hs.continuousOn).mul hL).add
      (hs.continuousOn.mul ht.continuousOn)
  have hHc : ContinuousOn (Function.uncurry H) (Icc 0 1 ×ˢ Icc 0 1) :=
    continuousOn_const.add (Complex.continuous_exp.comp_continuousOn hZc)
  have hHne (s t : ℝ) : H s t ≠ q := by
    intro he
    have hz : Complex.exp (Z s t) = 0 := by
      change q + Complex.exp (Z s t) = q at he
      linear_combination he
    exact Complex.exp_ne_zero _ hz
  have hZre (s t : ℝ) : (Z s t).re =
      (1 - s) * (L t).re + s * Real.log ρ := by
    simp only [Z, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
      Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im,
      Complex.I_re, Complex.I_im, Complex.mul_im, Complex.re_ofNat,
      Complex.im_ofNat]
    ring
  have hHV (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : H s t ∈ e.target := by
    apply hrV
    simp only [mem_closedBall, dist_eq_norm, H, add_sub_cancel_left, Complex.norm_exp, hZre]
    have hρlog : Real.log ρ ≤ Real.log r := Real.log_le_log hρ hρr.le
    have hbound : (1 - s) * (L t).re + s * Real.log ρ ≤ Real.log r := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr (hLbound t ht)),
        mul_nonneg hs.1 (sub_nonneg.mpr hρlog)]
    exact (Real.exp_le_exp.mpr hbound).trans_eq (Real.exp_log hr)
  have hHper (s : ℝ) : H s 1 = H s 0 := by
    have he : Z s 1 = Z s 0 + 2 * π * I := by
      simp only [Z, hLper, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
        add_zero]
      ring
    simp only [H, he, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hH0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : H 0 t = α t := by
    simp [H, Z, hLe t ht]
  have hH1 (t : ℝ) : H 1 t = q + ρ * Complex.exp (2 * π * I * t) := by
    simp only [H, Z, Complex.ofReal_one, sub_self, zero_mul, one_mul, zero_add]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ]
  let M : ℝ → ℂ := fun t => (Real.log ε : ℂ) + 2 * π * I * t
  have hMc : ContinuousOn M (Icc 0 1) := by dsimp [M]; fun_prop
  have hMe (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Complex.exp (M t) = e.symm (H 0 t) - p := by
    rw [hH0 t ht]
    change Complex.exp (M t) = e.symm (e (c t)) - p
    rw [e.left_inv (hcU t)]
    simp only [M, c, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hε,
      add_sub_cancel_left]
  have hNe' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Complex.exp (N t) = e.symm (H 1 t) - p := by
    rw [hH1]
    simpa only [q, e.left_inv hp] using hNe t ht
  have hJc : ContinuousOn (Function.uncurry (fun s t => e.symm (H s t)))
      (Icc 0 1 ×ˢ Icc 0 1) :=
    e.symm.continuousOn.comp hHc (fun st hst => hHV st.1 hst.1 st.2 hst.2)
  have hJne (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : e.symm (H s t) ≠ p := by
    intro he
    apply hHne s t
    apply e.symm.injOn (hHV s hs t ht) (e.map_source hp)
    simpa only [q, e.left_inv hp] using he
  have hchange := lift_change_eq_of_homotopy hJc
    (fun s _ => congrArg e.symm (hHper s)) hJne hMc hNc hMe hNe'
  calc
    N 1 - N 0 = M 1 - M 0 := hchange.symm
    _ = 2 * π * I := by simp [M]

end LowDimensionalTopology.Geometry.Auxiliary.Analysis
