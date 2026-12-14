/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.SensePreservingLocalWinding
public import LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.BigonPush

/-!
# The locally constant winding sign of a plane embedding

The Jordan winding theorem is imported from the credited
google-deepmind/formal-papers source `PaperLib/Topology/SurfaceMappingClass/BigonPush.lean`.
The logarithmic homotopy lemmas are those of Wu Xiaobin's LiZhongQC library.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Metric Topology
open scoped Real ComplexConjugate

namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis
open LiZhongQC

/-- The integer increment of every sufficiently small image circle. -/
def HasLocalWindingAt (f : ℂ → ℂ) (p : ℂ) (d : ℤ) : Prop :=
  ∃ r > 0, ∀ ρ : ℝ, 0 < ρ → ρ < r → ∀ L : ℝ → ℂ,
    ContinuousOn L (Icc 0 1) →
    (∀ t ∈ Icc (0 : ℝ) 1,
      Complex.exp (L t) = f (p + ρ * Complex.exp (2 * π * I * t)) - f p) →
    L 1 - L 0 = d * (2 * π * I)

theorem hasLocalWindingAt_one_iff {f : ℂ → ℂ} {p : ℂ} :
    HasLocalWindingAt f p 1 ↔ HasPositiveLocalWindingAt f p := by
  simp only [HasLocalWindingAt, HasPositiveLocalWindingAt, Int.cast_one, one_mul]

private theorem signCircle_dist (p : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    dist (p + ρ * Complex.exp (2 * π * I * t)) p = ρ := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_exp]
  simp [abs_of_pos hρ]

theorem HasLocalWindingAt.congr_on
    {f g : ℂ → ℂ} {p : ℂ} {d : ℤ} {U : Set ℂ}
    (hf : HasLocalWindingAt f p d) (hU : IsOpen U) (hp : p ∈ U)
    (heq : EqOn f g U) : HasLocalWindingAt g p d := by
  obtain ⟨r, hr, hw⟩ := hf
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU p hp
  refine ⟨min r ε, lt_min hr hε, ?_⟩
  intro ρ hρ hρmin L hL hLe
  apply hw ρ hρ (hρmin.trans_le (min_le_left _ _)) L hL
  intro t ht
  have hcircle : p + ρ * Complex.exp (2 * π * I * t) ∈ U := by
    apply hεU
    rw [mem_ball, signCircle_dist p hρ t]
    exact hρmin.trans_le (min_le_right _ _)
  rw [heq hcircle, heq hp]
  exact hLe t ht

private theorem conj_reversed_windingCircle (p : ℂ) (ρ t : ℝ) :
    conj (conj p + ρ * Complex.exp (2 * π * I * ((1 - t : ℝ) : ℂ))) =
      p + ρ * Complex.exp (2 * π * I * t) := by
  have he : conj (2 * π * I * ((1 - t : ℝ) : ℂ)) =
      2 * π * I * t - 2 * π * I := by
    apply Complex.ext
    · simp
    · simp
      ring
  rw [map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal, ← Complex.exp_conj, he,
    Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

/-- Reflection of the source reverses the local winding integer. -/
theorem HasLocalWindingAt.precomp_conj
    {f : ℂ → ℂ} {p : ℂ} {d : ℤ} (hw : HasLocalWindingAt f p d) :
    HasLocalWindingAt (f ∘ conj) (conj p) (-d) := by
  obtain ⟨r, hr, hwind⟩ := hw
  refine ⟨r, hr, ?_⟩
  intro ρ hρ hρr L hL hLe
  let M : ℝ → ℂ := fun t => L (1 - t)
  have hM : ContinuousOn M (Icc 0 1) :=
    hL.comp (continuous_const.sub continuous_id).continuousOn
      (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have hMe (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Complex.exp (M t) = f (p + ρ * Complex.exp (2 * π * I * t)) - f p := by
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa only [M, Function.comp_apply, conj_reversed_windingCircle, Complex.conj_conj]
      using hLe (1 - t) ht'
  have hchange := hwind ρ hρ hρr M hM hMe
  simp only [M, sub_zero, sub_self] at hchange
  rw [Int.cast_neg, neg_mul]
  linear_combination -hchange

/-- Moving the centre of a small circle inside an injective coordinate
neighborhood preserves the winding increment. -/
theorem HasLocalWindingAt.eventually
    {f : ℂ → ℂ} {U : Set ℂ} {p : ℂ} {d : ℤ}
    (hw : HasLocalWindingAt f p d) (hU : IsOpen U) (hp : p ∈ U)
    (hc : ContinuousOn f U) (hi : InjOn f U) :
    ∀ᶠ q in 𝓝 p, HasLocalWindingAt f q d := by
  obtain ⟨r, hr, hwind⟩ := hw
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU p hp
  filter_upwards [Metric.ball_mem_nhds p (by positivity : 0 < ε / 4)] with q hq
  refine ⟨min r (ε / 4), lt_min hr (by positivity), ?_⟩
  intro ρ hρ hρmin L hL hLe
  have hρr : ρ < r := hρmin.trans_le (min_le_left _ _)
  have hρε : ρ < ε / 4 := hρmin.trans_le (min_le_right _ _)
  let c : ℝ → ℂ := fun s => p + (s : ℂ) * (q - p)
  have hcU (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : c s ∈ U := by
    apply hεU
    rw [mem_ball, dist_eq_norm]
    have hnorm : ‖c s - p‖ = s * ‖q - p‖ := by
      simp only [c, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hs.1]
    rw [hnorm]
    have hqp : ‖q - p‖ < ε / 4 := by simpa only [mem_ball, dist_eq_norm] using hq
    have hmul := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg (q - p))
    nlinarith
  have hcircleU (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
      c s + ρ * Complex.exp (2 * π * I * t) ∈ U := by
    apply hεU
    have hnorm : dist (c s) p ≤ ‖q - p‖ := by
      rw [dist_eq_norm]
      simp only [c, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hs.1]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hs.2 (norm_nonneg (q - p))
    have hqp : ‖q - p‖ < ε / 4 := by simpa only [mem_ball, dist_eq_norm] using hq
    have htri := dist_triangle (c s + ρ * Complex.exp (2 * π * I * t)) (c s) p
    rw [signCircle_dist (c s) hρ t] at htri
    exact mem_ball.mpr (by linarith)
  let H : ℝ → ℝ → ℂ := fun s t =>
    f (c s + ρ * Complex.exp (2 * π * I * t)) - f (c s)
  have hHc : ContinuousOn (Function.uncurry H) (Icc 0 1 ×ˢ Icc 0 1) := by
    apply ContinuousOn.sub
    · exact hc.comp (by dsimp [c]; fun_prop) (fun st hst => hcircleU st.1 hst.1 st.2)
    · exact hc.comp (by dsimp [c]; fun_prop) (fun st hst => hcU st.1 hst.1)
  have hHne (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
      (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) : H s t ≠ 0 := by
    intro he
    have heq := hi (hcircleU s hs t) (hcU s hs) (sub_eq_zero.mp he)
    have hd := signCircle_dist (c s) hρ t
    rw [heq, dist_self] at hd
    exact hρ.ne' hd.symm
  have hHper (s : ℝ) : H s 1 = H s 0 := by simp [H]
  have hH0 (t : ℝ) : H 0 t = f (p + ρ * Complex.exp (2 * π * I * t)) - f p := by
    simp [H, c]
  have hH1 (t : ℝ) : H 1 t = f (q + ρ * Complex.exp (2 * π * I * t)) - f q := by
    simp [H, c]
  have hαc : ContinuousOn (H 0) (Icc 0 1) :=
    hHc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨by simp, ht⟩)
  obtain ⟨M, hM, hMe⟩ := exists_continuousOn_log_lift hαc (hHne 0 (by simp))
  have hMw : M 1 - M 0 = d * (2 * π * I) :=
    hwind ρ hρ hρr M hM (by simpa only [hH0, sub_zero] using hMe)
  have hchange := lift_change_eq_of_homotopy hHc (fun s _ => hHper s) hHne hM hL hMe
    (by simpa only [hH1, sub_zero] using hLe)
  exact hchange.symm.trans hMw

/-- A local embedding cannot have two different local winding integers. -/
theorem HasLocalWindingAt.unique
    {f : ℂ → ℂ} {U : Set ℂ} {p : ℂ} {d e : ℤ}
    (hd : HasLocalWindingAt f p d) (he : HasLocalWindingAt f p e)
    (hU : IsOpen U) (hp : p ∈ U) (hc : ContinuousOn f U) (hi : InjOn f U) : d = e := by
  obtain ⟨r, hr, hwind⟩ := hd
  obtain ⟨s, hs, hwind'⟩ := he
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU p hp
  let ρ := min r (min s ε) / 2
  have hmin : 0 < min r (min s ε) := lt_min hr (lt_min hs hε)
  have hρ : 0 < ρ := half_pos hmin
  have hρmin : ρ < min r (min s ε) := half_lt_self hmin
  have hcircleU (t : ℝ) : p + ρ * Complex.exp (2 * π * I * t) ∈ U := by
    apply hεU
    rw [mem_ball, signCircle_dist p hρ t]
    exact hρmin.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let α : ℝ → ℂ := fun t => f (p + ρ * Complex.exp (2 * π * I * t))
  have hαc : ContinuousOn α (Icc 0 1) := hc.comp (by fun_prop) (fun t _ => hcircleU t)
  have hαne (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) : α t ≠ f p := by
    intro heq
    have he' := hi (hcircleU t) hp heq
    have hdist := signCircle_dist p hρ t
    rw [he', dist_self] at hdist
    exact hρ.ne' hdist.symm
  obtain ⟨L, hL, hLe⟩ := exists_continuousOn_log_lift hαc hαne
  have hd' := hwind ρ hρ (hρmin.trans_le (min_le_left _ _)) L hL hLe
  have he' := hwind' ρ hρ
    (hρmin.trans_le ((min_le_right _ _).trans (min_le_left _ _))) L hL hLe
  have hi' := congrArg Complex.im (hd'.symm.trans he')
  have hconst : (2 * π * I : ℂ) = ((2 * π : ℝ) : ℂ) * I := by push_cast; rfl
  rw [hconst] at hi'
  simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, mul_one] at hi'
  exact_mod_cast mul_right_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) hi'

end LowDimensionalTopology.Geometry.Auxiliary.Analysis
