/-
Copyright (c) 2026 the gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
The winding comparison uses the public vendored LiZhongQC/Wu Xiaobin
jump and far-winding theorems; the smooth bisector identity follows
`QuadraticCornerLoopPolygon` in this project.
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticCornerLoopPolygon

/-! A bounded corner-loop Jordan region chooses one of the two actual
normal directions at every regular side point. No boundary orientation
is assumed. The connected exterior rules out both normals being exterior. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Complex Metric
open scoped Topology Real

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC

/-- Exterior winding vanishes before an orientation has been chosen. -/
theorem cornerLoop_winding_zero_outside
    {n : ℕ} [NeZero n] {c : Fin n → ℝ → ℂ} (hc : b2_IsCornerLoop c)
    {dom : Set ℂ} (hdb : Bornology.IsBounded dom)
    (hext : IsPreconnected (closure dom)ᶜ)
    (hfr : frontier dom = ⋃ j, c j '' Icc 0 1)
    {p : ℂ} (hp : p ∉ closure dom) (x₀ : ℝ) {Λ : ℝ → ℝ}
    (hΛ : b2_IsAngleFn (fun t => b2_loop c t - p) x₀ (x₀ + n) Λ) :
    Λ (x₀ + n) - Λ x₀ = 0 := by
  have hdisj : Disjoint (closure dom)ᶜ (range (b2_loop c)) := by
    rw [b2_loop_range hc, ← hfr]
    exact disjoint_compl_left_iff_subset.mpr frontier_subset_closure
  obtain ⟨R, hR⟩ := b2_wind_far hc
  obtain ⟨R', hR'⟩ := hdb.closure.subset_ball (0 : ℂ)
  let q : ℂ := ((|R| + |R'| + 1 : ℝ) : ℂ)
  have hqn : ‖q‖ = |R| + |R'| + 1 := by
    dsimp only [q]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hq : q ∈ (closure dom)ᶜ := by
    intro hq
    have hh := hR' hq
    rw [mem_ball, dist_zero_right, hqn] at hh
    linarith [le_abs_self R', abs_nonneg R]
  have hqR : q ∉ range (b2_loop c) := fun h => hdisj.le_bot ⟨hq, h⟩
  obtain ⟨Λq, hΛq⟩ := b2_exists_angleFn_loop hc x₀ (Or.inr hqR)
  rw [b2_wind_const hc hext hdisj hp hq hΛ hΛq]
  exact hR q (by rw [hqn]; linarith [le_abs_self R, abs_nonneg R']) x₀ Λq hΛq

open scoped Fin.CommRing in
/-- At every regular point of the actual corner loop, one of the two
opposite normal rays enters its bounded Jordan region. -/
theorem cornerLoop_inside_normal_or_opposite
    {n : ℕ} [NeZero n] {c : Fin n → ℝ → ℂ} (hc : b2_IsCornerLoop c)
    {dom : Set ℂ} (hdo : IsOpen dom) (hdb : Bornology.IsBounded dom)
    (hext : IsPreconnected (closure dom)ᶜ)
    (hfr : frontier dom = ⋃ j, c j '' Icc 0 1)
    (j : Fin n) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∀ᶠ ε : ℝ in 𝓝[>] 0, c j t + (ε : ℂ) * I * deriv (c j) t ∈ dom) ∨
      (∀ᶠ ε : ℝ in 𝓝[>] 0, c j t - (ε : ℂ) * I * deriv (c j) t ∈ dom) := by
  let x : ℝ := (((j.val : ℤ) : ℝ)) + t
  have hjj : ((j.val : ℤ) : Fin n) = j := by simp
  have hΓx : b2_loop c x = c j t := by
    rw [show x = (((j.val : ℤ) : ℝ)) + t from rfl,
      b2_loop_apply hc _ (Ioo_subset_Icc_self ht), hjj]
  have hfract : Int.fract x = t := by
    rw [show x = (((j.val : ℤ) : ℝ)) + t from rfl,
      Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨ht.1.le, ht.2⟩]
  have hfloor : ⌊x⌋ = (j.val : ℤ) := by
    rw [show x = (((j.val : ℤ) : ℝ)) + t from rfl,
      Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr ⟨ht.1.le, ht.2⟩, add_zero]
  have hfractne : Int.fract x ≠ 0 := by rw [hfract]; exact ht.1.ne'
  obtain ⟨hLR, hRd⟩ := b2_tan_of_fract_ne_zero c hfractne
  rw [hfloor, hfract, hjj] at hRd
  have hRne := (b2_tan_ne_zero hc x).1
  have hud : deriv (c j) t ≠ 0 := hRd ▸ hRne
  have hnu : 0 < ‖deriv (c j) t‖ := norm_pos_iff.mpr hud
  have hnuC : (‖deriv (c j) t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnu.ne'
  have hbis : exp (((arg (b2_tanR c x) +
        (π - arg (b2_tanR c x / b2_tanL c x)) / 2 : ℝ) : ℂ) * I) =
      ((‖deriv (c j) t‖⁻¹ : ℝ) : ℂ) * I * deriv (c j) t := by
    rw [hLR, div_self hRne, Complex.arg_one, hRd]
    have e1 := Complex.norm_mul_exp_arg_mul_I (deriv (c j) t)
    have e2 : exp (((arg (deriv (c j) t) + (π - 0) / 2 : ℝ) : ℂ) * I) =
        exp ((arg (deriv (c j) t) : ℂ) * I) * I := by
      rw [← b2_lc_exp_mul_exp (show arg (deriv (c j) t) + π / 2 =
        arg (deriv (c j) t) + (π - 0) / 2 by ring),
        show ((π / 2 : ℝ) : ℂ) = (π : ℂ) / 2 by push_cast; ring,
        Complex.exp_pi_div_two_mul_I]
    rw [e2]
    calc
      exp ((arg (deriv (c j) t) : ℂ) * I) * I =
          ((‖deriv (c j) t‖⁻¹ : ℝ) : ℂ) * I *
            ((‖deriv (c j) t‖ : ℂ) * exp ((arg (deriv (c j) t) : ℂ) * I)) := by
              push_cast
              field_simp [hnuC]
      _ = _ := by rw [e1]
  let w : ℂ := exp (((arg (b2_tanR c x) +
      (π - arg (b2_tanR c x / b2_tanL c x)) / 2 : ℝ) : ℂ) * I)
  obtain ⟨Λ, hΛ⟩ := b2_exists_angleFn_loop hc x (Or.inl rfl)
  have hjump := b2_lc_jump hc x hΛ one_pos (w := w) rfl
  obtain ⟨δ, hδ, hδsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hjump
  change 0 < δ at hδ
  let A : Set ℂ := (fun ε : ℝ => b2_loop c x + (ε : ℂ) * w) '' Ioo 0 δ
  let B : Set ℂ := (fun ε : ℝ => b2_loop c x + (ε : ℂ) * (-w)) '' Ioo 0 δ
  have hregions : dom ∪ (closure dom)ᶜ = (range (b2_loop c))ᶜ := by
    rw [b2_loop_range hc, ← hfr, hdo.frontier_eq]
    ext z
    simp only [mem_union, mem_compl_iff, Set.mem_sdiff]
    tauto
  have hdisj : Disjoint dom (closure dom)ᶜ :=
    disjoint_left.mpr (fun z hz hnot => hnot (subset_closure hz))
  have hA : IsPreconnected A :=
    isPreconnected_Ioo.image _ (by fun_prop)
  have hB : IsPreconnected B :=
    isPreconnected_Ioo.image _ (by fun_prop)
  have hAsub : A ⊆ dom ∪ (closure dom)ᶜ := by
    rintro z ⟨ε, hε, rfl⟩
    rw [hregions]
    exact (hδsmall hε).1.1
  have hBsub : B ⊆ dom ∪ (closure dom)ᶜ := by
    rintro z ⟨ε, hε, rfl⟩
    rw [hregions]
    exact (hδsmall hε).2.1
  have hAchoice := IsPreconnected.subset_or_subset hdo isClosed_closure.isOpen_compl hdisj hAsub hA
  have hBchoice := IsPreconnected.subset_or_subset hdo isClosed_closure.isOpen_compl hdisj hBsub hB
  have hsome : A ⊆ dom ∨ B ⊆ dom := by
    rcases hAchoice with ha | ha
    · exact Or.inl ha
    rcases hBchoice with hb | hb
    · exact Or.inr hb
    exfalso
    let ε : ℝ := δ / 2
    have hε : ε ∈ Ioo (0 : ℝ) δ := ⟨half_pos hδ, by dsimp only [ε]; linarith⟩
    have hp := ha (mem_image_of_mem _ hε)
    have hm := hb (mem_image_of_mem _ hε)
    have hj := hδsmall hε
    obtain ⟨Λp, hΛp⟩ := b2_exists_angleFn_loop hc x (Or.inr hj.1.1)
    obtain ⟨Λm, hΛm⟩ := b2_exists_angleFn_loop hc x (Or.inr hj.2.1)
    have hpzero := cornerLoop_winding_zero_outside hc hdb hext hfr hp x hΛp
    have hmzero := cornerLoop_winding_zero_outside hc hdb hext hfr hm x hΛm
    have hbp := hj.1.2 Λp hΛp
    have hbm := hj.2.2 Λm hΛm
    rw [hpzero, hLR, div_self hRne, Complex.arg_one] at hbp
    rw [hmzero, hLR, div_self hRne, Complex.arg_one] at hbm
    have hlow := (abs_le.mp hbp).1
    have hupp := (abs_le.mp hbm).2
    linarith [Real.pi_gt_three]
  have hnormal :
      (∀ᶠ ε : ℝ in 𝓝[>] 0, c j t + (ε : ℂ) * w ∈ dom) ∨
        (∀ᶠ ε : ℝ in 𝓝[>] 0, c j t + (ε : ℂ) * (-w) ∈ dom) := by
    rcases hsome with ha | hb
    · left
      filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
      rw [← hΓx]
      exact ha (mem_image_of_mem _ hε)
    · right
      filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
      rw [← hΓx]
      exact hb (mem_image_of_mem _ hε)
  have hscale : Tendsto (fun ε : ℝ => ε * ‖deriv (c j) t‖)
      (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [id_eq, zero_mul] using
        ((continuous_id.mul_const ‖deriv (c j) t‖).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos hε hnu
  rcases hnormal with hp | hm
  · left
    filter_upwards [hscale.eventually hp] with ε hε
    rw [show w = ((‖deriv (c j) t‖⁻¹ : ℝ) : ℂ) * I * deriv (c j) t from hbis] at hε
    convert hε using 2
    push_cast
    field_simp [hnuC]
  · right
    filter_upwards [hscale.eventually hm] with ε hε
    rw [show w = ((‖deriv (c j) t‖⁻¹ : ℝ) : ℂ) * I * deriv (c j) t from hbis] at hε
    convert hε using 2
    push_cast
    field_simp [hnuC]
    ring

end LowDimensionalTopology.Geometry.Teichmuller
