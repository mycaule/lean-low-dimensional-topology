/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CornerLoopInteriorNormal
public import LowDimensionalTopology.Geometry.Teichmuller.RegularQuadraticArcRestriction

/-! An actual regular quadratic corner loop can be oriented positively
around its bounded Jordan region. Reversal preserves the very same sides,
their true quadratic phase, and all one-sided endpoint derivatives. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Complex
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC

open scoped Fin.CommRing in
/-- Reverse the cyclic order and the actual parameter of every side. -/
def reverseCornerLoop {n : ℕ} [NeZero n] (c : Fin n → ℝ → ℂ) : Fin n → ℝ → ℂ :=
  fun j t => c (-j - 1) (1 - t)

private theorem regularArc_reverse_derivWithin
    {φ : ℂ → ℂ} {c : ℝ → ℂ} (hc : IsRegularQuadraticArc φ c)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun t => c (1 - t)) (Icc 0 1) t = -derivWithin c (Icc 0 1) (1 - t) := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := by
    intro s hs
    constructor <;> linarith only [hs.1, hs.2]
  have hdC := (hc.1.differentiableOn (by simp) (1 - t) (hmem t ht)).hasDerivWithinAt
  have hdA : HasDerivWithinAt (fun s : ℝ => 1 - s) (-1) (Icc 0 1) t := by
    have hA : HasDerivAt (AffineMap.lineMap (1 : ℝ) 0) (0 - 1) t :=
      AffineMap.hasDerivAt_lineMap
    have heq : (AffineMap.lineMap (1 : ℝ) 0 : ℝ → ℝ) = fun s => 1 - s := by
      funext s
      rw [AffineMap.lineMap_apply_ring]
      ring
    rw [heq] at hA
    simpa only [zero_sub] using hA.hasDerivWithinAt
  have hdF := hdC.scomp t hdA hmem
  simpa only [Function.comp_def, neg_one_smul] using
    hdF.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

private theorem cornerLoop_simple_Ioc
    {n : ℕ} [NeZero n] {c : Fin n → ℝ → ℂ} (hc : b2_IsCornerLoop c)
    (i j : Fin n) {s t : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1)
    (heq : c i s = c j t) : i = j ∧ s = t := by
  by_cases hs1 : s = 1
  · by_cases ht1 : t = 1
    · subst s
      subst t
      rw [hc.2.2.1 i, hc.2.2.1 j] at heq
      have hij := (hc.2.2.2.1 (i + 1) (j + 1) 0 ⟨le_rfl, zero_lt_one⟩
        0 ⟨le_rfl, zero_lt_one⟩ heq).1
      exact ⟨add_right_cancel hij, rfl⟩
    · subst s
      rw [hc.2.2.1 i] at heq
      have hh := (hc.2.2.2.1 (i + 1) j 0 ⟨le_rfl, zero_lt_one⟩
        t ⟨ht.1.le, lt_of_le_of_ne ht.2 ht1⟩ heq).2
      exact (ht.1.ne' hh.symm).elim
  · by_cases ht1 : t = 1
    · subst t
      rw [hc.2.2.1 j] at heq
      have hh := (hc.2.2.2.1 i (j + 1) s ⟨hs.1.le, lt_of_le_of_ne hs.2 hs1⟩
        0 ⟨le_rfl, zero_lt_one⟩ heq).2
      exact (hs.1.ne' hh).elim
    · exact hc.2.2.2.1 i j s ⟨hs.1.le, lt_of_le_of_ne hs.2 hs1⟩
        t ⟨ht.1.le, lt_of_le_of_ne ht.2 ht1⟩ heq

private theorem inverse_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) : z⁻¹ ∈ slitPlane := by
  have hne := Complex.slitPlane_ne_zero hz
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  rcases hz with hre | him
  · left
    rw [Complex.inv_re]
    exact div_pos hre (Complex.normSq_pos.mpr hne)
  · right
    rw [Complex.inv_im]
    exact div_ne_zero (neg_ne_zero.mpr him) (Complex.normSq_pos.mpr hne).ne'

open scoped Fin.CommRing in
/-- Reversing the genuine regular quadratic sides preserves the complete
corner-loop conditions, including the two cyclic endpoint conventions. -/
theorem reverseCornerLoop_isCornerLoop
    {φ : ℂ → ℂ} {n : ℕ} [NeZero n] {c : Fin n → ℝ → ℂ}
    (hc : b2_IsCornerLoop c) (hreg : ∀ j, IsRegularQuadraticArc φ (c j)) :
    b2_IsCornerLoop (reverseCornerLoop c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ((hreg (-j - 1)).reverse.1.1).of_le (by simp)
  · intro j t ht
    exact (hreg (-j - 1)).reverse.1.2.2.1 t ht
  · intro j
    change c (-j - 1) (1 - 1) = c (-(j + 1) - 1) (1 - 0)
    rw [sub_self, sub_zero, hc.2.2.1 (-(j + 1) - 1)]
    congr 1
    abel
  · intro i j s hs t ht heq
    have hs' : 1 - s ∈ Ioc (0 : ℝ) 1 := by constructor <;> linarith only [hs.1, hs.2]
    have ht' : 1 - t ∈ Ioc (0 : ℝ) 1 := by constructor <;> linarith only [ht.1, ht.2]
    obtain ⟨hij, hst⟩ := cornerLoop_simple_Ioc hc (-i - 1) (-j - 1) hs' ht' heq
    refine ⟨?_, by linarith only [hst]⟩
    exact neg_injective (sub_left_injective hij)
  · intro j
    change derivWithin (fun t => c (-j - 1) (1 - t)) (Icc 0 1) 0 /
      derivWithin (fun t => c (-(j - 1) - 1) (1 - t)) (Icc 0 1) 1 ∈ slitPlane
    rw [regularArc_reverse_derivWithin (hreg (-j - 1)) 0 ⟨le_rfl, zero_le_one⟩,
      regularArc_reverse_derivWithin (hreg (-(j - 1) - 1)) 1 ⟨zero_le_one, le_rfl⟩,
      sub_zero, sub_self, neg_div_neg_eq]
    have hj : -(j - 1) - 1 = -j := by abel
    rw [hj]
    have hs := inverse_mem_slitPlane (hc.2.2.2.2 (-j))
    simpa only [inv_div] using hs

open scoped Fin.CommRing in
/-- Reversal retains precisely the same closed trace. -/
theorem reverseCornerLoop_trace
    {φ : ℂ → ℂ} {n : ℕ} [NeZero n] {c : Fin n → ℝ → ℂ}
    (hreg : ∀ j, IsRegularQuadraticArc φ (c j)) :
    (⋃ j, reverseCornerLoop c j '' Icc 0 1) = ⋃ j, c j '' Icc 0 1 := by
  have hside (j : Fin n) : reverseCornerLoop c j '' Icc (0 : ℝ) 1 = c (-j - 1) '' Icc 0 1 :=
    (hreg (-j - 1)).reverse.2
  simp_rw [hside]
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨-j - 1, hj⟩
  · rintro ⟨j, hj⟩
    refine ⟨-j - 1, ?_⟩
    have he : -(-j - 1) - 1 = j := by abel
    rwa [he]

open scoped Fin.CommRing in
/-- An actual regular corner loop, or its literal reversal, is positively
oriented around the supplied bounded Jordan region. -/
theorem exists_positive_regular_cornerLoop_orientation
    {φ : ℂ → ℂ} {n : ℕ} [NeZero n] {c : Fin n → ℝ → ℂ}
    (hc : b2_IsCornerLoop c) (hreg : ∀ j, IsRegularQuadraticArc φ (c j))
    {dom : Set ℂ} (hdo : IsOpen dom) (hdc : IsConnected dom)
    (hdb : Bornology.IsBounded dom) (hext : IsConnected (closure dom)ᶜ)
    (hfr : frontier dom = ⋃ j, c j '' Icc 0 1) :
    b2_IsPosBoundary c dom ∨ b2_IsPosBoundary (reverseCornerLoop c) dom := by
  let j : Fin n := 0
  let t : ℝ := 1 / 2
  have ht : t ∈ Ioo (0 : ℝ) 1 := by norm_num [t]
  rcases cornerLoop_inside_normal_or_opposite hc hdo hdb hext.isPreconnected hfr j t ht with hp | hm
  · exact Or.inl ⟨hdo, hdc, hdb, hext, hfr, j, t, ht, hp⟩
  · right
    have hrev := reverseCornerLoop_isCornerLoop hc hreg
    have hfr' : frontier dom = ⋃ j, reverseCornerLoop c j '' Icc 0 1 :=
      hfr.trans (reverseCornerLoop_trace hreg).symm
    let k : Fin n := -j - 1
    have hkj : -k - 1 = j := by dsimp only [k]; abel
    have ht' : 1 - t = t := by norm_num [t]
    have hd : deriv (reverseCornerLoop c k) t = -deriv (c j) t := by
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      change derivWithin (fun s => c (-k - 1) (1 - s)) (Icc 0 1) t = _
      rw [regularArc_reverse_derivWithin (hreg (-k - 1)) t (Ioo_subset_Icc_self ht), hkj, ht',
        derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    refine ⟨hdo, hdc, hdb, hext, hfr', k, t, ht, ?_⟩
    filter_upwards [hm] with ε hε
    change c (-k - 1) (1 - t) + (ε : ℂ) * I * deriv (reverseCornerLoop c k) t ∈ dom
    rw [hkj, ht', hd]
    simpa only [mul_neg, ← sub_eq_add_neg] using hε

end LowDimensionalTopology.Geometry.Teichmuller
