/-
Copyright (c) 2026 Wu Xiaobin and the gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
The smooth-point bisector calculation is adapted from the vendored
LiZhongQC `b2_wind_loop_in`; the public winding theorems supply the proof.
-/
module

public import LowDimensionalTopology.External.LiZhongQC.Ch07.S25_QuadraticDifferentials

/-! A single positive side determines all normal sides of an actual regular
corner loop. This supplies the full positivity field needed by `PhiPolygon`
from the weaker one-point boundary orientation used in the winding theorem. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Complex
open scoped Topology Real

namespace LowDimensionalTopology.Geometry.Teichmuller

open LiZhongQC

open scoped Fin.CommRing in
/-- The original corner loop's one positive normal side fixes the normal
side along every side and at every interior parameter. -/
theorem cornerLoop_positive_normal_of_positive_boundary
    {n : ℕ} [NeZero n] {c : Fin n → ℝ → ℂ} (hc : b2_IsCornerLoop c)
    {dom : Set ℂ} (hD : b2_IsPosBoundary c dom) (j : Fin n)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, c j t + (ε : ℂ) * I * deriv (c j) t ∈ dom := by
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
  obtain ⟨Λ, hΛ⟩ := b2_exists_angleFn_loop hc x (Or.inl rfl)
  have hΛchange := b2_bwa_loop hc hD x hΛ
  rw [hLR, div_self hRne, Complex.arg_one, sub_zero] at hΛchange
  have hsmall := b2_lc_jump hc x hΛ one_pos rfl
  have hnormal : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      c j t + (ε : ℂ) * (((‖deriv (c j) t‖⁻¹ : ℝ) : ℂ) * I * deriv (c j) t)
        ∈ dom := by
    filter_upwards [hsmall] with ε hε
    rw [hΓx, hbis] at hε
    by_contra hout
    have hclosure : c j t + (ε : ℂ) *
        (((‖deriv (c j) t‖⁻¹ : ℝ) : ℂ) * I * deriv (c j) t) ∉ closure dom := by
      intro hcl
      apply hε.1.1
      rw [b2_loop_range hc, ← hD.2.2.2.2.1]
      exact ⟨hcl, by rwa [hD.1.interior_eq]⟩
    obtain ⟨Θ, hΘ⟩ := b2_exists_angleFn_loop hc x
      (q := c j t + (ε : ℂ) *
        (((‖deriv (c j) t‖⁻¹ : ℝ) : ℂ) * I * deriv (c j) t)) (Or.inr hε.1.1)
    have hzero := b2_wind_loop_out hc hD hclosure x hΘ
    have hbound := hε.1.2 Θ hΘ
    rw [hLR, div_self hRne, Complex.arg_one, hΛchange, hzero] at hbound
    have hpi := Real.pi_gt_three
    have hh := (abs_le.mp hbound).1
    linarith
  have hscale : Tendsto (fun ε : ℝ => ε * ‖deriv (c j) t‖)
      (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [id_eq, zero_mul] using
        ((continuous_id.mul_const ‖deriv (c j) t‖).tendsto 0).mono_left
          nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos hε hnu
  filter_upwards [hscale.eventually hnormal] with ε hε
  convert hε using 2
  push_cast
  field_simp [hnuC]

/-- A finite regular corner loop with genuine straight quadratic sides and
one positive normal side supplies the complete original `PhiPolygon`. -/
def phiPolygonOfPositiveCornerLoop
    {φ : ℂ → ℂ} {n : ℕ} [NeZero n] (c : Fin n → ℝ → ℂ)
    (hc : b2_IsCornerLoop c) (dom : Set ℂ) (hJ : IsJordanDomain dom)
    (hD : b2_IsPosBoundary c dom) (hclosure : closure dom ⊆ unitDisc)
    (hstraight : ∀ j, IsPhiStraightArc φ (c j) 0 1) : PhiPolygon φ n where
  dom := dom
  vert j := c j 0
  side := c
  angle j := π - b2_extAngle c j
  isJordan := hJ
  closure_sub := hclosure
  side_straight j := ⟨hstraight j, hc.1 j⟩
  side_start _ := rfl
  side_end := hc.2.2.1
  frontier_eq := hD.2.2.2.2.1
  angle_mem j := by
    have harg := Complex.mem_slitPlane_iff_arg.mp (hc.2.2.2.2 j)
    have hlt := lt_of_le_of_ne
      (arg_le_pi (derivWithin (c j) (Icc 0 1) 0 /
        derivWithin (c (j - 1)) (Icc 0 1) 1)) harg.1
    have hgt := neg_pi_lt_arg
      (derivWithin (c j) (Icc 0 1) 0 / derivWithin (c (j - 1)) (Icc 0 1) 1)
    dsimp only [b2_extAngle]
    constructor <;> linarith
  angle_def j := by
    let u := derivWithin (c j) (Icc 0 1) 0
    let v := derivWithin (c (j - 1)) (Icc 0 1) 1
    have hu : u ≠ 0 := hc.2.1 j 0 ⟨le_rfl, zero_le_one⟩
    have hv : v ≠ 0 := hc.2.1 (j - 1) 1 ⟨zero_le_one, le_rfl⟩
    have hw : u / v ≠ 0 := div_ne_zero hu hv
    have hcoe : ((arg (-v / u) : ℝ) : Real.Angle) =
        ((π - arg (u / v) : ℝ) : Real.Angle) := by
      have he : -v / u = -(u / v)⁻¹ := by rw [inv_div, neg_div]
      rw [he, arg_neg_coe_angle (inv_ne_zero hw), arg_inv_coe_angle,
        Real.Angle.coe_sub]
      abel
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hcoe
    refine ⟨-k, ?_⟩
    dsimp only [b2_extAngle]
    change π - arg (u / v) = arg (-v / u) + 2 * ((-k : ℤ) : ℝ) * π
    push_cast
    linarith [hk]
  positive j t ht := cornerLoop_positive_normal_of_positive_boundary hc hD j t ht
  simple := hc.2.2.2.1

end LowDimensionalTopology.Geometry.Teichmuller
