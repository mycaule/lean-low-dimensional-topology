/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsPointwisePeriod
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Positive logarithmic growth rates for the exact pants transfer matrices. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace LowDimensionalTopology.Geometry.Teichmuller

abbrev PantsRayParameter := Ioi (0 : ℝ)

theorem pantsRay_val_atTop : Tendsto (fun t : PantsRayParameter => t.val) atTop atTop := by
  refine tendsto_atTop.2 fun u => ?_
  filter_upwards [eventually_ge_atTop (⟨max u 1, lt_max_of_lt_right zero_lt_one⟩ : PantsRayParameter)] with t ht
  exact (le_max_left u 1).trans ht

/-- The actual positive function has the indicated logarithmic slope. -/
structure PantsLogRate (f : PantsRayParameter → ℝ) (r : ℝ) : Prop where
  positive : ∀ t, 0 < f t
  tendsto : Tendsto (fun t => Real.log (f t) / t.val) atTop (𝓝 r)

namespace PantsLogRate
variable {f g : PantsRayParameter → ℝ} {r s : ℝ}

theorem congr (h : PantsLogRate f r) {g : PantsRayParameter → ℝ} (he : ∀ t, f t = g t) :
    PantsLogRate g r := by
  have hfg : f = g := funext he
  rwa [hfg] at h

theorem constant (c : ℝ) (hc : 0 < c) : PantsLogRate (fun _ => c) 0 :=
  ⟨fun _ => hc, tendsto_const_nhds.div_atTop pantsRay_val_atTop⟩

theorem exponential (a : ℝ) : PantsLogRate (fun t => Real.exp (a * t.val)) a := by
  refine ⟨fun _ => Real.exp_pos _, ?_⟩
  convert (tendsto_const_nhds : Tendsto (fun _ : PantsRayParameter => a) atTop (𝓝 a)) using 1
  funext t
  rw [Real.log_exp, mul_div_cancel_right₀ _ t.property.ne']

theorem mul (hf : PantsLogRate f r) (hg : PantsLogRate g s) :
    PantsLogRate (fun t => f t * g t) (r + s) := by
  refine ⟨fun t => mul_pos (hf.positive t) (hg.positive t), ?_⟩
  have hh := hf.tendsto.add hg.tendsto
  convert hh using 1
  funext t
  rw [Real.log_mul (hf.positive t).ne' (hg.positive t).ne', add_div]

theorem div (hf : PantsLogRate f r) (hg : PantsLogRate g s) :
    PantsLogRate (fun t => f t / g t) (r - s) := by
  refine ⟨fun t => div_pos (hf.positive t) (hg.positive t), ?_⟩
  have hh := hf.tendsto.sub hg.tendsto
  convert hh using 1
  funext t
  rw [Real.log_div (hf.positive t).ne' (hg.positive t).ne', sub_div]

theorem root (hf : PantsLogRate f r) : PantsLogRate (fun t => Real.sqrt (f t)) (r / 2) := by
  refine ⟨fun t => Real.sqrt_pos_of_pos (hf.positive t), ?_⟩
  convert hf.tendsto.div_const 2 using 1
  funext t
  rw [Real.log_sqrt (hf.positive t).le]
  ring

private theorem log_add_bounds (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    max (Real.log a) (Real.log b) ≤ Real.log (a + b) ∧
      Real.log (a + b) ≤ max (Real.log a) (Real.log b) + Real.log 2 := by
  refine ⟨max_le (Real.log_le_log ha (by linarith)) (Real.log_le_log hb (by linarith)), ?_⟩
  rcases le_total a b with h | h
  · rw [max_eq_right (Real.log_le_log ha h)]
    have hh := Real.log_le_log (add_pos ha hb) (show a + b ≤ 2 * b by linarith)
    rw [Real.log_mul (by norm_num) hb.ne'] at hh
    linarith
  · rw [max_eq_left (Real.log_le_log hb h)]
    have hh := Real.log_le_log (add_pos ha hb) (show a + b ≤ 2 * a by linarith)
    rw [Real.log_mul (by norm_num) ha.ne'] at hh
    linarith

theorem add (hf : PantsLogRate f r) (hg : PantsLogRate g s) :
    PantsLogRate (fun t => f t + g t) (max r s) := by
  refine ⟨fun t => add_pos (hf.positive t) (hg.positive t), ?_⟩
  have hlo := hf.tendsto.max hg.tendsto
  have hhi : Tendsto (fun t => max (Real.log (f t) / t.val) (Real.log (g t) / t.val) +
      Real.log 2 / t.val) atTop (𝓝 (max r s)) := by
    simpa only [add_zero] using hlo.add (tendsto_const_nhds.div_atTop pantsRay_val_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · exact Filter.Eventually.of_forall fun t => by
      rw [max_div_div_right t.property.le]
      exact div_le_div_of_nonneg_right (log_add_bounds _ _ (hf.positive t) (hg.positive t)).1 t.property.le
  · exact Filter.Eventually.of_forall fun t => by
      rw [max_div_div_right t.property.le, ← add_div]
      exact div_le_div_of_nonneg_right (log_add_bounds _ _ (hf.positive t) (hg.positive t)).2 t.property.le

theorem of_tendsto_pos {c : ℝ} (hp : ∀ t, 0 < f t) (hc : 0 < c)
    (h : Tendsto f atTop (𝓝 c)) : PantsLogRate f 0 := by
  refine ⟨hp, ?_⟩
  exact ((Real.continuousAt_log hc.ne').tendsto.comp h).div_atTop pantsRay_val_atTop

theorem cosh (a : ℝ) : PantsLogRate (fun t => Real.cosh (a * t.val)) |a| := by
  have hh := ((exponential a).add (exponential (-a))).div (constant 2 (by norm_num))
  have he : max a (-a) - 0 = |a| := by rw [sub_zero, ← abs_eq_max_neg]
  rw [he] at hh
  apply hh.congr
  intro t
  rw [Real.cosh_eq]
  congr 2
  ring

theorem sinh (a : ℝ) (ha : 0 < a) : PantsLogRate (fun t => Real.sinh (a * t.val)) a := by
  let h : PantsRayParameter → ℝ := fun t => 1 - Real.exp ((-2 * a) * t.val)
  have hp (t : PantsRayParameter) : 0 < h t :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) t.property))
  have he : Tendsto (fun t : PantsRayParameter => Real.exp ((-2 * a) * t.val)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (pantsRay_val_atTop.const_mul_atTop_of_neg (by linarith))
  have hz : PantsLogRate h 0 := of_tendsto_pos hp zero_lt_one (by simpa only [sub_zero] using tendsto_const_nhds.sub he)
  have hh := ((exponential a).mul hz).div (constant 2 (by norm_num))
  simp only [add_zero, sub_zero] at hh
  apply hh.congr
  intro t
  rw [Hyperbolic.seam_sinh_exp_factor]
  dsimp only [h]
  rw [show (-2 * a) * t.val = -2 * (a * t.val) by ring]
  ring

end PantsLogRate
end LowDimensionalTopology.Geometry.Teichmuller
