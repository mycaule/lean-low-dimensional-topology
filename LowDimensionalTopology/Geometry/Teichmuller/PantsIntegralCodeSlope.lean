/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsIntegralMatrixRates

/-! Quarter-integral slopes of the actual cyclic minimum of a fixed pants code. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace LowDimensionalTopology.Geometry.Teichmuller

variable {J : Type}
local notation "P₁" => (J → Ioi (0 : ℝ)) × (J → ℝ)

/-- The attained cyclic minimum, for the original distance functions of the code. -/
def pantsCodeMinimum (p : PantsPeriodCode J) (x : P₁) : ℝ :=
  Classical.choose (PantsTransfer.cyclic_min (fun i => (p.2 i).matrix x))

theorem pantsCodeMinimum_spec (p : PantsPeriodCode J) (x : P₁) :
    0 ≤ pantsCodeMinimum p x ∧
      2 * Real.cosh (pantsCodeMinimum p x) = pantsCodeCosh p x ∧
      IsLeast (range fun u => ∑ i, (p.2 i).distance i x u) (pantsCodeMinimum p x) :=
  Classical.choose_spec (PantsTransfer.cyclic_min (fun i => (p.2 i).matrix x))

namespace PantsLogRate

theorem of_closedCosh {f s : PantsRayParameter → ℝ} {r : ℝ} (hf : PantsLogRate f r)
    (hs : ∀ t, 0 ≤ s t) (he : ∀ t, 2 * Real.cosh (s t) = f t) :
    Tendsto (fun t => s t / t.val) atTop (𝓝 r) := by
  have hb (t : PantsRayParameter) : s t ≤ Real.log (f t) ∧
      Real.log (f t) ≤ s t + Real.log 2 := by
    have hneg : Real.exp (-s t) ≤ Real.exp (s t) := Real.exp_le_exp.mpr (by linarith [hs t])
    have hlow : Real.exp (s t) ≤ f t := by rw [← he t, Real.cosh_eq]; linarith [Real.exp_pos (-s t)]
    have hhigh : f t ≤ 2 * Real.exp (s t) := by rw [← he t, Real.cosh_eq]; linarith
    have h₁ := Real.log_le_log (Real.exp_pos (s t)) hlow
    have h₂ := Real.log_le_log (hf.positive t) hhigh
    rw [Real.log_exp] at h₁
    rw [Real.log_mul (by norm_num) (Real.exp_pos (s t)).ne', Real.log_exp] at h₂
    exact ⟨h₁, by linarith⟩
  have hlo : Tendsto (fun t => Real.log (f t) / t.val - Real.log 2 / t.val) atTop (𝓝 r) := by
    simpa only [sub_zero] using hf.tendsto.sub (tendsto_const_nhds.div_atTop pantsRay_val_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hf.tendsto
  · exact Filter.Eventually.of_forall fun t => by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith [(hb t).2]) t.property.le
  · exact Filter.Eventually.of_forall fun t =>
      div_le_div_of_nonneg_right (hb t).1 t.property.le

end PantsLogRate

/-- Every fixed code has a quarter-integral asymptotic minimum at integral full
lengths and integral twists. The number and type of its gaps are unrestricted. -/
theorem pantsCodeMinimum_tendsto_quarter_integer (p : PantsPeriodCode J) (x : P₁)
    (l v : J → ℤ) (hl : ∀ j, (x.1 j).val = (l j : ℝ)) (hv : ∀ j, x.2 j = (v j : ℝ)) :
    ∃ m : ℤ, Tendsto (fun t : PantsRayParameter => pantsCodeMinimum p (scalePants t x) / t.val)
      atTop (𝓝 ((m : ℝ) / 4)) := by
  have hm := PantsMatrixLatticeRate.chain (fun i t => (p.2 i).matrix (scalePants t x))
    (fun i => (p.2 i).matrix_lattice_logRate x l v hl hv)
  obtain ⟨m, hr⟩ := hm.closedCosh
  refine ⟨m, ?_⟩
  have h := hr.of_closedCosh
    (fun t => (pantsCodeMinimum_spec p (scalePants t x)).1)
    (fun t => (pantsCodeMinimum_spec p (scalePants t x)).2.1)
  simpa only [div_eq_mul_inv, one_mul] using h

/-- The same conclusion for any chosen function satisfying the actual minimum
property; it need not be the choice used in `pantsCodeMinimum`. -/
theorem pantsCode_isLeast_tendsto_quarter_integer (p : PantsPeriodCode J) (x : P₁)
    (l v : J → ℤ) (hl : ∀ j, (x.1 j).val = (l j : ℝ)) (hv : ∀ j, x.2 j = (v j : ℝ))
    (s : PantsRayParameter → ℝ)
    (hs : ∀ t, IsLeast (range fun u => ∑ i, (p.2 i).distance i (scalePants t x) u) (s t)) :
    ∃ m : ℤ, Tendsto (fun t => s t / t.val) atTop (𝓝 ((m : ℝ) / 4)) := by
  have he (t) : s t = pantsCodeMinimum p (scalePants t x) :=
    (hs t).unique (pantsCodeMinimum_spec p (scalePants t x)).2.2
  simpa only [he] using pantsCodeMinimum_tendsto_quarter_integer p x l v hl hv

/-- A nonnegative length function with the exact code identity has the same
quarter-integral slope. This applies directly to a marked length coordinate. -/
theorem pantsCode_tendsto_quarter_integer_of_cosh (p : PantsPeriodCode J) (x : P₁)
    (l v : J → ℤ) (hl : ∀ j, (x.1 j).val = (l j : ℝ)) (hv : ∀ j, x.2 j = (v j : ℝ))
    (f : P₁ → ℝ) (hn : ∀ y, 0 ≤ f y)
    (he : ∀ y, 2 * Real.cosh (f y) = pantsCodeCosh p y) :
    ∃ m : ℤ, Tendsto (fun t : PantsRayParameter => f (scalePants t x) / t.val)
      atTop (𝓝 ((m : ℝ) / 4)) := by
  apply pantsCode_isLeast_tendsto_quarter_integer p x l v hl hv
  intro t
  exact (pantsCodeCosh_iff p.2 (scalePants t x) (hn _)).mp (he _)

end LowDimensionalTopology.Geometry.Teichmuller
