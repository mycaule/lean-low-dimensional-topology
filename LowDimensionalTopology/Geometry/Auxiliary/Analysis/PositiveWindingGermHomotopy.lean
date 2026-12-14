/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.PositiveWindingGermLog

/-! A punctured homotopy to the corresponding translation keeps the
local degree and fixes the centre. Joint continuity there follows from
a bound independent of the homotopy parameter. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis

open Metric Filter
open scoped unitInterval

private theorem norm_exp_segment_mul_le (t : I) (w z : ℂ) :
    ‖Complex.exp (t.val * w) * z‖ ≤ max ‖z‖ ‖Complex.exp w * z‖ := by
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rcases le_total 0 w.re with h | h
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_of_le_one_left h t.property.2)) (norm_nonneg _))
  · exact le_max_of_le_left (mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos t.property.1 h)))

/-- With a fixed central fibre, deform the germ continuously to its linear
translation model. The original map need have no derivative at the centre. -/
theorem HasPositiveLocalWindingAt.exists_pointed_homotopy
    {f : ℂ → ℂ} {p : ℂ} (hw : HasPositiveLocalWindingAt f p)
    {U : Set ℂ} (hU : IsOpen U) (hp : p ∈ U)
    (hc : ContinuousOn f U) (hi : InjOn f U) :
    ∃ r > 0, ball p r ⊆ U ∧ ∃ H : C(I × ball p r, ℂ),
      (∀ z, H (0, z) = z.val + (f p - p)) ∧ (∀ z, H (1, z) = f z.val) ∧
      ∀ t z, H (t, z) = f p → z.val = p := by
  obtain ⟨r, hr, hsub, u, hu, hu'⟩ := hw.exists_germ_log hU hp hc hi
  let v : I × ball p r → ℂ := fun x => x.2.val - p
  let A : I × ball p r → ℂ := fun x => Complex.exp (x.1.val * u (v x)) * v x
  have hv : Continuous v := (continuous_subtype_val.comp continuous_snd).sub continuous_const
  have he (x : I × ball p r) : Complex.exp (u (v x)) * v x = f x.2.val - f p := by
    by_cases h : v x = 0
    · have hz : x.2.val = p := sub_eq_zero.mp h
      rw [h, mul_zero, hz, sub_self]
    · rw [hu' _ h (by simpa only [v, ← dist_eq_norm] using (mem_ball.mp x.2.property).le)]
      simp [v]
  have hA : Continuous A := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases h : v x = 0
    · have hz : x.2.val = p := sub_eq_zero.mp h
      have hAx : A x = 0 := by simp [A, h]
      have hcont : Continuous (fun y : I × ball p r => max ‖v y‖ ‖f y.2.val - f p‖) :=
        hv.norm.max ((hc.comp_continuous (continuous_subtype_val.comp continuous_snd)
          (fun y => hsub y.2.property)).sub continuous_const).norm
      have ht : Tendsto (fun y : I × ball p r => max ‖v y‖ ‖f y.2.val - f p‖) (𝓝 x) (𝓝 0) := by
        simpa only [h, hz, sub_self, norm_zero, max_self] using hcont.tendsto x
      rw [ContinuousAt, hAx]
      apply squeeze_zero_norm _ ht
      intro y
      rw [← he y]
      exact norm_exp_segment_mul_le y.1 (u (v y)) (v y)
    · have hux : ContinuousAt u (v x) :=
        hu.continuousAt ((isOpen_ne_fun continuous_id continuous_const).mem_nhds h)
      exact (Complex.continuous_exp.continuousAt.comp
        ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).continuousAt.mul
          (hux.comp hv.continuousAt))).mul hv.continuousAt
  refine ⟨r, hr, hsub, ⟨fun x => f p + A x, continuous_const.add hA⟩, ?_, ?_, ?_⟩
  · intro z
    change f p + A (0, z) = _
    simp only [A, Icc.coe_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, v]
    ring
  · intro z
    change f p + A (1, z) = _
    simp only [A, Icc.coe_one, Complex.ofReal_one, one_mul, he, add_sub_cancel]
  · intro t z hh
    have hz : A (t, z) = 0 := add_eq_left.mp hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (Complex.exp_ne_zero _))


end LowDimensionalTopology.Geometry.Auxiliary.Analysis
