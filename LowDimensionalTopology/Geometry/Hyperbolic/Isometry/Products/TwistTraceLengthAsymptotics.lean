/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Products.TwistProductTraceLimit
public import LowDimensionalTopology.External.LiZhongQC.Ch08.S30_ModularGroupDiscontinuity

/-! Recovering the actual translation-length slope from a nonzero leading trace. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology

namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- A nonzero exponential leading trace gives twice that exponential rate as
the asymptotic actual hyperbolic translation-length slope. -/
theorem tendsto_translationLength_div_of_normalized_trace
    (A : ℝ → Matrix.SpecialLinearGroup (Fin 2) ℝ) {r c : ℝ}
    (hr : 0 < r) (hc : c ≠ 0)
    (htrace : Tendsto (fun t : ℝ => Real.exp (-r * t) * Matrix.trace (A t).val)
      atTop (𝓝 c)) :
    Tendsto (fun t : ℝ => LiZhongQC.translationLength (A t) / t) atTop (𝓝 (2 * r)) := by
  let x : ℝ → ℝ := fun t => LiZhongQC.slTrace (A t)
  let s : ℝ → ℝ := fun t => Real.exp (-r * t)
  let eig : ℝ → ℝ := fun t => (|x t| + Real.sqrt (x t ^ 2 - 4)) / 2
  let u : ℝ → ℝ := fun t =>
    (|s t * x t| + Real.sqrt ((s t * x t) ^ 2 - 4 * s t ^ 2)) / 2
  have hx : Tendsto (fun t => s t * x t) atTop (𝓝 c) := by
    simpa only [s, x, LiZhongQC.slTrace, Matrix.trace_fin_two] using htrace
  have hs : Tendsto s atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hr))
  have hu : Tendsto u atTop (𝓝 |c|) := by
    have hrad := (Real.continuous_sqrt.tendsto (c ^ 2 - 4 * (0 : ℝ) ^ 2)).comp
      ((hx.pow 2).sub ((hs.pow 2).const_mul 4))
    have hu' := (hx.abs.add hrad).div_const 2
    simpa only [Function.comp_def, u, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero,
      Real.sqrt_sq_eq_abs, add_self_div_two] using hu'
  have heigen (t : ℝ) : s t * eig t = u t := by
    have hst : 0 < s t := Real.exp_pos _
    have hsqrt : Real.sqrt ((s t * x t) ^ 2 - 4 * s t ^ 2) =
        s t * Real.sqrt (x t ^ 2 - 4) := by
      rw [show (s t * x t) ^ 2 - 4 * s t ^ 2 = s t ^ 2 * (x t ^ 2 - 4) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_pos hst]
    change s t * ((|x t| + Real.sqrt (x t ^ 2 - 4)) / 2) =
      (|s t * x t| + Real.sqrt ((s t * x t) ^ 2 - 4 * s t ^ 2)) / 2
    rw [abs_mul, abs_of_pos hst, hsqrt]
    ring
  have hlog : Tendsto (fun t => Real.log (u t)) atTop (𝓝 (Real.log |c|)) :=
    (Real.continuousAt_log (abs_pos.mpr hc).ne').tendsto.comp hu
  have hzero := hlog.div_atTop (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  have hfinal : Tendsto (fun t : ℝ => 2 * r + 2 * (Real.log (u t) / t))
      atTop (𝓝 (2 * r)) := by
    simpa only [id_eq, mul_zero, add_zero] using tendsto_const_nhds.add (hzero.const_mul 2)
  refine hfinal.congr' ?_
  filter_upwards [hu.eventually (isOpen_Ioi.mem_nhds (abs_pos.mpr hc)),
    eventually_gt_atTop (0 : ℝ)] with t hut ht
  have heigne : eig t ≠ 0 := by
    intro he
    have h := heigen t
    rw [he, mul_zero] at h
    exact (ne_of_gt hut) h.symm
  have he := congrArg Real.log (heigen t)
  change Real.log (Real.exp (-r * t) * eig t) = Real.log (u t) at he
  rw [Real.log_mul (Real.exp_ne_zero _) heigne, Real.log_exp] at he
  have hlogeig : Real.log (eig t) = r * t + Real.log (u t) := by linarith
  change 2 * r + 2 * (Real.log (u t) / t) = 2 * Real.log (eig t) / t
  rw [hlogeig]
  field_simp [ht.ne']

/-- For nonvanishing transition entries, every actual unit-speed crossing
contributes exactly one to the translation-length slope. -/
theorem tendsto_diagonalTwistWord_translationLength_div
    (Cs : List (Matrix.SpecialLinearGroup (Fin 2) ℝ)) (hne : Cs ≠ [])
    (htrans : ∀ C ∈ Cs, C 0 0 ≠ 0) :
    Tendsto (fun t : ℝ => LiZhongQC.translationLength (diagonalTwistWord Cs t) / t)
      atTop (𝓝 (Cs.length : ℝ)) := by
  have hlength : 0 < (Cs.length : ℝ) := by
    exact_mod_cast List.length_pos_iff.mpr hne
  have hc : (Cs.map fun C => C 0 0).prod ≠ 0 := by
    apply List.prod_ne_zero
    intro hx
    obtain ⟨C, hC, he⟩ := List.mem_map.mp hx
    exact htrans C hC he
  have htrace := tendsto_normalized_diagonalTwistWord_trace Cs hne
  have he : (fun t : ℝ => Real.exp (-((Cs.length : ℝ) / 2) * t) *
      Matrix.trace (diagonalTwistWord Cs t).val) =
      (fun t : ℝ => Real.exp (-(Cs.length : ℝ) * t / 2) *
        Matrix.trace (diagonalTwistWord Cs t).val) := by
    funext t
    congr 2
    ring
  have hh := tendsto_translationLength_div_of_normalized_trace (diagonalTwistWord Cs)
    (half_pos hlength) hc (he ▸ htrace)
  simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hh

end LowDimensionalTopology.Geometry.Hyperbolic
