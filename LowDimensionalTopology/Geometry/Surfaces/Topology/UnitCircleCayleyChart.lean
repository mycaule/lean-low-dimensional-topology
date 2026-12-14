/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.OriginalPositiveSphereChart
public import LowDimensionalTopology.Geometry.Surfaces.Topology.OriginalHalfPlaneAxisLocalOrientation
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Tactic.LinearCombination
/-! The actual Cayley coordinate at the original unit-circle point one.
Its exact source, target, inverse, radial sides and unchanged angular signs
are proved directly; no chart or boundary-sign certificate is supplied. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces

theorem unitCayley_den (z : ℂ) (hz : z ≠ -1) : z + 1 ≠ 0 := by
  intro h
  apply hz
  linear_combination h

theorem unitCayley_inv_den (z : ℂ) (hz : z ≠ 1) : 1 - z ≠ 0 := by
  exact sub_ne_zero.mpr (Ne.symm hz)

theorem unitCayley_ne_one (z : ℂ) (hz : z ≠ -1) : (z - 1) / (z + 1) ≠ 1 := by
  intro he
  have hh := (div_eq_iff (unitCayley_den z hz)).mp he
  have hbad : (2 : ℂ) = 0 := by linear_combination -hh
  norm_num at hbad

theorem unitCayley_inv_ne_neg_one (z : ℂ) (hz : z ≠ 1) : (1 + z) / (1 - z) ≠ -1 := by
  intro he
  have hh := (div_eq_iff (unitCayley_inv_den z hz)).mp he
  have hbad : (2 : ℂ) = 0 := by linear_combination hh
  norm_num at hbad

/-- The genuine complex Cayley chart centred at the actual unit point. -/
def unitCircleCayleyChart : OpenPartialHomeomorph ℂ ℂ where
  toFun z := (z - 1) / (z + 1)
  invFun z := (1 + z) / (1 - z)
  source := {z | z ≠ -1}
  target := {z | z ≠ 1}
  map_source' := unitCayley_ne_one
  map_target' := unitCayley_inv_ne_neg_one
  left_inv' := by
    intro z hz
    field_simp [unitCayley_den z hz, unitCayley_inv_den _ (unitCayley_ne_one z hz)]
    ring
  right_inv' := by
    intro z hz
    field_simp [unitCayley_inv_den z hz, unitCayley_den _ (unitCayley_inv_ne_neg_one z hz)]
    ring
  open_source := isOpen_ne
  open_target := isOpen_ne
  continuousOn_toFun := (continuous_id.sub continuous_const).continuousOn.div
    (continuous_id.add continuous_const).continuousOn unitCayley_den
  continuousOn_invFun := (continuous_const.add continuous_id).continuousOn.div
    (continuous_const.sub continuous_id).continuousOn unitCayley_inv_den

@[simp] theorem unitCircleCayleyChart_apply (z : ℂ) :
    unitCircleCayleyChart z = (z - 1) / (z + 1) := rfl

@[simp] theorem unitCircleCayleyChart_symm_apply (z : ℂ) :
    unitCircleCayleyChart.symm z = (1 + z) / (1 - z) := rfl

@[simp] theorem unitCircleCayleyChart_source : unitCircleCayleyChart.source = {z | z ≠ -1} := rfl
@[simp] theorem unitCircleCayleyChart_target : unitCircleCayleyChart.target = {z | z ≠ 1} := rfl
@[simp] theorem unitCircleCayleyChart_one : unitCircleCayleyChart 1 = 0 := by simp
@[simp] theorem unitCircleCayleyChart_one_mem : (1 : ℂ) ∈ unitCircleCayleyChart.source := by norm_num

/-- The exact real part in the unchanged complex chart. -/
theorem unitCircleCayleyChart_re (z : ℂ) :
    (unitCircleCayleyChart z).re = (Complex.normSq z - 1) / Complex.normSq (z + 1) := by
  simp only [unitCircleCayleyChart_apply, Complex.div_re, Complex.sub_re, Complex.add_re,
    Complex.sub_im, Complex.add_im, Complex.one_re, Complex.one_im, sub_zero, add_zero]
  rw [Complex.normSq_apply z]
  ring

/-- The exact imaginary part, retaining the original angular clock. -/
theorem unitCircleCayleyChart_im (z : ℂ) :
    (unitCircleCayleyChart z).im = 2 * z.im / Complex.normSq (z + 1) := by
  simp only [unitCircleCayleyChart_apply, Complex.div_im, Complex.sub_re, Complex.add_re,
    Complex.sub_im, Complex.add_im, Complex.one_re, Complex.one_im, sub_zero, add_zero]
  ring

private theorem unitCayley_normSq_pos (z : ℂ) (hz : z ∈ unitCircleCayleyChart.source) :
    0 < Complex.normSq (z + 1) := by
  rw [Complex.normSq_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr (unitCayley_den z hz))

theorem unitCircleCayleyChart_re_eq_zero_iff (z : ℂ) (hz : z ∈ unitCircleCayleyChart.source) :
    (unitCircleCayleyChart z).re = 0 ↔ ‖z‖ = 1 := by
  rw [unitCircleCayleyChart_re, div_eq_zero_iff]
  have hn := unitCayley_normSq_pos z hz
  rw [or_iff_left hn.ne', sub_eq_zero, Complex.normSq_eq_norm_sq]
  constructor <;> intro h
  · nlinarith [norm_nonneg z]
  · rw [h]; norm_num

theorem unitCircleCayleyChart_re_pos_iff (z : ℂ) (hz : z ∈ unitCircleCayleyChart.source) :
    0 < (unitCircleCayleyChart z).re ↔ 1 < ‖z‖ := by
  rw [unitCircleCayleyChart_re, div_pos_iff_of_pos_right (unitCayley_normSq_pos z hz),
    Complex.normSq_eq_norm_sq]
  constructor <;> intro h <;> nlinarith [norm_nonneg z]

theorem unitCircleCayleyChart_re_neg_iff (z : ℂ) (hz : z ∈ unitCircleCayleyChart.source) :
    (unitCircleCayleyChart z).re < 0 ↔ ‖z‖ < 1 := by
  rw [unitCircleCayleyChart_re, div_lt_iff₀ (unitCayley_normSq_pos z hz), zero_mul,
    Complex.normSq_eq_norm_sq]
  constructor <;> intro h <;> nlinarith [norm_nonneg z]


/-- Every original angular parameter strictly between the two antipodal
angles lies in the actual Cayley chart source. -/
theorem unitCircleCayleyChart_exp_mem (θ : ℝ) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    (Circle.exp θ : ℂ) ∈ unitCircleCayleyChart.source := by
  change (Circle.exp θ : ℂ) ≠ -1
  intro he
  have hh := congrArg Complex.arg he
  rw [Circle.arg_exp hθ.1 hθ.2.le, Complex.arg_neg_one] at hh
  exact hθ.2.ne hh

@[simp]
theorem unitCircleCayleyChart_exp_re (θ : ℝ) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    (unitCircleCayleyChart (Circle.exp θ)).re = 0 :=
  (unitCircleCayleyChart_re_eq_zero_iff _ (unitCircleCayleyChart_exp_mem θ hθ)).mpr
    (Circle.exp θ).norm_coe

private theorem exp_im_eq_sin (θ : ℝ) : (Circle.exp θ : ℂ).im = Real.sin θ := by
  rw [Circle.coe_exp, Complex.exp_mul_I]
  simp [Complex.sin_ofReal_re]

/-- Cayley reads the sign of the SAME full real angular parameter. -/
theorem unitCircleCayleyChart_exp_im_pos_iff (θ : ℝ) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    0 < (unitCircleCayleyChart (Circle.exp θ)).im ↔ 0 < θ := by
  rw [unitCircleCayleyChart_im,
    div_pos_iff_of_pos_right (unitCayley_normSq_pos _ (unitCircleCayleyChart_exp_mem θ hθ)),
    exp_im_eq_sin]
  constructor
  · intro h
    by_contra hn
    rcases lt_or_eq_of_le (le_of_not_gt hn) with hn | rfl
    · have hh := Real.sin_neg_of_neg_of_neg_pi_lt hn hθ.1
      linarith
    · simp at h
  · intro h
    exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi h hθ.2)

/-- The negative real angular parameters give precisely the negative
imaginary Cayley coordinate, on the same actual source arc. -/
theorem unitCircleCayleyChart_exp_im_neg_iff (θ : ℝ) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    (unitCircleCayleyChart (Circle.exp θ)).im < 0 ↔ θ < 0 := by
  rw [unitCircleCayleyChart_im, div_lt_iff₀
    (unitCayley_normSq_pos _ (unitCircleCayleyChart_exp_mem θ hθ)), zero_mul, exp_im_eq_sin]
  constructor
  · intro h
    by_contra hn
    rcases lt_or_eq_of_le (le_of_not_gt hn) with hn | rfl
    · have hh := Real.sin_pos_of_pos_of_lt_pi hn hθ.2
      linarith
    · simp at h
  · intro h
    exact mul_neg_of_pos_of_neg (by norm_num) (Real.sin_neg_of_neg_of_neg_pi_lt h hθ.1)

theorem unitCircleCayleyChart_axis_mem_target (w : ℂ) (hw : w.re = 0) :
    w ∈ unitCircleCayleyChart.target := by
  change w ≠ 1
  intro he
  have hh := congrArg Complex.re he
  simp only [hw, Complex.one_re] at hh
  norm_num at hh

/-- Every point of the actual imaginary axis has its actual inverse on
the full unit circle, with the excluded antipodal point still excluded. -/
theorem unitCircleCayleyChart_symm_axis_norm (w : ℂ) (hw : w.re = 0) :
    ‖unitCircleCayleyChart.symm w‖ = 1 := by
  have ht := unitCircleCayleyChart_axis_mem_target w hw
  apply (unitCircleCayleyChart_re_eq_zero_iff _ (unitCircleCayleyChart.map_target ht)).mp
  rw [unitCircleCayleyChart.right_inv ht, hw]

theorem unitCircleCayleyChart_symm_axis_arg (w : ℂ) (hw : w.re = 0) :
    Complex.arg (unitCircleCayleyChart.symm w) ∈ Ioo (-Real.pi) Real.pi := by
  have hn := unitCircleCayleyChart_symm_axis_norm w hw
  have hs := unitCircleCayleyChart.map_target (unitCircleCayleyChart_axis_mem_target w hw)
  refine ⟨Complex.neg_pi_lt_arg _, Complex.arg_lt_pi_iff.mpr ?_⟩
  by_cases hr : 0 ≤ (unitCircleCayleyChart.symm w).re
  · exact Or.inl hr
  · right
    intro hi
    have hsq := Complex.normSq_eq_norm_sq (unitCircleCayleyChart.symm w)
    rw [Complex.normSq_apply, hn, hi] at hsq
    have hre : (unitCircleCayleyChart.symm w).re = -1 := by nlinarith
    apply hs
    exact Complex.ext hre (by simpa using hi)

end LowDimensionalTopology.Geometry.Surfaces
