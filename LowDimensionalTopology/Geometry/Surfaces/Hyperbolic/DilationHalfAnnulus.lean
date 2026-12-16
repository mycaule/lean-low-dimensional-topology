module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CyclicHyperbolicAnnulus
public import LowDimensionalTopology.Geometry.Teichmuller.HubbardDecomposition

/-! The actual logarithmic annulus coordinate sends the closed right
half-plane to the closed half-annulus retaining the genuine core circle. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius
open LowDimensionalTopology.Geometry.Teichmuller

/-- The middle radius of the actual logarithmic annulus. -/
def dilationAnnulusCoreRadius (lam : ℝ) : ℝ :=
  Real.exp (Real.pi ^ 2 / Real.log (lam ^ 2))

theorem dilationAnnulusCoreRadius_one_lt {lam : ℝ} (hlam : 1 < lam) :
    1 < dilationAnnulusCoreRadius lam := by
  have hL : 0 < Real.log (lam ^ 2) := Real.log_pos (by nlinarith)
  exact Real.one_lt_exp_iff.mpr (div_pos (sq_pos_of_pos Real.pi_pos) hL)

theorem dilationAnnulusCoreRadius_sq (lam : ℝ) :
    dilationAnnulusCoreRadius lam ^ 2 = dilationAnnulusRadius lam := by
  unfold dilationAnnulusCoreRadius dilationAnnulusRadius
  rw [← Real.exp_nat_mul]
  congr 1
  norm_num
  ring

/-- The full coordinate norm is determined by the original principal argument. -/
theorem norm_dilationAnnulusCoordinate (lam : ℝ) (z : ℂ) :
    ‖dilationAnnulusCoordinate lam z‖ =
      Real.exp ((2 * Real.pi ^ 2 - 2 * Real.pi * Complex.arg z) / Real.log (lam ^ 2)) := by
  unfold dilationAnnulusCoordinate dilationAnnulusRadius
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Complex.norm_exp,
    ← Real.exp_add]
  congr 1
  simp only [Complex.div_ofReal_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.log_im, Complex.re_ofNat,
    Complex.im_ofNat, mul_zero, zero_mul, zero_sub, sub_zero, add_zero, mul_one]
  ring

theorem dilationAnnulusCoordinate_mem_closed_half_iff {lam : ℝ} (hlam : 1 < lam) (z : ℍ) :
    dilationAnnulusCoreRadius lam ≤ ‖dilationAnnulusCoordinate lam z‖ ↔ 0 ≤ z.re := by
  have hL : 0 < Real.log (lam ^ 2) := Real.log_pos (by nlinarith)
  rw [norm_dilationAnnulusCoordinate, dilationAnnulusCoreRadius, Real.exp_le_exp,
    div_le_div_iff_of_pos_right hL]
  have harg : Complex.arg (z : ℂ) ≤ Real.pi / 2 ↔ 0 ≤ z.re := by
    rw [Complex.arg_le_pi_div_two_iff]
    exact or_iff_left (not_lt_of_gt z.im_pos)
  rw [← harg]
  constructor <;> intro h <;> nlinarith [Real.pi_pos]

theorem dilationAnnulusCoordinate_mem_open_half_iff {lam : ℝ} (hlam : 1 < lam) (z : ℍ) :
    dilationAnnulusCoreRadius lam < ‖dilationAnnulusCoordinate lam z‖ ↔ 0 < z.re := by
  have hL : 0 < Real.log (lam ^ 2) := Real.log_pos (by nlinarith)
  rw [norm_dilationAnnulusCoordinate, dilationAnnulusCoreRadius, Real.exp_lt_exp,
    div_lt_div_iff_of_pos_right hL]
  have harg : Complex.arg (z : ℂ) < Real.pi / 2 ↔ 0 < z.re := by
    rw [Complex.arg_lt_pi_div_two_iff]
    simp only [show ¬ (z : ℂ).im < 0 from not_lt_of_gt z.im_pos,
      show (z : ℂ) ≠ 0 from z.ne_zero, or_false]
    rfl
  rw [← harg]
  constructor <;> intro h <;> nlinarith [Real.pi_pos]

theorem dilationAnnulusCoordinate_mem_core_iff {lam : ℝ} (hlam : 1 < lam) (z : ℍ) :
    ‖dilationAnnulusCoordinate lam z‖ = dilationAnnulusCoreRadius lam ↔ z.re = 0 := by
  rw [le_antisymm_iff, ← not_lt]
  rw [dilationAnnulusCoordinate_mem_open_half_iff hlam z,
    dilationAnnulusCoordinate_mem_closed_half_iff hlam z]
  exact ⟨fun h => le_antisymm (le_of_not_gt h.1) h.2, fun h => by simp [h]⟩

/-- The entire right closed half-plane maps onto the retained annular half. -/
theorem dilationAnnulusMap_closed_half_image {lam : ℝ} (hlam : 1 < lam) :
    dilationAnnulusMap lam hlam '' {z : ℍ | 0 ≤ z.re} =
      {w | dilationAnnulusCoreRadius lam ≤ ‖w.val‖} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (dilationAnnulusCoordinate_mem_closed_half_iff hlam z).mpr hz
  · intro hw
    obtain ⟨z, rfl⟩ := dilationAnnulusMap_surjective hlam w
    exact ⟨z, (dilationAnnulusCoordinate_mem_closed_half_iff hlam z).mp hw, rfl⟩

/-- The open side maps onto the open annular half, without its core circle. -/
theorem dilationAnnulusMap_open_half_image {lam : ℝ} (hlam : 1 < lam) :
    dilationAnnulusMap lam hlam '' {z : ℍ | 0 < z.re} =
      {w | dilationAnnulusCoreRadius lam < ‖w.val‖} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (dilationAnnulusCoordinate_mem_open_half_iff hlam z).mpr hz
  · intro hw
    obtain ⟨z, rfl⟩ := dilationAnnulusMap_surjective hlam w
    exact ⟨z, (dilationAnnulusCoordinate_mem_open_half_iff hlam z).mp hw, rfl⟩

/-- The whole original imaginary axis maps exactly to the retained core circle. -/
theorem dilationAnnulusMap_axis_image {lam : ℝ} (hlam : 1 < lam) :
    dilationAnnulusMap lam hlam '' {z : ℍ | z.re = 0} =
      {w | ‖w.val‖ = dilationAnnulusCoreRadius lam} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (dilationAnnulusCoordinate_mem_core_iff hlam z).mpr hz
  · intro hw
    obtain ⟨z, rfl⟩ := dilationAnnulusMap_surjective hlam w
    exact ⟨z, (dilationAnnulusCoordinate_mem_core_iff hlam z).mp hw, rfl⟩

end LowDimensionalTopology.Geometry.Surfaces
