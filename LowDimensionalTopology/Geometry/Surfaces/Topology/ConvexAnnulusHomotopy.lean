module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Module

/-! Radial deformation of a convex planar region with a closed round disk removed.
The retained comparison circle is required to lie in the actual convex region. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric ContinuousMap
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces

def convexAnnulus (U : Set ℂ) (c : ℂ) (r : ℝ) : Set ℂ :=
  {z | z ∈ U ∧ r < ‖z - c‖}

variable (U : Set ℂ) (c : ℂ) (r ρ : ℝ)

private theorem convexAnnulus_norm_pos (hr : 0 ≤ r)
    (z : convexAnnulus U c r) : 0 < ‖z.val - c‖ :=
  lt_of_le_of_lt hr z.property.2

/-- The original radial direction of a point outside the removed disk. -/
def convexAnnulusDirection (hr : 0 ≤ r) (z : convexAnnulus U c r) : Circle :=
  ⟨‖z.val - c‖⁻¹ • (z.val - c), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (convexAnnulus_norm_pos U c r hr z)),
      inv_mul_cancel₀ (convexAnnulus_norm_pos U c r hr z).ne'])⟩

theorem convexAnnulusDirection_continuous (hr : 0 ≤ r) :
    Continuous (convexAnnulusDirection U c r hr) := by
  apply Continuous.subtype_mk
  exact (((continuous_subtype_val.sub continuous_const).norm).inv₀
    (fun z => (convexAnnulus_norm_pos U c r hr z).ne')).smul
      (continuous_subtype_val.sub continuous_const)

/-- The given whole comparison circle sits inside the same annular region. -/
def convexAnnulusCircleInclusion (hr : 0 ≤ r) (hrρ : r < ρ)
    (hcircle : sphere c ρ ⊆ U) (v : Circle) : convexAnnulus U c r :=
  ⟨c + ρ • (v : ℂ), by
    have hn : ‖(c + ρ • (v : ℂ)) - c‖ = ρ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr.trans_lt hrρ),
        v.norm_coe, mul_one]
    exact ⟨hcircle (by simpa only [mem_sphere, dist_eq_norm] using hn), by rwa [hn]⟩⟩

theorem convexAnnulusCircleInclusion_continuous (hr : 0 ≤ r) (hrρ : r < ρ)
    (hcircle : sphere c ρ ⊆ U) :
    Continuous (convexAnnulusCircleInclusion U c r ρ hr hrρ hcircle) := by
  apply Continuous.subtype_mk
  fun_prop

private theorem convexAnnulus_radial_mem (hU : Convex ℝ U) (hr : 0 ≤ r) (hrρ : r < ρ)
    (hcircle : sphere c ρ ⊆ U) (t : I) (z : convexAnnulus U c r) :
    c + ((1 - (t : ℝ)) + t * (ρ / ‖z.val - c‖)) • (z.val - c) ∈ convexAnnulus U c r := by
  let n := ‖z.val - c‖
  have hn : 0 < n := convexAnnulus_norm_pos U c r hr z
  have hρ : 0 < ρ := hr.trans_lt hrρ
  have hcoef : 0 ≤ (1 - (t : ℝ)) + t * (ρ / n) :=
    add_nonneg (sub_nonneg.mpr t.property.2) (mul_nonneg t.property.1 (div_pos hρ hn).le)
  have heq : c + ((1 - (t : ℝ)) + t * (ρ / n)) • (z.val - c) =
      (1 - (t : ℝ)) • z.val + (t : ℝ) •
        (convexAnnulusCircleInclusion U c r ρ hr hrρ hcircle
          (convexAnnulusDirection U c r hr z)).val := by
    simp only [convexAnnulusCircleInclusion, convexAnnulusDirection]
    simp only [div_eq_mul_inv, smul_smul, add_smul, sub_smul, smul_sub, one_smul]
    module
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact hU z.property.1
      (convexAnnulusCircleInclusion U c r ρ hr hrρ hcircle
        (convexAnnulusDirection U c r hr z)).property.1
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 _)
  · change r < ‖(c + ((1 - (t : ℝ)) + t * (ρ / n)) • (z.val - c)) - c‖
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef]
    change r < ((1 - (t : ℝ)) + t * (ρ / n)) * n
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hn.ne']
    exact (convex_Ioi (𝕜 := ℝ) r) z.property.2 hrρ
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 _)

/-- Radial deformation stays in the genuine punctured convex region. -/
def convexAnnulusRadialHomotopy (hU : Convex ℝ U) (hr : 0 ≤ r) (hrρ : r < ρ)
    (hcircle : sphere c ρ ⊆ U) :
    (ContinuousMap.id (convexAnnulus U c r)).Homotopy
      ((⟨convexAnnulusCircleInclusion U c r ρ hr hrρ hcircle,
          convexAnnulusCircleInclusion_continuous U c r ρ hr hrρ hcircle⟩ : C(Circle, _)).comp
        ⟨convexAnnulusDirection U c r hr, convexAnnulusDirection_continuous U c r hr⟩) where
  toFun p := ⟨c + ((1 - (p.1 : ℝ)) + p.1 * (ρ / ‖p.2.val - c‖)) • (p.2.val - c), by
    exact convexAnnulus_radial_mem U c r ρ hU hr hrρ hcircle p.1 p.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hn : Continuous (fun p : I × convexAnnulus U c r => ‖p.2.val - c‖) := by fun_prop
    have hd : Continuous (fun p : I × convexAnnulus U c r => ρ / ‖p.2.val - c‖) :=
      continuous_const.div hn (fun p => (convexAnnulus_norm_pos U c r hr p.2).ne')
    fun_prop
  map_zero_left z := by apply Subtype.ext; simp
  map_one_left z := by
    apply Subtype.ext
    change c + ((1 - (1 : ℝ)) + 1 * (ρ / ‖z.val - c‖)) • (z.val - c) =
      c + ρ • (‖z.val - c‖⁻¹ • (z.val - c))
    simp [div_eq_mul_inv, mul_assoc]

/-- The true annular region is homotopy equivalent to the actual unit circle. -/
def convexAnnulusCircleHomotopyEquiv (hU : Convex ℝ U) (hr : 0 ≤ r) (hrρ : r < ρ)
    (hcircle : sphere c ρ ⊆ U) : convexAnnulus U c r ≃ₕ Circle where
  toFun := ⟨convexAnnulusDirection U c r hr, convexAnnulusDirection_continuous U c r hr⟩
  invFun := ⟨convexAnnulusCircleInclusion U c r ρ hr hrρ hcircle,
    convexAnnulusCircleInclusion_continuous U c r ρ hr hrρ hcircle⟩
  left_inv := ⟨(convexAnnulusRadialHomotopy U c r ρ hU hr hrρ hcircle).symm⟩
  right_inv := by
    have he : (⟨convexAnnulusDirection U c r hr, convexAnnulusDirection_continuous U c r hr⟩ :
        C(convexAnnulus U c r, Circle)).comp
        ⟨convexAnnulusCircleInclusion U c r ρ hr hrρ hcircle,
          convexAnnulusCircleInclusion_continuous U c r ρ hr hrρ hcircle⟩ = ContinuousMap.id Circle := by
      ext v
      change ‖(c + ρ • (v : ℂ)) - c‖⁻¹ • ((c + ρ • (v : ℂ)) - c) = (v : ℂ)
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr.trans_lt hrρ),
        v.norm_coe, mul_one, smul_smul, inv_mul_cancel₀ (hr.trans_lt hrρ).ne', one_smul]
    rw [he]

end LowDimensionalTopology.Geometry.Surfaces
