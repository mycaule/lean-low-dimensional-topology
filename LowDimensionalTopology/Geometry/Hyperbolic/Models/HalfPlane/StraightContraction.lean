module
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.UnitInterval
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! An explicit continuous based straight contraction of the true upper half-plane.
Each line path, extended by a 1-Lipschitz real clamp, has a proved finite
hyperbolic speed bounded using the actual imaginary parts of its endpoints. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- The actual Euclidean straight contraction, within the same upper half-plane. -/
def halfPlaneStraightContraction (z : ℍ) : C(I × ℍ, ℍ) where
  toFun p := ⟨(1 - p.1.val) • (z : ℂ) + p.1.val • (p.2 : ℂ), by
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    by_cases ht : p.1.val < 1
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht) z.im_pos)
        (mul_nonneg p.1.property.1 p.2.im_pos.le)
    · have heq : p.1.val = 1 := le_antisymm p.1.property.2 (le_of_not_gt ht)
      have hp : 0 < (p.2 : ℂ).im := p.2.im_pos
      simpa only [heq, sub_self, zero_mul, one_mul, zero_add] using hp⟩
  continuous_toFun := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun p : I × ℍ => (1 - p.1.val) • (z : ℂ) + p.1.val • (p.2 : ℂ))
    fun_prop

theorem halfPlaneStraightContraction_zero (z x : ℍ) : halfPlaneStraightContraction z (0, x) = z := by
  apply UpperHalfPlane.ext
  change (1 - (0 : ℝ)) • (z : ℂ) + (0 : ℝ) • (x : ℂ) = z
  simp

theorem halfPlaneStraightContraction_one (z x : ℍ) : halfPlaneStraightContraction z (1, x) = x := by
  apply UpperHalfPlane.ext
  change (1 - (1 : ℝ)) • (z : ℂ) + (1 : ℝ) • (x : ℂ) = x
  simp

theorem halfPlaneStraightContraction_base (z : ℍ) (t : I) :
    halfPlaneStraightContraction z (t, z) = z := by
  apply UpperHalfPlane.ext
  change (1 - t.val) • (z : ℂ) + t.val • (z : ℂ) = z
  rw [← add_smul]
  simp

def straightUnitClamp (t : ℝ) : I :=
  ⟨min (max t 0) 1, le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

theorem straightUnitClamp_lipschitz : LipschitzWith 1 straightUnitClamp := by
  intro u v
  exact (((LipschitzWith.id (α := ℝ)).max_const 0).min_const 1) u v

theorem straightUnitClamp_coe (t : I) : straightUnitClamp t.val = t := by
  apply Subtype.ext
  change min (max t.val 0) 1 = t.val
  rw [max_eq_left t.property.1, min_eq_left t.property.2]

theorem halfPlaneStraightContraction_im_lower (z x : ℍ) (t : I) :
    min z.im x.im ≤ (halfPlaneStraightContraction z (t, x)).im := by
  change min z.im x.im ≤ ((1 - t.val) • (z : ℂ) + t.val • (x : ℂ)).im
  simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
  change min z.im x.im ≤ (1 - t.val) * z.im + t.val * x.im
  have h₁ := mul_nonneg (sub_nonneg.mpr t.property.2)
    (sub_nonneg.mpr (min_le_left z.im x.im))
  have h₂ := mul_nonneg t.property.1 (sub_nonneg.mpr (min_le_right z.im x.im))
  nlinarith

theorem halfPlaneStraightContraction_coe_dist (z x : ℍ) (u v : I) :
    dist ((halfPlaneStraightContraction z (u, x) : ℍ) : ℂ)
      ((halfPlaneStraightContraction z (v, x) : ℍ) : ℂ) = dist u v * dist (x : ℂ) z := by
  rw [dist_eq_norm, dist_eq_norm]
  change ‖((1 - u.val) • (z : ℂ) + u.val • (x : ℂ)) -
    ((1 - v.val) • (z : ℂ) + v.val • (x : ℂ))‖ = _
  have heq : ((1 - u.val) • (z : ℂ) + u.val • (x : ℂ)) -
      ((1 - v.val) • (z : ℂ) + v.val • (x : ℂ)) = (u.val - v.val) • ((x : ℂ) - z) := by module
  rw [heq, norm_smul]
  rfl

theorem halfPlaneStraightContraction_lipschitz (z x : ℍ) :
    ∃ K : NNReal, LipschitzWith K (fun t : I => halfPlaneStraightContraction z (t, x)) := by
  let m := min z.im x.im
  have hm : 0 < m := lt_min z.im_pos x.im_pos
  let K : NNReal := ⟨dist (x : ℂ) z / m, div_nonneg dist_nonneg hm.le⟩
  refine ⟨K, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro u v
  let U := halfPlaneStraightContraction z (u, x)
  let V := halfPlaneStraightContraction z (v, x)
  have hU : m ≤ U.im := halfPlaneStraightContraction_im_lower z x u
  have hV : m ≤ V.im := halfPlaneStraightContraction_im_lower z x v
  have hprod : m * m ≤ U.im * V.im := mul_le_mul hU hV hm.le U.im_pos.le
  have hden : m ≤ Real.sqrt (U.im * V.im) :=
    (Real.le_sqrt hm.le (mul_nonneg U.im_pos.le V.im_pos.le)).mpr (by simpa only [pow_two] using hprod)
  calc
    dist U V ≤ dist (U : ℂ) V / Real.sqrt (U.im * V.im) := UpperHalfPlane.dist_le_dist_coe_div_sqrt U V
    _ ≤ dist (U : ℂ) V / m := div_le_div_of_nonneg_left dist_nonneg hm hden
    _ = K * dist u v := by
      rw [halfPlaneStraightContraction_coe_dist]
      change dist u v * dist (x : ℂ) z / m = (dist (x : ℂ) z / m) * dist u v
      ring

def halfPlaneStraightCurve (z x : ℍ) (t : ℝ) : ℍ :=
  halfPlaneStraightContraction z (straightUnitClamp t, x)

theorem halfPlaneStraightCurve_lipschitz (z x : ℍ) :
    ∃ K : NNReal, LipschitzWith K (halfPlaneStraightCurve z x) := by
  obtain ⟨K, hK⟩ := halfPlaneStraightContraction_lipschitz z x
  refine ⟨K, ?_⟩
  change LipschitzWith K ((fun t : I => halfPlaneStraightContraction z (t, x)) ∘ straightUnitClamp)
  simpa only [mul_one] using hK.comp straightUnitClamp_lipschitz

theorem halfPlaneStraightCurve_unit (z x : ℍ) (t : I) :
    halfPlaneStraightCurve z x t.val = halfPlaneStraightContraction z (t, x) := by
  change halfPlaneStraightContraction z (straightUnitClamp t.val, x) = _
  rw [straightUnitClamp_coe]

end LowDimensionalTopology.Geometry.Hyperbolic
