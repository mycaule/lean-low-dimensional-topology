module

public import LowDimensionalTopology.Geometry.Surfaces.OriginalLegendreConnected
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! The actual reciprocal involution of the affine Legendre equation and its compact carrier. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped OnePoint

namespace LowDimensionalTopology.Geometry.Surfaces.Legendre

/-- The affine reciprocal formulas, assigned the zero point at its pole. -/
def affineReciprocal (l : LegendreParameter) (a : LegendreAffineCurve l) : LegendreAffineCurve l :=
  ⟨(l.val / a.val.1, l.val * a.val.2 / a.val.1 ^ 2), by
    by_cases hz : a.val.1 = 0
    · simp only [hz, div_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_sub, zero_mul]
    · change (l.val * a.val.2 / a.val.1 ^ 2) ^ 2 =
        (l.val / a.val.1) * (l.val / a.val.1 - 1) * (l.val / a.val.1 - l.val)
      rw [div_pow, mul_pow, a.property]
      field_simp [hz]
      ring⟩

@[simp] theorem affineReciprocal_zeroPoint (l : LegendreParameter) :
    affineReciprocal l (zeroPoint l) = zeroPoint l := by
  apply Subtype.ext
  apply Prod.ext <;> simp [affineReciprocal, zeroPoint]

theorem affineReciprocal_involutive (l : LegendreParameter) :
    Function.Involutive (affineReciprocal l) := by
  intro a
  by_cases ha : a.val.1 = 0
  · rw [eq_zeroPoint_of_projection_zero l a ha, affineReciprocal_zeroPoint, affineReciprocal_zeroPoint]
  · apply Subtype.ext
    apply Prod.ext
    · change l.val / (l.val / a.val.1) = a.val.1
      field_simp [ha, l.property.1]
    · change l.val * (l.val * a.val.2 / a.val.1 ^ 2) / (l.val / a.val.1) ^ 2 = a.val.2
      field_simp [ha, l.property.1]

/-- The actual compact reciprocal map exchanges the pole and infinity. -/
def reciprocalFun (l : LegendreParameter) : LegendreCompactCurve l → LegendreCompactCurve l :=
  OnePoint.rec (zeroPoint l : LegendreCompactCurve l)
    (fun a => if a.val.1 = 0 then ∞ else (affineReciprocal l a : LegendreCompactCurve l))

@[simp] theorem reciprocalFun_infty (l : LegendreParameter) :
    reciprocalFun l ∞ = (zeroPoint l : LegendreCompactCurve l) := rfl

@[simp] theorem reciprocalFun_zeroPoint (l : LegendreParameter) :
    reciprocalFun l (zeroPoint l : LegendreCompactCurve l) = ∞ := by
  change (if (0 : ℂ) = 0 then (∞ : LegendreCompactCurve l) else _) = ∞
  rw [ite_eq_left rfl]

theorem reciprocalFun_coe_of_fst_ne_zero (l : LegendreParameter)
    (a : LegendreAffineCurve l) (ha : a.val.1 ≠ 0) :
    reciprocalFun l (a : LegendreCompactCurve l) = (affineReciprocal l a : LegendreCompactCurve l) := by
  change (if a.val.1 = 0 then (∞ : LegendreCompactCurve l) else _) = _
  rw [ite_eq_right ha]

theorem reciprocalFun_involutive (l : LegendreParameter) : Function.Involutive (reciprocalFun l) := by
  intro z
  induction z using OnePoint.rec with
  | infty => exact reciprocalFun_zeroPoint l
  | coe a =>
    by_cases ha : a.val.1 = 0
    · rw [eq_zeroPoint_of_projection_zero l a ha, reciprocalFun_zeroPoint, reciprocalFun_infty]
    · rw [reciprocalFun_coe_of_fst_ne_zero l a ha,
        reciprocalFun_coe_of_fst_ne_zero l (affineReciprocal l a)
          (div_ne_zero l.property.1 ha), affineReciprocal_involutive l a]

end LowDimensionalTopology.Geometry.Surfaces.Legendre
