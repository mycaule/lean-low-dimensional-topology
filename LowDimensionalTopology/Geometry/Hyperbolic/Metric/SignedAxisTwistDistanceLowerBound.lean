module

public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.AxisTwistDistanceLowerBound

/-! The actual crossing sign and a specified central-axis normalizer give
the same four-point estimate at the original signed angular parameter. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian

theorem HalfPlaneLine.hDisjoint_normalized_vertical
    (L B : HalfPlaneLine) (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hL : (A⁻¹ • · : ℍ → ℍ) '' L.carrier = (HalfPlaneLine.vertical 0).carrier)
    (hB : L.HDisjoint B) :
    (HalfPlaneLine.vertical 0).HDisjoint
      (B.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ A⁻¹)) := by
  apply L.hDisjoint_realGL_image B (HalfPlaneLine.vertical 0)
    (B.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ A⁻¹))
    (Matrix.SpecialLinearGroup.mapGL ℝ A⁻¹) ?_ hL
    (B.realGLMap_carrier _).symm hB
  change 0 < (A⁻¹).val.det
  rw [(A⁻¹).property]
  norm_num

set_option backward.isDefEq.respectTransparency false in
theorem signed_axis_twist_distance_lower_bound
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (B C : HalfPlaneLine)
    (hB : (HalfPlaneLine.vertical 0).HDisjoint
      (B.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ A⁻¹)))
    (hC : (HalfPlaneLine.vertical 0).HDisjoint
      (C.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ A⁻¹)))
    (ell : ℝ) (hell : 0 < ell)
    (hBB : Disjoint B.carrier (((A * hLogDilationSL (ell / 2) * A⁻¹) • · : ℍ → ℍ) '' B.carrier))
    (hCC : Disjoint C.carrier (((A * hLogDilationSL (ell / 2) * A⁻¹) • · : ℍ → ℍ) '' C.carrier))
    (b₀ b₁ c₀ c₁ : ℍ) (hb₀ : b₀ ∈ B.carrier) (hb₁ : b₁ ∈ B.carrier)
    (hc₀ : c₀ ∈ C.carrier) (hc₁ : c₁ ∈ C.carrier)
    (v t : ℝ) (hv : v = 1 / 2 ∨ v = -(1 / 2)) :
    |t| ≤ 2 * ell + dist b₀ c₀ + dist b₁ ((A * hLogDilationSL (v * t) * A⁻¹) • c₁) := by
  have h := axis_twist_distance_lower_bound A B C hB hC ell hell hBB hCC
    b₀ b₁ c₀ c₁ hb₀ hb₁ hc₀ hc₁ (2 * v * t)
  have hp : 2 * v * t / 2 = v * t := by ring
  have ha : |2 * v * t| = |t| := by
    rcases hv with rfl | rfl <;> simp
  rwa [hp, ha] at h

end LowDimensionalTopology.Geometry.Hyperbolic
