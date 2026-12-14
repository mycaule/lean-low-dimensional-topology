/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Products.TwistTransitionEndpoints
public import LowDimensionalTopology.Geometry.Fuchsian.Displacement.EllipticFree.EllipticFreeDisplacementBounds
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.Pencils.PencilRatioClassification

/-! Absorbing the true crossing sign into an oriented axis frame. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped OnePoint

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian Mobius

/-- The actual determinant-one map interchanging the two vertical endpoints. -/
def twistAxisSwap : Matrix.SpecialLinearGroup (Fin 2) ℝ := hRotationSL 0 1 (by norm_num)

@[simp] theorem twistAxisSwap_infty :
    (realSLMobius twistAxisSwap).val ∞ = ((0 : ℂ) : ExtendedComplex) := by
  apply (realSLMobius_infty_eq_zero_iff _).mpr
  rfl

@[simp] theorem twistAxisSwap_zero :
    (realSLMobius twistAxisSwap).val ((0 : ℂ) : ExtendedComplex) = ∞ := by
  have hJ : twistAxisSwap * twistAxisSwap = (-1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.SpecialLinearGroup.coe_one]
    fin_cases i <;> fin_cases j <;>
      norm_num [twistAxisSwap, hRotationSL, Matrix.mul_apply, Fin.sum_univ_two]
  have hh : realSLMobius twistAxisSwap * realSLMobius twistAxisSwap = 1 := by
    rw [← map_mul, hJ, realSLMobius_neg, map_one]
  have he := congrArg (fun F : complexMobiusGroup => F.val ∞) hh
  change (realSLMobius twistAxisSwap).val ((realSLMobius twistAxisSwap).val ∞) = ∞ at he
  rwa [twistAxisSwap_infty] at he

/-- A negative crossing reverses the chosen vertical endpoint ordering. -/
def orientedTwistFrame (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : ℝ) :
    Matrix.SpecialLinearGroup (Fin 2) ℝ := if v = 1 / 2 then Q else Q * twistAxisSwap

/-- The actual signed translation becomes a positive unit-speed translation
in its appropriately oriented frame. -/
theorem orientedTwistFrame_translation
    (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v t : ℝ)
    (hv : v = 1 / 2 ∨ v = -(1 / 2)) :
    orientedTwistFrame Q v * hLogDilationSL (t / 2) * (orientedTwistFrame Q v)⁻¹ =
      Q * hLogDilationSL (v * t) * Q⁻¹ := by
  rcases hv with rfl | rfl
  · rw [orientedTwistFrame, ite_eq_left rfl]
    rw [show (1 / 2 : ℝ) * t = t / 2 by ring]
  · rw [orientedTwistFrame, ite_eq_right (by norm_num : (-(1 / 2) : ℝ) ≠ 1 / 2)]
    calc
      (Q * twistAxisSwap) * hLogDilationSL (t / 2) * (Q * twistAxisSwap)⁻¹ =
          Q * (twistAxisSwap * hLogDilationSL (t / 2) * twistAxisSwap⁻¹) * Q⁻¹ := by group
      _ = Q * hLogDilationSL (-(1 / 2) * t) * Q⁻¹ := by
        rw [twistAxisSwap, hLogDilationSL_rotation_conjugation]
        rw [show (-(1 / 2) : ℝ) * t = -(t / 2) by ring]

/-- Each original frame takes the two vertical endpoints onto the ideal
endpoints of its actual complete axis. -/
theorem normalizer_idealEndpoint_mem
    (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (w : ExtendedComplex)
    (hw : w ∈ (HalfPlaneLine.vertical 0).idealEndpoints) :
    (realSLMobius Q).val w ∈ ((HalfPlaneLine.vertical 0).realGLMap
      (Matrix.SpecialLinearGroup.mapGL ℝ Q)).idealEndpoints := by
  rw [realSLMobius, MonoidHom.comp_apply, invariantDisc_specialLinear_action, realSLMobius_matrix]
  exact ((HalfPlaneLine.vertical 0).realGLMap_mem_idealEndpoints
    (Matrix.SpecialLinearGroup.mapGL ℝ Q) (by change 0 < Q.val.det; rw [Q.property]; norm_num) w).mpr hw

/-- Orienting the frame does not change which complete native axis supplies
its zero ideal endpoint. -/
theorem orientedTwistFrame_zero_mem
    (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : ℝ) :
    (realSLMobius (orientedTwistFrame Q v)).val ((0 : ℂ) : ExtendedComplex) ∈
      ((HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ Q)).idealEndpoints := by
  by_cases hv : v = 1 / 2
  · rw [orientedTwistFrame, ite_eq_left hv]
    apply normalizer_idealEndpoint_mem
    rw [vertical_idealEndpoints]
    exact Or.inl rfl
  · rw [orientedTwistFrame, ite_eq_right hv, map_mul]
    change (realSLMobius Q).val ((realSLMobius twistAxisSwap).val (0 : ℂ)) ∈ _
    rw [twistAxisSwap_zero]
    apply normalizer_idealEndpoint_mem
    rw [vertical_idealEndpoints]
    exact Or.inr rfl

/-- The outgoing ideal endpoint belongs to that same original complete axis. -/
theorem orientedTwistFrame_infty_mem
    (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : ℝ) :
    (realSLMobius (orientedTwistFrame Q v)).val ∞ ∈
      ((HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ Q)).idealEndpoints := by
  by_cases hv : v = 1 / 2
  · rw [orientedTwistFrame, ite_eq_left hv]
    apply normalizer_idealEndpoint_mem
    rw [vertical_idealEndpoints]
    exact Or.inr rfl
  · rw [orientedTwistFrame, ite_eq_right hv, map_mul]
    change (realSLMobius Q).val ((realSLMobius twistAxisSwap).val ∞) ∈ _
    rw [twistAxisSwap_infty]
    apply normalizer_idealEndpoint_mem
    rw [vertical_idealEndpoints]
    exact Or.inl rfl

/-- Actual ultraparallel axes make the oriented transition coefficient
nonzero for every pair of crossing signs. -/
theorem orientedTwistFrame_endpoints_ne_of_hDisjoint
    (Q R : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v w : ℝ)
    (hdis : ((HalfPlaneLine.vertical 0).realGLMap
      (Matrix.SpecialLinearGroup.mapGL ℝ Q)).HDisjoint
      ((HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ R))) :
    (realSLMobius (orientedTwistFrame R w)).val ∞ ≠
      (realSLMobius (orientedTwistFrame Q v)).val ((0 : ℂ) : ExtendedComplex) := by
  intro he
  exact Set.disjoint_left.mp hdis.2.1 (orientedTwistFrame_zero_mem Q v)
    (he ▸ orientedTwistFrame_infty_mem R w)

/-- Deck transport and a repeated crossing sign transport the entire actual
oriented frame, with no projective sign choice. -/
theorem orientedTwistFrame_mul_left
    (D Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : ℝ) :
    orientedTwistFrame (D * Q) v = D * orientedTwistFrame Q v := by
  by_cases hv : v = 1 / 2 <;> simp only [orientedTwistFrame, hv, ite_true, ite_false, mul_assoc]

end LowDimensionalTopology.Geometry.Hyperbolic
