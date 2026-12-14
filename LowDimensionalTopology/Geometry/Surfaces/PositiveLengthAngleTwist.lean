module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Tactic.FieldSimp

/-! The complete real angle and the length-unit real twist are related by
a genuine homeomorphism of the full positive-length product. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Surfaces

/-- Full angles become full real twists measured in the actual positive
cuff length. This homeomorphism does not quotient by integral turns. -/
def positiveLengthAngleTwistHomeomorph (κ : Type*) :
    ((κ → Set.Ioi (0 : ℝ)) × (κ → ℝ)) ≃ₜ ((κ → Set.Ioi (0 : ℝ)) × (κ → ℝ)) where
  toFun x := (x.1, fun j => (x.1 j : ℝ) / (2 * Real.pi) * x.2 j)
  invFun x := (x.1, fun j => (2 * Real.pi) / (x.1 j : ℝ) * x.2 j)
  left_inv x := by
    apply Prod.ext
    · rfl
    · funext j
      have h := ne_of_gt (x.1 j).property
      change (2 * Real.pi) / (x.1 j : ℝ) * ((x.1 j : ℝ) / (2 * Real.pi) * x.2 j) = x.2 j
      field_simp
  right_inv x := by
    apply Prod.ext
    · rfl
    · funext j
      have h := ne_of_gt (x.1 j).property
      change (x.1 j : ℝ) / (2 * Real.pi) * ((2 * Real.pi) / (x.1 j : ℝ) * x.2 j) = x.2 j
      field_simp
  continuous_toFun := continuous_fst.prodMk (continuous_pi fun j =>
    (((continuous_subtype_val.comp ((continuous_apply j).comp continuous_fst)).div_const _).mul
      ((continuous_apply j).comp continuous_snd)))
  continuous_invFun := continuous_fst.prodMk (continuous_pi fun j =>
    ((continuous_const.div (continuous_subtype_val.comp ((continuous_apply j).comp continuous_fst))
      (fun x => ne_of_gt (x.1 j).property)).mul ((continuous_apply j).comp continuous_snd)))

@[simp] theorem positiveLengthAngleTwistHomeomorph_fst {κ : Type*}
    (x : (κ → Set.Ioi (0 : ℝ)) × (κ → ℝ)) :
    (positiveLengthAngleTwistHomeomorph κ x).1 = x.1 := rfl

/-- The twist inverse recovers the same original real angle pointwise. -/
theorem positiveLengthAngleTwistHomeomorph_recover_angle {κ : Type*}
    (x : (κ → Set.Ioi (0 : ℝ)) × (κ → ℝ)) (j : κ) :
    (2 * Real.pi) / (x.1 j : ℝ) * (positiveLengthAngleTwistHomeomorph κ x).2 j = x.2 j := by
  have h := congrFun (congrArg Prod.snd ((positiveLengthAngleTwistHomeomorph κ).symm_apply_apply x)) j
  exact h

end LowDimensionalTopology.Geometry.Surfaces
