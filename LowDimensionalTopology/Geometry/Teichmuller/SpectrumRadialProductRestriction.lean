/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas

/-! Restricting a radial product chart and replacing its radius by reciprocal height. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Teichmuller

/-- Positive radii above one correspond exactly to reciprocal parameters
strictly between zero and one, with their original subspace topologies. -/
def positiveRadiusReciprocalHomeomorph :
    {r : Ioi (0 : ℝ) | 1 < (r : ℝ)} ≃ₜ Ioo (0 : ℝ) 1 where
  toFun r := ⟨(r.val : ℝ)⁻¹, inv_pos.mpr r.val.property, (inv_lt_one₀ r.val.property).mpr r.property⟩
  invFun t := ⟨⟨t.val⁻¹, inv_pos.mpr t.property.1⟩, (one_lt_inv₀ t.property.1).mpr t.property.2⟩
  left_inv r := by apply Subtype.ext; apply Subtype.ext; exact inv_inv _
  right_inv t := by apply Subtype.ext; exact inv_inv _
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_subtype_val).inv₀
      (fun r => ne_of_gt r.val.property)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val.inv₀ (fun t => ne_of_gt t.property.1)

@[simp] theorem positiveRadiusReciprocalHomeomorph_apply_val
    (r : {r : Ioi (0 : ℝ) | 1 < (r : ℝ)}) :
    (positiveRadiusReciprocalHomeomorph r).val = (r.val : ℝ)⁻¹ := rfl

@[simp] theorem positiveRadiusReciprocalHomeomorph_symm_apply_val (t : Ioo (0 : ℝ) 1) :
    ((positiveRadiusReciprocalHomeomorph.symm t).val : ℝ) = t.val⁻¹ := rfl

/-- A radial product chart restricts to any prescribed ray subset and radii
above one; reciprocal radius then gives the actual open unit interval. -/
def restrictRadialProductAboveOne
    {A W : Type*} [TopologicalSpace A] [TopologicalSpace W]
    (H : A ≃ₜ W × Ioi (0 : ℝ)) (S : Set W) :
    {x : A | (H x).1 ∈ S ∧ 1 < ((H x).2 : ℝ)} ≃ₜ S × Ioo (0 : ℝ) 1 :=
  (H.subtype (fun _ => Iff.rfl)).trans
    ((Homeomorph.Set.prod S {r : Ioi (0 : ℝ) | 1 < (r : ℝ)}).trans
      (Homeomorph.prodCongr (Homeomorph.refl S) positiveRadiusReciprocalHomeomorph))

@[simp] theorem restrictRadialProductAboveOne_apply_fst_val
    {A W : Type*} [TopologicalSpace A] [TopologicalSpace W]
    (H : A ≃ₜ W × Ioi (0 : ℝ)) (S : Set W)
    (x : {x : A | (H x).1 ∈ S ∧ 1 < ((H x).2 : ℝ)}) :
    (restrictRadialProductAboveOne H S x).1.val = (H x.val).1 := rfl

@[simp] theorem restrictRadialProductAboveOne_apply_snd_val
    {A W : Type*} [TopologicalSpace A] [TopologicalSpace W]
    (H : A ≃ₜ W × Ioi (0 : ℝ)) (S : Set W)
    (x : {x : A | (H x).1 ∈ S ∧ 1 < ((H x).2 : ℝ)}) :
    (restrictRadialProductAboveOne H S x).2.val = ((H x.val).2 : ℝ)⁻¹ := rfl

@[simp] theorem restrictRadialProductAboveOne_symm_apply_val
    {A W : Type*} [TopologicalSpace A] [TopologicalSpace W]
    (H : A ≃ₜ W × Ioi (0 : ℝ)) (S : Set W) (w : S) (t : Ioo (0 : ℝ) 1) :
    ((restrictRadialProductAboveOne H S).symm (w, t)).val =
      H.symm (w.val, ⟨t.val⁻¹, inv_pos.mpr t.property.1⟩) := rfl

end LowDimensionalTopology.Geometry.Teichmuller
