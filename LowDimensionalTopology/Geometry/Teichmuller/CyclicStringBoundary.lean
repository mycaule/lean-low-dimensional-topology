/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CyclicOrientedChains
public import LowDimensionalTopology.Geometry.Auxiliary.Topology.AlternatingDoldObstruction

/-! The nonempty ordered strings with alternating boundary, augmentation, and cyclic action. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LowDimensionalTopology.Geometry.Teichmuller.CyclicChains

variable {X Y Z : Type*} {p : ℕ}


open Auxiliary
variable {n : ℕ}

def unpack : CyclicStringChains n p →ₗ[ZMod p] Chain p (V n p) :=
  Finsupp.linearCombination _ fun z => atom (z.1 :: z.2)

def pack : Chain p (V n p) →ₗ[ZMod p] CyclicStringChains n p :=
  extend fun l => match l with
  | [] => 0
  | v :: t => Finsupp.single (v, t) 1

@[simp] theorem pack_empty : pack (atom [] : Chain p (V n p)) = 0 := by simp [pack]

@[simp] theorem pack_cons (v : V n p) (l : List (V n p)) :
    pack (atom (v :: l)) = Finsupp.single (v, l) 1 := by simp [pack]

@[simp] theorem bd_unpack_pack (c : Chain p (V n p)) : bd (unpack (pack c)) = bd c := by
  induction c using chainInduct with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | smul a b hb => simp [hb]
  | single l =>
    cases l with
    | nil => simp [faces]
    | cons => simp [unpack, Finsupp.linearCombination_single]

def boundary : Module.End (ZMod p) (CyclicStringChains n p) := pack.comp (bd.comp unpack)

def aug : CyclicStringChains n p →ₗ[ZMod p] ZMod p :=
  (Finsupp.lapply []).comp (bd.comp unpack)

@[simp] theorem boundary_pack (c : Chain p (V n p)) : boundary (pack c) = pack (bd c) := by
  simp [boundary]

@[simp] theorem aug_pack (c : Chain p (V n p)) : aug (pack c) = bd c [] := by
  simp [aug]

@[simp] theorem boundary_boundary (c : CyclicStringChains n p) : boundary (boundary c) = 0 := by
  simp [boundary]

@[simp] theorem aug_boundary (c : CyclicStringChains n p) : aug (boundary c) = 0 := by
  simp [aug, boundary]

theorem pack_action (a : ZMod p) (c : Chain p (V n p)) :
    pack (send (cyclicLabelTranslate a) c) = cyclicStringAction n p a (pack c) := by
  induction c using chainInduct with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | smul u v hv => simp [hv]
  | single l =>
    cases l <;> simp [cyclicStringTranslate]

theorem unpack_action (a : ZMod p) (c : CyclicStringChains n p) :
    unpack (cyclicStringAction n p a c) = send (cyclicLabelTranslate a) (unpack c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single l r =>
    simp [unpack, Finsupp.linearCombination_single, cyclicStringTranslate]

theorem boundary_action (a : ZMod p) (c : CyclicStringChains n p) :
    boundary (cyclicStringAction n p a c) = cyclicStringAction n p a (boundary c) := by
  simp [boundary, unpack_action, pack_action]

theorem aug_action (a : ZMod p) (c : CyclicStringChains n p) :
    aug (cyclicStringAction n p a c) = aug c := by
  have he (d : Chain p (V n p)) : send (cyclicLabelTranslate a) d [] = d [] := by
    induction d using chainInduct with
    | zero => simp
    | add u v hu hv => simp [hu, hv]
    | smul u v hv => simp [hv]
    | single l =>
      cases l <;> simp [atom, send, extend, Finsupp.linearCombination_single]
  simp [aug, unpack_action, he]


variable [NeZero p]

theorem boundary_op (e : ZMod 2) (c : CyclicStringChains n p) :
    boundary (cyclicStringOp n p e c) = cyclicStringOp n p e (boundary c) := by
  classical
  unfold cyclicStringOp
  split <;> simp [cyclicStringDelta, cyclicStringNorm, LinearMap.sum_apply, boundary_action]

theorem aug_op (e : ZMod 2) (c : CyclicStringChains n p) : aug (cyclicStringOp n p e c) = 0 := by
  classical
  unfold cyclicStringOp
  split
  · simp [cyclicStringDelta, aug_action]
  · simp [cyclicStringNorm, LinearMap.sum_apply, aug_action, ZMod.card, nsmul_eq_mul]

/-- Dimension control is imposed on the individual terms of the sequence. -/
def complex (n p : ℕ) [NeZero p] :
    AlternatingAugmentedComplex (k := ZMod p) (fun _ => CyclicStringChains n p) where
  d _ := boundary
  aug := aug
  op e _ := cyclicStringOp n p e
  d_comp_d _ := LinearMap.ext fun c => boundary_boundary c
  aug_comp_d := LinearMap.ext fun c => aug_boundary c
  d_comp_op e _ := LinearMap.ext fun c => boundary_op e c
  aug_comp_op e := LinearMap.ext fun c => aug_op e c

end LowDimensionalTopology.Geometry.Teichmuller.CyclicChains
