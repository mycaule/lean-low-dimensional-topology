/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CyclicStringBoundary
public import LowDimensionalTopology.Geometry.Teichmuller.CyclicSmallResolution
public import LowDimensionalTopology.Geometry.Auxiliary.Topology.CyclicStringDold

/-! The alternating descent obstruction for a locally compatible cyclic labeling. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LowDimensionalTopology.Geometry.Teichmuller.CyclicChains

variable {X Y Z : Type*} {p : ℕ}


open Auxiliary
variable {n : ℕ}

theorem send_wedge (a : ZMod p) (v : V n p) (c : Chain p (V n p)) :
    send (cyclicLabelTranslate a) (wedge v c) =
      wedge (cyclicLabelTranslate a v) (send (cyclicLabelTranslate a) c) := by
  induction c using chainInduct with
  | zero => simp
  | add u w hu hw => simp [hu, hw]
  | smul u w hw => simp [hw]
  | single l =>
    induction l with
    | nil => simp
    | cons w l ih =>
      simp only [send_atom, List.map_cons]
      rcases lt_trichotomy v.1 w.1 with h|h|h
      · rw [wedge_less h, wedge_less (v := cyclicLabelTranslate a v)
          (w := cyclicLabelTranslate a w) h]
        simp
      · rw [wedge_eq h, wedge_eq (v := cyclicLabelTranslate a v)
          (w := cyclicLabelTranslate a w) h, map_zero]
      · rw [wedge_greater h, wedge_greater (v := cyclicLabelTranslate a v)
          (w := cyclicLabelTranslate a w) h, map_neg, send_push, ih, send_atom]

theorem send_orient (a : ZMod p) (c : Chain p (V n p)) :
    send (cyclicLabelTranslate a) (orient c) = orient (send (cyclicLabelTranslate a) c) := by
  induction c using chainInduct with
  | zero => simp
  | add u w hu hw => simp [hu, hw]
  | smul u w hw => simp [hw]
  | single l =>
    induction l with
    | nil => simp
    | cons v l ih => rw [← push_atom, orient_push, send_wedge, ih, send_push, orient_push]

def color (L : X → V n p) : Chain p X →ₗ[ZMod p] CyclicStringChains n p :=
  pack.comp (orient.comp (send L))

theorem boundary_color (L : X → V n p) {c : Chain p X}
    (hc : On (Fits (fun x y => Compatible (L x) (L y))) c) :
    boundary (color L c) = color L (bd c) := by
  have h := hc.fits_send (f := L) (v := Compatible) fun _ _ h => h
  simp only [color, LinearMap.comp_apply, boundary_pack, bd_orient h, bd_send]

theorem aug_color (L : X → V n p) {c : Chain p X}
    (hc : On (Fits (fun x y => Compatible (L x) (L y))) c) (hb : bd c = atom []) :
    aug (color L c) = 1 := by
  have h := hc.fits_send (f := L) (v := Compatible) fun _ _ h => h
  simp only [color, LinearMap.comp_apply, aug_pack, bd_orient h, bd_send, hb, send_atom,
    List.map_nil, orient_nil]
  simp [atom]

variable [TopologicalSpace X] {f : X ≃ₜ X} [NeZero p]

theorem color_act (L : X → V n p) (hL : ∀ x, L (f x) = cyclicLabelTranslate 1 (L x))
    (a : ZMod p) (c : Chain p X) :
    color L (act f a c) = cyclicStringAction n p a (color L c) := by
  have he (i : ℕ) : L ∘ ⇑(f ^ i) = cyclicLabelTranslate (i : ZMod p) ∘ L := by
    induction i with
    | zero => ext x <;> simp [cyclicLabelTranslate]
    | succ i ih =>
      funext x
      rw [Function.comp_apply, pow_succ', Homeomorph.mul_apply, hL, ← Function.comp_apply
        (f := L) (g := ⇑(f ^ i)), ih]
      simp [cyclicLabelTranslate, add_assoc]
  simp only [color, LinearMap.comp_apply, act, send_send, he, ZMod.natCast_zmod_val]
  rw [← send_send, ← send_orient, pack_action]

theorem color_resolve (L : X → V n p) (hL : ∀ x, L (f x) = cyclicLabelTranslate 1 (L x))
    (e : ZMod 2) (c : Chain p X) :
    color L (resolve f e c) = cyclicStringOp n p e (color L c) := by
  classical
  by_cases he : e = 0 <;>
    simp [resolve, cyclicStringOp, he, cyclicStringDelta, cyclicStringNorm, LinearMap.sum_apply,
      color_act L hL]


omit [TopologicalSpace X] in
private theorem contradiction_of_sequence [Nontrivial (ZMod p)] (y : ℕ → CyclicStringChains n p)
    (ha : aug (y 0) = 1)
    (hb : ∀ i ≤ n, boundary (y (i+1)) = cyclicStringOp n p (i : ZMod 2) (y i))
    (ht : y (n+1) = 0) : False :=
  let D := complex n p
  cyclicString_no_augmented_sequence n p D.d D.aug D.d_comp_d D.aug_comp_d
    D.d_comp_op D.aug_comp_op n y ha hb ht

open scoped Topology

/-- A periodic homeomorphism of a contractible space admits no finite cyclic
labeling in which nearby points of the same color have the same phase. -/
theorem no_colors [ContractibleSpace X] [Fact p.Prime]
    (hf : f ^ p = 1) (L : X → V n p) (hL : ∀ x, L (f x) = cyclicLabelTranslate 1 (L x))
    (hnear : ∀ x, ∀ᶠ z : X × X in 𝓝 (x, x), (L z.1).1 = (L z.2).1 → L z.1 = L z.2) :
    False := by
  let u (x y : X) := Compatible (L x) (L y)
  obtain ⟨c, hc⟩ := exists_series hf (n+1) u hnear
  let y (i : ℕ) := color L (c i)
  refine contradiction_of_sequence y (aug_color L (hc.2.1 0 (Nat.zero_le _)).2 hc.1) ?_ ?_
  · intro i hi
    change boundary (color L (c (i+1))) = cyclicStringOp n p _ (color L (c i))
    rw [boundary_color L (hc.2.1 _ (Nat.succ_le_succ hi)).2, hc.2.2 i (Nat.lt_succ_of_le hi),
      color_resolve L hL]
  · have hd := (hc.2.1 (n+1) le_rfl).1.grade_send L
    change pack (orient (send L (c (n+1)))) = 0
    rw [orient_zero hd (by omega), map_zero]

end LowDimensionalTopology.Geometry.Teichmuller.CyclicChains
