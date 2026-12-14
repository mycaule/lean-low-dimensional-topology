/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CyclicSmallChains
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Alternating difference and norm operators on ordered chains. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LowDimensionalTopology.Geometry.Teichmuller.CyclicChains

variable {X Y Z : Type*} {p : ℕ}


variable [TopologicalSpace X] {f : X ≃ₜ X} [NeZero p]


def act (f : X ≃ₜ X) (a : ZMod p) : Chain p X →ₗ[ZMod p] Chain p X :=
  send ⇑(f ^ a.val)

theorem act_add (hf : f ^ p = 1) (a b : ZMod p) (c : Chain p X) :
    act f a (act f b c) = act f (a + b) c := by
  have he : f ^ (a + b).val = f ^ a.val * f ^ b.val := by
    rw [← pow_add, ZMod.val_add]
    have h (m : ℕ) : f ^ (m % p) = f ^ m := by
      calc
        _ = f ^ (m % p + p * (m / p)) := by rw [pow_add, pow_mul, hf, one_pow, mul_one]
        _ = f ^ m := by rw [Nat.mod_add_div]
    exact h _
  unfold act
  rw [send_send, he]
  rfl

def resolve (f : X ≃ₜ X) (e : ZMod 2) (c : Chain p X) : Chain p X :=
  if e = 0 then act f 1 c - c else ∑ a : ZMod p, act f a c

theorem bd_resolve (e : ZMod 2) (c : Chain p X) :
    bd (resolve f e c) = resolve f e (bd c) := by
  unfold resolve act
  split <;> simp

theorem resolve_twice (hf : f ^ p = 1) (e : ZMod 2) (c : Chain p X) :
    resolve f (e+1) (resolve f e c) = 0 := by
  by_cases he : e = 0
  · simp only [resolve, he, zero_add, one_ne_zero, ite_false, ite_true, map_sub,
      Finset.sum_sub_distrib, act_add hf]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) fun a => act f a c)
  · have he' : e + 1 = 0 := by
      revert he
      exact (by decide : ∀ k : ZMod 2, k ≠ 0 → k + 1 = 0) e
    simp only [resolve, he, he', ite_false, ite_true, map_sum, act_add hf]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addLeft (1 : ZMod p)) fun a => act f a c)

theorem resolve_empty (f : X ≃ₜ X) :
    resolve f 0 (atom [] : Chain p X) = 0 := by
  simp [resolve, act]

theorem On.resolve_terms {P : List X → Prop} {c : Chain p X}
    (hc : On P c) (h : ∀ l, P l → P (l.map f)) (e : ZMod 2) :
    On P (resolve f e c) := by
  have ha (a : ZMod p) : On P (act f a c) := by
    refine hc.send_terms ⇑(f ^ a.val) fun l hl => ?_
    induction a.val with
    | zero =>
      rw [pow_zero]
      change P (l.map id)
      simpa using hl
    | succ i ih =>
      rw [pow_succ']
      change P (l.map (f ∘ ⇑(f ^ i)))
      rw [← List.map_map]
      exact h _ ih
  unfold resolve
  split
  · exact (ha _).sub hc
  · classical
    suffices ∀ s : Finset (ZMod p), On P (∑ a ∈ s, act f a c) from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (on_zero (p := p) P)
    | @insert a s h ih =>
      rw [Finset.sum_insert h]
      exact (ha a).add ih

theorem On.resolve_grade {m : ℕ} {c : Chain p X} (hc : On (Grade m) c)
    (f : X ≃ₜ X) (e : ZMod 2) : On (Grade m) (resolve f e c) :=
  hc.resolve_terms (fun _ hl => by simpa only [Grade, List.length_map] using hl) e

theorem On.resolve_fits {u : X → X → Prop} {c : Chain p X} (hc : On (Fits u) c)
    (hf : ∀ x y, u x y → u (f x) (f y)) (e : ZMod 2) : On (Fits u) (resolve f e c) := by
  refine hc.resolve_terms ?_ _
  intro l hl x hx y hy
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
  exact hf _ _ (hl _ ha _ hb)

end LowDimensionalTopology.Geometry.Teichmuller.CyclicChains
