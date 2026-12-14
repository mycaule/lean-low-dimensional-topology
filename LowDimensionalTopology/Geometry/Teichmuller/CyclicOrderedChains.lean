/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel

/-! Ordered finite chains, with the empty list in augmentation degree. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LowDimensionalTopology.Geometry.Teichmuller.CyclicChains

variable {X Y Z : Type*} {p : ℕ}

abbrev Chain (p : ℕ) (X : Type*) := List X →₀ ZMod p

def atom (l : List X) : Chain p X := Finsupp.single l 1

def extend {M : Type*} [AddCommGroup M] [Module (ZMod p) M] (v : List X → M) :
    Chain p X →ₗ[ZMod p] M := Finsupp.linearCombination _ v

@[simp] theorem extend_atom {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    (v : List X → M) (l : List X) : extend v (atom l : Chain p X) = v l := by
  simp [extend, atom, Finsupp.linearCombination_single]

/-- A predicate on every nonzero term of the formal chain. -/
def On (P : List X → Prop) (c : Chain p X) : Prop := ∀ l ∈ c.support, P l

variable {P Q : List X → Prop} {c d : Chain p X}

theorem On.mono (hc : On P c) (h : ∀ l, P l → Q l) : On Q c :=
  fun l hl => h l (hc l hl)

theorem On.and (hc : On P c) (hd : On Q c) : On (fun l => P l ∧ Q l) c :=
  fun l hl => ⟨hc l hl, hd l hl⟩

theorem on_zero (P : List X → Prop) : On P (0 : Chain p X) := by simp [On]

theorem on_atom {l : List X} (hl : P l) : On P (atom l : Chain p X) := by
  intro k hk
  classical
  obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hk)
  exact hl

theorem On.add (hc : On P c) (hd : On P d) : On P (c + d) := by
  classical
  exact fun l hl => (Finset.mem_union.mp (Finsupp.support_add hl)).elim (hc l) (hd l)

theorem On.neg (hc : On P c) : On P (-c) := by simpa [On] using hc

theorem On.sub (hc : On P c) (hd : On P d) : On P (c - d) := by
  rw [sub_eq_add_neg]
  exact hc.add hd.neg

theorem On.smul (hc : On P c) (a : ZMod p) : On P (a • c) :=
  fun l hl => hc l (Finsupp.support_smul hl)

theorem On.induct (hc : On P c) {motive : Chain p X → Prop}
    (zero : motive 0) (add : ∀ a b, motive a → motive b → motive (a + b))
    (smul : ∀ (r : ZMod p) x, motive x → motive (r • x))
    (single : ∀ l, P l → motive (atom l)) : motive c := by
  induction c using Finsupp.induction with
  | zero => exact zero
  | single_add l a c hl ha ih =>
    classical
    have hs : (Finsupp.single l a + c).support = insert l c.support := by
      rw [Finsupp.support_single_add hl ha, Finset.cons_eq_insert]
    unfold On at hc
    rw [hs] at hc
    have he : (Finsupp.single l a : Chain p X) = a • atom l := by
      simp [atom, Finsupp.smul_single]
    rw [he]
    exact add _ _ (smul _ _ (single _ (hc _ (Finset.mem_insert_self ..))))
      (ih fun k hk => hc _ (Finset.mem_insert_of_mem hk))

theorem on_all (c : Chain p X) : On (fun _ => True) c := fun _ _ => trivial

theorem chainInduct {motive : Chain p X → Prop} (c : Chain p X)
    (zero : motive 0) (add : ∀ a b, motive a → motive b → motive (a + b))
    (smul : ∀ (r : ZMod p) x, motive x → motive (r • x))
    (single : ∀ l, motive (atom l)) : motive c :=
  (on_all c).induct zero add smul fun l _ => single l

theorem On.linear {Y : Type*} {Q : List Y → Prop} (hc : On P c)
    (f : Chain p X →ₗ[ZMod p] Chain p Y)
    (hs : ∀ l, P l → On Q (f (atom l))) : On Q (f c) := by
  refine hc.induct (motive := fun d => On Q (f d)) ?_ ?_ ?_ hs
  · rw [map_zero]; exact on_zero _
  · intro a b ha hb
    rw [map_add]; exact ha.add hb
  · intro a x hx
    rw [map_smul]; exact hx.smul _

def push (x : X) : Chain p X →ₗ[ZMod p] Chain p X := extend (fun l => atom (x :: l))

def send (f : X → Y) : Chain p X →ₗ[ZMod p] Chain p Y := extend (fun l => atom (l.map f))

@[simp] theorem push_atom (x : X) (l : List X) :
    push x (atom l : Chain p X) = atom (x :: l) := extend_atom _ _

@[simp] theorem send_atom (f : X → Y) (l : List X) :
    send f (atom l : Chain p X) = atom (l.map f) := extend_atom _ _

def faces : List X → Chain p X
  | [] => 0
  | x :: l => atom l - push x (faces l)

def bd : Chain p X →ₗ[ZMod p] Chain p X := extend faces

@[simp] theorem bd_atom (l : List X) : bd (atom l : Chain p X) = faces l := extend_atom _ _

@[simp] theorem bd_push (x : X) (c : Chain p X) : bd (push x c) = c - push x (bd c) := by
  induction c using chainInduct with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | smul a b hb => simp only [map_smul, hb, smul_sub]
  | single => simp [faces]



@[simp] theorem send_push (f : X → Y) (x : X) (c : Chain p X) :
    send f (push x c) = push (f x) (send f c) := by
  induction c using chainInduct with
  | zero | single => simp
  | add a b ha hb => simp [ha, hb]
  | smul a b hb => simp [hb]

@[simp] theorem bd_bd (c : Chain p X) : bd (bd c) = 0 := by
  induction c using chainInduct with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | smul a b hb => simp [hb]
  | single l =>
    cases l with
    | nil => simp [faces]
    | cons a t =>
      induction t generalizing a with
      | nil => simp [faces]
      | cons b t ih =>
        simp only [bd_atom] at ih ⊢
        rw [faces, map_sub, bd_atom, bd_push, ih b]
        simp

@[simp] theorem bd_send (f : X → Y) (c : Chain p X) : bd (send f c) = send f (bd c) := by
  induction c using chainInduct with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | smul a b hb => simp [hb]
  | single l =>
    induction l with
    | nil => simp [faces]
    | cons x l ih =>
      simp only [send_atom, bd_atom] at ih ⊢
      simp [faces, ih]

@[simp] theorem send_send (f : X → Y) (g : Y → Z) (c : Chain p X) :
    send g (send f c) = send (g ∘ f) c := by
  induction c using chainInduct with
  | zero | single => simp
  | add a b ha hb => simp [ha, hb]
  | smul a b hb => simp [hb]

@[simp] theorem send_id (c : Chain p X) : send id c = c := by
  induction c using chainInduct with
  | zero | single => simp
  | add a b ha hb => simp [ha, hb]
  | smul a b hb => simp [hb]

end LowDimensionalTopology.Geometry.Teichmuller.CyclicChains
