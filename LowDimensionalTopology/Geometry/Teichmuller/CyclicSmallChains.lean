/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CyclicOrderedChains

/-! Support control for the ordered chain boundary and the prism homotopy. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LowDimensionalTopology.Geometry.Teichmuller.CyclicChains

variable {X Y Z : Type*} {p : ℕ}


def Fits (u : X → X → Prop) (l : List X) : Prop :=
  ∀ x ∈ l, ∀ y ∈ l, u x y

def Grade (m : ℕ) (l : List X) : Prop := l.length = m

variable {P Q : List X → Prop} {c d : Chain p X} {m : ℕ}

theorem On.push_terms (x : X) (hc : On P c) (h : ∀ l, P l → Q (x :: l)) :
    On Q (push x c) :=
  hc.linear _ fun l hl => by rw [push_atom]; exact on_atom (h _ hl)

theorem On.send_terms (f : X → Y) {R : List Y → Prop} (hc : On P c)
    (h : ∀ l, P l → R (l.map f)) :
    On R (send f c) :=
  hc.linear _ fun l hl => by rw [send_atom]; exact on_atom (h _ hl)

theorem On.grade_push (x : X) (hc : On (Grade m) c) :
    On (Grade (m + 1)) (push x c) :=
  hc.push_terms x fun _ hl => congrArg Nat.succ hl

theorem On.grade_send (f : X → Y) (hc : On (Grade m) c) :
    On (Grade m) (send f c) :=
  hc.send_terms f fun _ hl => by simpa only [Grade, List.length_map] using hl

theorem faces_subset (l : List X) :
    On (fun t => t ⊆ l) (faces l : Chain p X) := by
  induction l with
  | nil => exact on_zero _
  | cons x l ih =>
    rw [faces]
    refine On.sub (on_atom (List.subset_cons_of_subset x (List.Subset.refl l))) ?_
    exact
      (ih.push_terms x fun _ ht => List.cons_subset_cons _ ht)

theorem faces_grade (l : List X) :
    On (fun t => t.length + 1 = l.length) (faces l : Chain p X) := by
  induction l with
  | nil => exact on_zero _
  | cons x l ih =>
    rw [faces]
    refine On.sub (on_atom rfl) ?_
    exact (ih.push_terms x fun _ ht => congrArg Nat.succ ht)

theorem On.grade_bd (hc : On (Grade (m + 1)) c) : On (Grade m) (bd c) := by
  refine hc.linear bd ?_
  intro l hl
  rw [bd_atom]
  exact (faces_grade l).mono fun _ ht => Nat.succ.inj (ht.trans hl)

theorem On.of_support_linear {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    (hc : On P c) (f g : Chain p X →ₗ[ZMod p] M)
    (hs : ∀ l, P l → f (atom l) = g (atom l)) : f c = g c := by
  refine hc.induct (motive := fun x => f x = g x) ?_ ?_ ?_ hs
  · simp
  · intro a b ha hb
    simp [ha, hb]
  · intro a b hb
    simp [hb]

def prismTerms (f g : X → Y) : List X → Chain p Y
  | [] => 0
  | x :: l => push (f x) (atom (g x :: l.map g) - prismTerms f g l)

def prism (f g : X → Y) : Chain p X →ₗ[ZMod p] Chain p Y := extend (prismTerms f g)

@[simp] theorem prism_push (f g : X → Y) (x : X) (c : Chain p X) :
    prism f g (push x c) = push (f x) (push (g x) (send g c) - prism f g c) := by
  induction c using chainInduct with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, map_sub]; abel
  | smul a b hb => simp [hb, smul_sub]
  | single l => simp [prism, prismTerms]

theorem prism_bd (f g : X → Y) (c : Chain p X) :
    bd (prism f g c) = send g c - send f c - prism f g (bd c) := by
  induction c using chainInduct with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | smul a b hb => simp [hb, smul_sub]
  | single l =>
    induction l with
    | nil => simp [prism, prismTerms, faces]
    | cons x l ih =>
      rw [← push_atom]
      simp only [prism_push, bd_push, map_sub, bd_send, send_push, ih]
      abel


theorem On.grade_prism (f g : X → Y) (hc : On (Grade m) c) :
    On (Grade (m + 1)) (prism f g c) := by
  refine hc.linear _ fun l hl => ?_
  unfold Grade at hl
  clear hc
  subst m
  induction l with
  | nil => simp only [prism, extend_atom, prismTerms]; exact on_zero _
  | cons x l ih =>
    rw [← push_atom, prism_push]
    refine On.grade_push _ (On.sub ?_ ih)
    exact ((on_atom (P := Grade l.length) rfl).grade_send g).grade_push _

theorem prism_terms_support (f g : X → Y) (l : List X) :
    On (fun b => ∀ y ∈ b, ∃ x ∈ l, y = f x ∨ y = g x) (prism f g (atom l : Chain p X)) := by
  induction l with
  | nil => simp only [prism, extend_atom, prismTerms]; exact on_zero _
  | cons x l ih =>
    rw [← push_atom, prism_push, send_atom, push_atom]
    have h : On (fun b => ∀ y ∈ b, ∃ z ∈ x :: l, y = f z ∨ y = g z)
        (atom (g x :: l.map g) - prism f g (atom l : Chain p X)) := by
      refine On.sub (on_atom ?_) (ih.mono ?_)
      · intro y hy
        rcases List.mem_map.mp (show y ∈ (x :: l).map g from hy) with ⟨z, hz, rfl⟩
        exact ⟨_, hz, Or.inr rfl⟩
      · intro b hb y hy
        obtain ⟨z, hz, he⟩ := hb y hy
        exact ⟨z, List.mem_cons_of_mem _ hz, he⟩
    refine h.push_terms _ ?_
    intro b hb y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x, List.mem_cons_self, Or.inl rfl⟩
    · exact hb y hy

theorem On.fits_prism {f g : X → Y} {v : Y → Y → Prop} {w : X → X → Prop}
    (hc : On (Fits w) c)
    (h : ∀ l ∈ c.support, ∀ x ∈ l, ∀ y ∈ l, w x y →
      ∀ a, a = f x ∨ a = g x → ∀ b, b = f y ∨ b = g y → v a b) :
    On (Fits v) (prism f g c) := by
  have hs : On (fun l => l ∈ c.support) c := fun _ hl => hl
  refine hs.linear _ fun l hl => (prism_terms_support f g l).mono ?_
  intro b hb z hz t ht
  obtain ⟨x, hx, he⟩ := hb z hz
  obtain ⟨y, hy, he'⟩ := hb t ht
  exact h l hl x hx y hy (hc l hl x hx y hy) z he t he'

theorem On.fits_send {f : X → Y} {v : Y → Y → Prop} {w : X → X → Prop}
    (hc : On (Fits w) c) (h : ∀ x y, w x y → v (f x) (f y)) :
    On (Fits v) (send f c) := by
  refine hc.send_terms f ?_
  intro l hl x hx y hy
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
  exact h a b (hl _ ha _ hb)

end LowDimensionalTopology.Geometry.Teichmuller.CyclicChains
