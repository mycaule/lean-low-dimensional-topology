/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CyclicSmallChains
public import LowDimensionalTopology.Geometry.Auxiliary.Topology.CyclicStringOperators

/-! Signed insertion into an increasing list of colors, with repetitions killed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LowDimensionalTopology.Geometry.Teichmuller.CyclicChains

variable {X Y Z : Type*} {p : ℕ}


open Auxiliary
variable {n : ℕ}

abbrev V (n p : ℕ) := CyclicLabel n p

def Sorted (l : List (V n p)) : Prop := l.Pairwise (fun v w => v.1 < w.1)

def Compatible (v w : V n p) : Prop := v.1 = w.1 → v = w

def insertTerms (v : V n p) : List (V n p) → Chain p (V n p)
  | [] => atom [v]
  | w :: l =>
    if v.1 < w.1 then atom (v :: w :: l)
    else if v.1 = w.1 then 0 else -push w (insertTerms v l)

def wedge (v : V n p) : Chain p (V n p) →ₗ[ZMod p] Chain p (V n p) := extend (insertTerms v)

@[simp] theorem wedge_nil (v : V n p) : wedge v (atom []) = atom [v] := by
  simp [wedge, insertTerms]

theorem wedge_less {v w : V n p} (h : v.1 < w.1) (l : List (V n p)) :
    wedge v (atom (w :: l)) = atom (v :: w :: l) := by
  simp [wedge, insertTerms, h]

theorem wedge_eq {v w : V n p} (h : v.1 = w.1) (l : List (V n p)) :
    wedge v (atom (w :: l)) = 0 := by
  simp [wedge, insertTerms, h]

theorem wedge_greater {v w : V n p} (h : w.1 < v.1) (l : List (V n p)) :
    wedge v (atom (w :: l)) = -push w (wedge v (atom l)) := by
  simp [wedge, insertTerms, h.not_gt, h.ne']

theorem wedge_push_greater {v w : V n p} (h : w.1 < v.1) (c : Chain p (V n p)) :
    wedge v (push w c) = -push w (wedge v c) := by
  induction c using chainInduct with
  | zero => simp
  | single => simp [wedge_greater h]
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | smul a b hb => simp [hb]

theorem wedge_push_eq (v : V n p) (c : Chain p (V n p)) :
    wedge v (push v c) = 0 := by
  induction c using chainInduct with
  | zero => simp
  | single => simp [wedge_eq rfl]
  | add a b ha hb => simp [ha, hb]
  | smul a b hb => simp [hb]

theorem wedge_front (v : V n p) (l : List (V n p)) (h : ∀ w ∈ l, v.1 < w.1) :
    wedge v (atom l) = push v (atom l) := by
  cases l with
  | nil => simp
  | cons w l => rw [wedge_less (h w List.mem_cons_self), push_atom]

theorem wedge_front_faces (v : V n p) (l : List (V n p)) (h : ∀ w ∈ l, v.1 < w.1) :
    wedge v (faces l) = push v (faces l) :=
  (faces_subset l).of_support_linear _ _ fun _ ht => wedge_front _ _ fun w hw => h w (ht hw)

theorem wedge_boundary (v : V n p) (l : List (V n p))
    (hs : Sorted l) (hc : ∀ w ∈ l, Compatible v w) :
    bd (wedge v (atom l)) = atom l - wedge v (faces l) := by
  induction l with
  | nil => simp [faces]
  | cons w l ih =>
    obtain ⟨hw, hl⟩ := List.pairwise_cons.mp hs
    rcases lt_trichotomy v.1 w.1 with h|h|h
    · have ha : ∀ t ∈ w :: l, v.1 < t.1 := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact h
        · exact h.trans (hw t ht)
      rw [wedge_front _ _ ha, bd_push, bd_atom, wedge_front_faces _ _ ha]
    · obtain rfl := hc w List.mem_cons_self h
      rw [wedge_eq rfl, map_zero, faces, map_sub, wedge_push_eq, wedge_front _ _ hw, push_atom]
      simp
    · rw [wedge_greater h, map_neg, bd_push, ih hl (fun t ht => hc _ (List.mem_cons_of_mem _ ht)),
        faces, map_sub, map_sub, wedge_push_greater h, push_atom]
      abel


theorem wedge_control (v : V n p) (l : List (V n p)) (hs : Sorted l) :
    On (fun t => Sorted t ∧ t.length = l.length + 1 ∧ t ⊆ v :: l) (wedge v (atom l)) := by
  induction l with
  | nil =>
    rw [wedge_nil]
    exact on_atom ⟨List.pairwise_singleton _ _, rfl, List.Subset.refl _⟩
  | cons w l ih =>
    obtain ⟨hw, hl⟩ := List.pairwise_cons.mp hs
    rcases lt_trichotomy v.1 w.1 with h|h|h
    · rw [wedge_less h]
      refine on_atom ⟨List.pairwise_cons.mpr ⟨?_, hs⟩, rfl, List.Subset.refl _⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact h
      · exact h.trans (hw t ht)
    · rw [wedge_eq h]
      exact on_zero _
    · rw [wedge_greater h]
      refine On.neg ((ih hl).push_terms _ ?_)
      rintro t ⟨ht, he, hsub⟩
      refine ⟨List.pairwise_cons.mpr ⟨?_, ht⟩, congrArg Nat.succ he, ?_⟩
      · intro a ha
        rcases List.mem_cons.mp (hsub ha) with rfl | ha
        · exact h
        · exact hw a ha
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · simp
        · rcases List.mem_cons.mp (hsub ha) with rfl | ha <;> simp [*]

end LowDimensionalTopology.Geometry.Teichmuller.CyclicChains
