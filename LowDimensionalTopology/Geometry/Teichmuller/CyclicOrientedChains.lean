/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CyclicColorInsertion

/-! Sorting by finite colors is a chain map on compatible lists. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LowDimensionalTopology.Geometry.Teichmuller.CyclicChains

variable {X Y Z : Type*} {p : ℕ}


open Auxiliary
variable {n : ℕ}

def orientTerms : List (V n p) → Chain p (V n p)
  | [] => atom []
  | v :: l => wedge v (orientTerms l)

def orient : Chain p (V n p) →ₗ[ZMod p] Chain p (V n p) := extend orientTerms

@[simp] theorem orient_nil : orient (atom [] : Chain p (V n p)) = atom [] := by
  simp [orient, orientTerms]

@[simp] theorem orient_push (v : V n p) (c : Chain p (V n p)) :
    orient (push v c) = wedge v (orient c) := by
  induction c using chainInduct with
  | zero => simp
  | single => simp [orient, orientTerms]
  | add a b ha hb => simp [ha, hb]
  | smul a b hb => simp [hb]

theorem orient_control (l : List (V n p)) :
    On (fun t => Sorted t ∧ t.length = l.length ∧ t ⊆ l) (orient (atom l : Chain p _)) := by
  induction l with
  | nil =>
    rw [orient_nil]
    exact on_atom ⟨by simp [Sorted], rfl, List.Subset.refl _⟩
  | cons v l ih =>
    rw [← push_atom, orient_push]
    refine ih.linear _ ?_
    rintro t ⟨hs, he, ht⟩
    refine (wedge_control v t hs).mono ?_
    rintro b ⟨hb, h1, h2⟩
    exact ⟨hb, h1.trans (congrArg Nat.succ he), fun _ hx => List.cons_subset_cons _ ht (h2 hx)⟩

theorem bd_orient_atom (l : List (V n p)) (hc : Fits Compatible l) :
    bd (orient (atom l : Chain p _)) = orient (bd (atom l)) := by
  induction l with
  | nil => simp [faces]
  | cons v l ih =>
    have hw : bd (wedge v (orient (atom l))) =
        orient (atom l) - wedge v (bd (orient (atom l))) := by
      refine (orient_control l).induct
        (motive := fun c => bd (wedge v c) = c - wedge v (bd c)) ?_ ?_ ?_ ?_
      · simp
      · intro a b ha hb
        simp only [map_add, ha, hb]
        abel
      · intro a b hb
        simp only [map_smul, hb, smul_sub]
      · rintro t ⟨ht, _, htl⟩
        rw [bd_atom]
        exact wedge_boundary v t ht fun w hw =>
          hc v List.mem_cons_self w (List.mem_cons_of_mem _ (htl hw))
    have hl : Fits Compatible l := fun a ha b hb =>
      hc a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    rw [← push_atom, orient_push, hw, ih hl, bd_push, map_sub, orient_push]

theorem bd_orient {c : Chain p (V n p)} (hc : On (Fits Compatible) c) :
    bd (orient c) = orient (bd c) :=
  hc.of_support_linear (bd.comp orient) (orient.comp bd) bd_orient_atom

theorem sorted_bound {l : List (V n p)} (h : Sorted l) : l.length ≤ n := by
  have hn : (l.map Prod.fst).Nodup := by
    have hlt : (l.map Prod.fst).Pairwise (· < ·) := List.pairwise_map.mpr h
    exact hlt.imp fun h' => ne_of_lt h'
  simpa using hn.length_le_card

theorem orient_zero {k : ℕ} {c : Chain p (V n p)}
    (h : On (Grade k) c) (hk : n < k) : orient c = 0 := by
  have he : On (fun l => Sorted l ∧ Grade k l) (orient c) := by
    refine h.linear _ fun l hl => (orient_control l).mono ?_
    exact fun _ ht => ⟨ht.1, ht.2.1.trans hl⟩
  by_contra hn
  obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.mpr hn
  obtain ⟨hs, hd⟩ := he l hl
  exact (Nat.not_le_of_lt hk) (hd ▸ sorted_bound hs)

end LowDimensionalTopology.Geometry.Teichmuller.CyclicChains
