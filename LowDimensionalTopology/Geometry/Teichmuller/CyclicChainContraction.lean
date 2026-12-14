/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CyclicChainAction

/-! A finite subdivision of a contraction fills each sufficiently small cycle. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LowDimensionalTopology.Geometry.Teichmuller.CyclicChains

variable {X Y Z : Type*} {p : ℕ}


/-- Only the finite set of vertices of this particular cycle has to be moved
at the same time. The intermediate chains use at most two adjacent times. -/
theorem fill {u : X → X → Prop} (hu : ∀ x, u x x)
    {c : Chain p X} {r : ℕ} (hdeg : On (Grade r) c) (hbd : bd c = 0)
    (m : ℕ) (H : ℕ → X → X) (x₀ : X) (h0 : H 0 = fun _ => x₀) (hm : H m = id)
    (hfit : ∀ i < m, ∀ l ∈ c.support, ∀ x ∈ l, ∀ y ∈ l,
      ∀ a, a = H i x ∨ a = H (i+1) x →
      ∀ b, b = H i y ∨ b = H (i+1) y → u a b) :
    ∃ d : Chain p X, On (Grade (r+1)) d ∧ On (Fits u) d ∧ bd d = c := by
  have he (i : ℕ) (hi : i ≤ m) :
      ∃ d : Chain p X, On (Grade (r+1)) d ∧ On (Fits u) d ∧ bd d = send (H i) c := by
    induction i with
    | zero =>
      rw [h0]
      refine ⟨push x₀ (send (fun _ => x₀) c), (hdeg.grade_send _).grade_push _, ?_, ?_⟩
      · have ht : On (fun l => ∀ a ∈ l, a = x₀) (send (fun _ => x₀) c) := by
          refine (on_all c).send_terms _ ?_
          intro l _ y hy
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
          rfl
        refine ht.push_terms _ ?_
        intro l hl a ha b hb
        have hc (x : X) (hx : x ∈ x₀ :: l) : x = x₀ := (List.mem_cons.mp hx).elim id (hl x)
        rw [hc a ha, hc b hb]
        exact hu _
      · simp [hbd]
    | succ i ih =>
      obtain ⟨d, hd, hdu, he⟩ := ih (Nat.le_of_succ_le hi)
      refine ⟨d + prism (H i) (H (i+1)) c, hd.add (hdeg.grade_prism _ _), hdu.add ?_, ?_⟩
      · have ht : On (Fits (fun _ _ => True)) c := fun _ _ _ _ _ _ => trivial
        exact ht.fits_prism fun l hl x hx y hy _ => hfit i hi l hl x hx y hy
      · rw [map_add, he, prism_bd, hbd, map_zero]
        abel
  simpa only [hm, send_id] using he m le_rfl

theorem finite_vertices (c : Chain p X) :
    ∃ s : Finset X, ∀ l ∈ c.support, ∀ x ∈ l, x ∈ s := by
  classical
  refine ⟨c.support.biUnion List.toFinset, ?_⟩
  intro l hl x hx
  exact Finset.mem_biUnion.mpr ⟨l, hl, List.mem_toFinset.mpr hx⟩

def Series [TopologicalSpace X] [NeZero p] (u : X → X → Prop)
    (f : X ≃ₜ X) (d : ℕ) (c : ℕ → Chain p X) : Prop :=
  bd (c 0) = atom [] ∧
  (∀ i ≤ d, On (Grade (i+1)) (c i) ∧ On (Fits u) (c i)) ∧
  ∀ i < d, bd (c (i+1)) = resolve f (i : ZMod 2) (c i)

theorem Series.cycle [TopologicalSpace X] [NeZero p] {f : X ≃ₜ X} (hf : f ^ p = 1)
    {u : X → X → Prop} {d : ℕ} {c : ℕ → Chain p X} (h : Series u f d c) :
    bd (resolve f d (c d)) = 0 := by
  rw [bd_resolve]
  cases d with
  | zero => rw [h.1, Nat.cast_zero, resolve_empty]
  | succ i =>
    rw [h.2.2 i (Nat.lt_succ_self _), Nat.cast_succ, resolve_twice hf]

theorem Series.step [TopologicalSpace X] [NeZero p] {f : X ≃ₜ X}
    {u w : X → X → Prop} {d : ℕ} {c : ℕ → Chain p X} (h : Series w f d c)
    (hwu : ∀ x y, w x y → u x y)
    {z : Chain p X} (hdeg : On (Grade (d+2)) z) (hz : On (Fits u) z)
    (he : bd z = resolve f d (c d)) : ∃ b : ℕ → Chain p X, Series u f (d+1) b := by
  let b (i : ℕ) := if i = d+1 then z else c i
  have hb (i : ℕ) (hi : i ≤ d) : b i = c i := ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le hi))
  refine ⟨b, by rw [hb 0 (Nat.zero_le d), h.1], ?_, ?_⟩
  · intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · simpa [b] using And.intro hdeg hz
    rw [hb i (Nat.le_of_lt_succ hi)]
    obtain ⟨hg, hs⟩ := h.2.1 i (Nat.le_of_lt_succ hi)
    exact ⟨hg, hs.mono fun _ hl x hx y hy => hwu _ _ (hl x hx y hy)⟩
  · intro i hi
    rw [hb i (Nat.le_of_lt_succ hi)]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · simpa [b] using he
    rw [hb _ hlt, h.2.2 _ hlt]

end LowDimensionalTopology.Geometry.Teichmuller.CyclicChains
