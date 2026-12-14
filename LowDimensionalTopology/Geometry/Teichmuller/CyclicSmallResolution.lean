/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CyclicChainContraction
public import LowDimensionalTopology.Geometry.Teichmuller.ContinuousInterpolationFixedSets
public import LowDimensionalTopology.Geometry.Auxiliary.Topology.InvariantHomotopySubdivision

/-! Small alternating chains in a contractible space with a periodic homeomorphism. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LowDimensionalTopology.Geometry.Teichmuller.CyclicChains

variable {X Y Z : Type*} {p : ℕ}


open scoped Topology unitInterval

variable [TopologicalSpace X] [NeZero p] {f : X ≃ₜ X}

/-- An alternating resolution through any prescribed finite degree, with all
vertices of each term pairwise close for the given neighborhood relation. -/
theorem series_of_contraction (hf : f ^ p = 1) (H : C(X × I, X))
    (x₀ : X) (h0 : ∀ x, H (x, 0) = x₀) (h1 : ∀ x, H (x, 1) = x)
    (d : ℕ) (u : X → X → Prop)
    (hu : ∀ x, {z : X × X | u z.1 z.2} ∈ 𝓝 (x, x)) :
    ∃ c : ℕ → Chain p X, Series u f d c := by
  induction d generalizing u with
  | zero =>
    refine ⟨fun _ => atom [x₀], by simp [faces], ?_, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    refine ⟨on_atom rfl, on_atom ?_⟩
    intro x hx y hy
    obtain rfl := List.mem_singleton.mp hx
    obtain rfl := List.mem_singleton.mp hy
    exact mem_of_mem_nhds (hu _)
  | succ d ih =>
    obtain ⟨w, hwo, hw, hfw, hsub⟩ :=
      Auxiliary.Topology.exists_invariant_relation_homotopy_subdivision u hu H f p
        (NeZero.pos p) hf
    obtain ⟨c, hc⟩ := ih w fun x => hwo.mem_nhds (hw x)
    let b := resolve f (d : ZMod 2) (c d)
    obtain ⟨hd, hs⟩ := hc.2.1 d le_rfl
    have hb : On (Fits w) b := hs.resolve_fits (fun x y => (hfw x y).mpr) _
    obtain ⟨s, hsup⟩ := finite_vertices b
    obtain ⟨m, t, ht0, htm, hstep⟩ := hsub s
    let g (i : ℕ) (x : X) := H (x, t i)
    have hg0 : g 0 = fun _ => x₀ := by funext x; simp [g, ht0, h0]
    have hgm : g m = id := by funext x; simp [g, htm, h1]
    have hfit (i : ℕ) (hi : i < m) (l : List X) (hl : l ∈ b.support) (x : X) (hx : x ∈ l)
        (y : X) (hy : y ∈ l) (a : X) (ha : a = g i x ∨ a = g (i+1) x)
        (b' : X) (hb' : b' = g i y ∨ b' = g (i+1) y) : u a b' := by
      have he := hstep i hi x (hsup l hl x hx) y (hsup l hl y hy) (hb l hl x hx y hy)
      rcases ha with rfl | rfl <;> rcases hb' with rfl | rfl
      · exact he i (by simp) i (by simp)
      · exact he i (by simp) (i+1) (by simp)
      · exact he (i+1) (by simp) i (by simp)
      · exact he (i+1) (by simp) (i+1) (by simp)
    obtain ⟨z, hz, hwz, hez⟩ := fill (u := u) (fun x => mem_of_mem_nhds (hu x))
      (hd.resolve_grade f d) (hc.cycle hf) m g x₀ hg0 hgm hfit
    refine hc.step ?_ hz hwz hez
    classical
    intro x y hxy
    obtain ⟨j, t', ht'0, ht'j, h⟩ := hsub {x, y}
    cases j with
    | zero => exact (zero_ne_one (ht'0.symm.trans ht'j)).elim
    | succ j =>
      have ht := h j (Nat.lt_succ_self _) x (by simp) y (by simp) hxy
        (j+1) (by simp) (j+1) (by simp)
      simpa only [ht'j, h1] using ht

theorem exists_series [ContractibleSpace X] (hf : f ^ p = 1) (d : ℕ)
    (u : X → X → Prop) (hu : ∀ x, {z : X × X | u z.1 z.2} ∈ 𝓝 (x, x)) :
    ∃ c : ℕ → Chain p X, Series u f d c := by
  obtain ⟨x₀, ⟨K⟩⟩ := (contractible_iff_id_nullhomotopic X).mp inferInstance
  let H : C(X × I, X) := ⟨fun z => K.symm (z.2, z.1), K.symm.continuous.comp continuous_swap⟩
  exact series_of_contraction hf H x₀ K.symm.apply_zero K.symm.apply_one d u hu

end LowDimensionalTopology.Geometry.Teichmuller.CyclicChains
